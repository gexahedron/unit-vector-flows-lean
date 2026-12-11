#!/usr/bin/env python3
"""Verify and archive the seven owned fresh compiler results; do not rebuild."""

from __future__ import annotations

import argparse
import base64
import gzip
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile


SOURCE_COMMIT = "23de6fc9dfe111497c9338837d4ce601d9c1f0fa"
PREFIX = "JainFirst.Unconditional.ContinuationBreakingSlicedInverse."
MODULES = [PREFIX + name for name in
           ["Algebra", "TwoPatch", "Uniform", "Splice", "Finite", "Audit", "AuditScan"]]
EXPECTED_ORIGINS = {PREFIX + name: count for name, count in
                    [("Algebra", 2), ("TwoPatch", 3), ("Uniform", 6), ("Splice", 8), ("Finite", 1)]}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def json_bytes(value) -> bytes:
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[3])
    parser.add_argument("--run", type=Path,
                        default=Path(".lean-ci-final/runs/1796868208750635151"))
    args = parser.parse_args()
    repo = args.repo.resolve()
    run = args.run if args.run.is_absolute() else repo / args.run
    output = repo / "docs/validation/continuation-sliced-inverse-9068/final-23de6fc9"
    output.mkdir(parents=True, exist_ok=True)
    summary = json.loads((run / "summary.json").read_text())
    plan = json.loads((run / "plan.json").read_text())
    results = json.loads((run / "strict-results.json").read_text())
    inherited = json.loads((run / "strict-inherited.json").read_text())
    assert summary["status"] == "strict-roots-passed-review-required"
    assert summary["exit_code"] == 0
    assert plan["source_commit"] == SOURCE_COMMIT
    assert set(plan["roots"]) == set(MODULES)
    assert set(plan["audits"]) == {PREFIX + "Audit", PREFIX + "AuditScan"}
    assert not plan["whole_project"]
    assert inherited["inputs_stable"] is True
    assert set(inherited["owned_roots"]) == set(MODULES)
    records = {record["module"]: record for record in results["records"]}
    assert len(records) == len(results["records"]) == 7
    assert set(records) == set(MODULES)

    payload: dict[str, bytes] = {}
    checked_imports = set()
    checked_outputs = set()
    for module in MODULES:
        record = records[module]
        assert record["status"] == "passed" and record["exit_code"] == 0
        assert record["inputs_stable"] is True
        assert "-DwarningAsError=true" in record["command"]
        assert "-j1" in record["command"]
        assert record["compiler_sha256"] == summary["identity"]["compiler_sha256"]
        source = module.replace(".", "/") + ".lean"
        data = (repo / source).read_bytes()
        assert sha256(data) == plan["source_sha256"][module] == record["source_sha256"]
        frozen = subprocess.check_output(["git", "show", f"{SOURCE_COMMIT}:{source}"], cwd=repo)
        assert frozen == data, f"Source differs from frozen commit: {source}"
        payload["source/" + source] = data
        log_path = run / "logs" / (module + ".log")
        assert sha256(log_path.read_bytes()) == record["log_sha256"]
        for location, digest in record["imports_sha256"].items():
            path = Path(location)
            if not path.is_file():
                previous = inherited["borrowed"].get(location)
                assert previous is not None, f"Missing import without inherited receipt: {location}"
                assert previous["sha256"] == digest
                path = Path(previous["source"])
            assert sha256(path.read_bytes()) == digest, f"Import hash mismatch: {location}"
            checked_imports.add((location, digest))
        assert len(record["outputs_sha256"]) == 6
        for relative, digest in record["outputs_sha256"].items():
            data = (run / relative).read_bytes()
            assert sha256(data) == digest, f"Output hash mismatch: {relative}"
            payload["run/" + relative] = data
            checked_outputs.add(relative)
    actual_outputs = {str(path.relative_to(run)) for path in (run / "strict").rglob("*")
                      if path.is_file()}
    assert actual_outputs == checked_outputs and len(checked_outputs) == 42

    configuration = summary["identity"]["configuration"]
    retained_files = list(configuration) + [
        "ci/lean/contributions/continuation-sliced-inverse-9068.json",
        "tools/lean/ci.py", "tools/lean/lean_gate.py", "tools/lean/local_ci.py"]
    for relative in retained_files:
        data = (repo / relative).read_bytes()
        if relative in configuration:
            assert sha256(data) == configuration[relative]
        assert subprocess.check_output(["git", "show", f"{SOURCE_COMMIT}:{relative}"], cwd=repo) == data
        payload["source/" + relative] = data
    for relative in ["plan.json", "summary.json", "strict-results.json", "strict-inherited.json"]:
        payload["run/" + relative] = (run / relative).read_bytes()
    for path in sorted((run / "logs").glob("*.log")):
        payload["run/logs/" + path.name] = path.read_bytes()

    audit_log = (run / "logs" / (PREFIX + "AuditScan.log")).read_text()
    audit_rows = {kind: [] for kind in ["PUBLIC", "CONTRACT", "AXIOMS", "ORIGIN", "TOTAL"]}
    for line in audit_log.splitlines():
        for kind in audit_rows:
            token = "CONTINUATION_SLICED_INVERSE_" + kind + " "
            if token in line:
                audit_rows[kind].append(json.loads(line.split(token, 1)[1]))
    assert {kind: len(rows) for kind, rows in audit_rows.items()} == {
        "PUBLIC": 15, "CONTRACT": 1, "AXIOMS": 20, "ORIGIN": 5, "TOTAL": 1}
    assert {row["module"]: row["declarations"] for row in audit_rows["ORIGIN"]} == EXPECTED_ORIGINS
    assert len({row["name"] for row in audit_rows["AXIOMS"]}) == 20
    for row in audit_rows["AXIOMS"]:
        assert set(row["axioms"]) <= ALLOWED_AXIOMS
        assert not row["unsafe"] and not row["partial"]
        assert row["kind"] != "axiom"
    total = audit_rows["TOTAL"][0]
    assert (total["declarations"], total["exported"], total["private"]) == (20, 18, 2)
    assert (total["required_public"], total["required_theorems"], total["required_definitions"]) == (15, 14, 1)
    for kind in ["PUBLIC", "CONTRACT"]:
        assert all("⋯" not in row.get("type", "") + row.get("body", "") for row in audit_rows[kind])
    payload["audit-transcript.json"] = json_bytes(audit_rows)

    inventory = {name: {"bytes": len(data), "sha256": sha256(data)}
                 for name, data in sorted(payload.items())}
    manifest = {
        "schema": "continuation-sliced-inverse-owned-evidence-v1",
        "source_commit": SOURCE_COMMIT, "action": plan["action"],
        "run": str(run.relative_to(repo)), "owned_modules": MODULES,
        "fresh_status": summary["status"], "output_files": len(checked_outputs),
        "checked_import_artifacts": len(checked_imports), "audit_total": total,
        "inventory": inventory,
        "inventory_note": "Payload files are listed; this manifest excludes its own bytes.",
        "acceptance": "Fresh compiler and audit evidence; independent contract/evidence review required.",
    }
    payload["manifest.json"] = json_bytes(manifest)
    raw = io.BytesIO()
    with gzip.GzipFile(fileobj=raw, mode="wb", filename="", mtime=0, compresslevel=9) as compressed:
        with tarfile.open(fileobj=compressed, mode="w", format=tarfile.PAX_FORMAT) as archive:
            for name, data in sorted(payload.items()):
                entry = tarfile.TarInfo(name)
                entry.size = len(data)
                entry.mode = 0o644
                entry.mtime = 0
                entry.uid = entry.gid = 0
                entry.uname = entry.gname = ""
                archive.addfile(entry, io.BytesIO(data))
    archive_data = raw.getvalue()
    name = "evidence.tar.gz.b64"
    data = base64.b64encode(archive_data) + b"\n"
    (output / name).write_bytes(data)
    parts = [{"path": name, "bytes": len(data), "sha256": sha256(data)}]
    wrapper = {
        "schema": "continuation-sliced-inverse-packet-v1", "source_commit": SOURCE_COMMIT,
        "archive": {"name": "evidence.tar.gz", "bytes": len(archive_data),
                    "sha256": sha256(archive_data), "payload_files": len(payload)},
        "parts": parts, "inner_manifest": manifest,
    }
    (output / "packet-manifest.json").write_bytes(json_bytes(wrapper))
    (output / "fresh-summary.json").write_bytes(json_bytes(summary))
    (output / "strict-results.json").write_bytes(json_bytes(results))
    (output / "audit-transcript.log").write_text(audit_log)
    (output / "audit-transcript.json").write_bytes(json_bytes(audit_rows))
    print(json.dumps({"output": str(output), "archive": wrapper["archive"],
                      "parts": parts, "checked_import_artifacts": len(checked_imports)}, indent=2))


if __name__ == "__main__":
    main()
