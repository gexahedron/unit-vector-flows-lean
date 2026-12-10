#!/usr/bin/env python3
"""Preserve exact completed native-interior compiler records and owned bytes.

This is a compiler-progress exporter, never mathematical acceptance. It reads
existing strict receipts, rehashes their inputs and outputs, and saves the raw
records, commands, logs, source and all six owned compiler companions together.
It does not rerun Lean, alter a checker, or change any blueprint status.
"""

import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile

PREFIX = "JainFirst.Unconditional.NativeInteriorCharts."
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--run", required=True, action="append", type=Path)
    parser.add_argument("--destination", required=True, type=Path)
    args = parser.parse_args()
    repo = args.repo.resolve()
    destination = args.destination.resolve()
    if destination.exists():
        raise ValueError("Destination must be new; prior progress is immutable")
    manifest_path = repo / "ci/lean/contributions/native-interior-charts-d032.json"
    contribution = json.loads(manifest_path.read_text())
    owned = set(contribution["roots"] + contribution["audits"])
    if not owned or any(not item.startswith(PREFIX) for item in owned):
        raise ValueError("Unexpected contribution ownership")
    payload = {"contribution.json": manifest_path.read_bytes()}
    records = []
    failed_records = []
    failed_dependencies = []
    consumed = {}
    for run_arg in args.run:
        run = run_arg.resolve()
        raw_results = (run / "strict-results.json").read_bytes()
        results = json.loads(raw_results)
        chosen = [record for record in results["records"]
                  if (record["module"] in owned and record["status"] == "passed")
                  or record["status"] == "failed"]
        if not chosen:
            continue
        tag = run.name
        if not tag.isdigit():
            raise ValueError("Unexpected strict run directory name")
        payload[f"runs/{tag}/strict-results.json"] = raw_results
        for name in ("plan.json", "qualification.json", "driver.py"):
            payload[f"runs/{tag}/{name}"] = (run / name).read_bytes()
        for record in chosen:
            module = record["module"]
            if not module.startswith("JainFirst.") or not all(
                    part.isidentifier() for part in module.split(".")):
                raise ValueError(("Unexpected project module", module))
            passed = record["status"] == "passed"
            if passed and (record["exit_code"] != 0 or record["inputs_stable"] is not True):
                raise ValueError(("Invalid success receipt", module))
            if not passed and record["exit_code"] == 0:
                raise ValueError(("Inconsistent failure receipt", module))
            if record["compiler_sha256"] != COMPILER:
                raise ValueError(("Unexpected compiler", module))
            command = record["compiler_command"]
            if "-DwarningAsError=true" not in command:
                raise ValueError(("Warnings were not errors", module))
            if sha(command[0]) != COMPILER:
                raise ValueError(("Compiler changed", module))
            source_rel = module.replace(".", "/") + ".lean"
            source = repo / source_rel
            if sha(source) != record["source_sha256"]:
                raise ValueError(("Source changed", module))
            payload["source/" + source_rel] = source.read_bytes()
            log_rel = "logs/" + module + ".log"
            log = run / log_rel
            if sha(log) != record["log_sha256"]:
                raise ValueError(("Log changed", module))
            payload[f"runs/{tag}/{log_rel}"] = log.read_bytes()
            stem = "strict/" + module.replace(".", "/")
            expected_outputs = {stem + suffix for suffix in SUFFIXES}
            if passed and set(record["outputs_sha256"]) != expected_outputs:
                raise ValueError(("Incomplete compiler companions", module))
            if not set(record["outputs_sha256"]).issubset(expected_outputs):
                raise ValueError(("Unexpected compiler output", module))
            for path, digest in record["outputs_sha256"].items():
                local = run / path
                if sha(local) != digest:
                    raise ValueError(("Output changed", module, path))
                payload[f"runs/{tag}/{path}"] = local.read_bytes()
                consumed[str(local)] = digest
            for path, digest in record["imports_sha256"].items():
                if sha(path) != digest:
                    raise ValueError(("Imported bytes changed", module, path))
                consumed[path] = digest
            entry = {"module": module, "run": tag,
                     "source_sha256": record["source_sha256"],
                     "elapsed_seconds": record["elapsed_seconds"]}
            if passed:
                records.append(entry)
            else:
                failures = failed_records if module in owned else failed_dependencies
                failures.append({**entry, "exit_code": record["exit_code"],
                                 "inputs_stable": record["inputs_stable"]})
    if not records and not failed_records and not failed_dependencies:
        raise ValueError("No completed compiler invocation available")
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                 "tools/lean/ci.py", "tools/lean/lean_gate.py"):
        payload["source/" + name] = (repo / name).read_bytes()
    source_commit = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    completed = {record["module"] for record in records}
    summary = {
        "schema": "native-interior-d032-compiler-progress-v1",
        "acceptance": "compiler-progress-only; independent whole-contract and evidence review required",
        "action": contribution["action"],
        "snapshot_commit": source_commit,
        "compiler_sha256": COMPILER,
        "records": records,
        "failed_records": failed_records,
        "failed_dependencies": failed_dependencies,
        "remaining_owned_roots": sorted(owned - completed),
        "files_sha256": {name: hashlib.sha256(body).hexdigest()
                         for name, body in sorted(payload.items())},
    }
    payload["index.json"] = encode(summary)
    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.open("xb") as raw:
        with tarfile.open(fileobj=raw, mode="w:gz") as archive:
            for name, body in sorted(payload.items()):
                member = tarfile.TarInfo(name)
                member.size = len(body)
                member.mode = 0o644
                member.mtime = 0
                archive.addfile(member, io.BytesIO(body))
    for path, digest in consumed.items():
        if sha(path) != digest:
            raise ValueError(("Inputs/outputs changed during export", path))
    receipt = {"archive": str(destination), "archive_sha256": sha(destination),
               "archive_bytes": destination.stat().st_size, **summary}
    receipt_path = destination.with_suffix(destination.suffix + ".json")
    with receipt_path.open("xb") as stream:
        stream.write(encode(receipt))
    print(json.dumps({key: receipt[key] for key in
                      ("archive", "archive_sha256", "archive_bytes", "records", "failed_records", "failed_dependencies",
                       "remaining_owned_roots")}, indent=2))


if __name__ == "__main__":
    main()
