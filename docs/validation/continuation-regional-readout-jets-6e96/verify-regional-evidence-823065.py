#!/usr/bin/env python3
"""Read-only verification of this contribution's final local compiler evidence.

Runs no Lean/Lake process and writes no file. Use against a completed original
run while its recorded dependency sources remain available. This supplements
the unchanged producer and the independent mathematical review; it closes no
geometric action. The four public types and one source-private helper type are emitted in full for independent contract comparison. Generated declaration counts come only from the actual audit.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

PREFIX = "JainFirst.Analysis."
REVIEWED_SOURCE_COMMIT = "823065e09d10b0251c770b0f399ce9424fd15f50"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
SOURCES = {
    "RegionalReadoutJets": "a4fd6db12a10b2cd9125d5e6358b0078d744aeb0d4f04d0a0aac51637e6c266d",
    "RegionalReadoutJetsAudit": "a91ac40596cf1ddb6f91a603f27e0b78653d691e90eb803862f1dde1e2c92d7f",
}
OWNER = PREFIX + "RegionalReadoutJets"
EXPECTED_PUBLIC = {
    OWNER + "." + suffix for suffix in [
        "exists_compact_readout_domain", "fderivWithin_readout_coordinate",
        "exists_readout_coordinate_deriv_bound", "readout_frameChange_memLp"]
}
EXPECTED_PRIVATE = {OWNER + ".contDiff_readout_fiberDerivative"}
DRIVERS = {
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/local_ci.py": "860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
}
CONFIG = {
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
}
MANIFEST = "ci/lean/contributions/continuation-regional-readout-jets-20261210-6e96.json"
MANIFEST_SHA = "a43a7389cd807fd8d2be210bbeafad2fe7e2dbc30e0044d654cfcf60f6310f9b"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MARKER = "REGIONAL_READOUT_JETS_"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_json(path, sha):
    expected = sha(path)
    contents = path.read_bytes()
    require(hashlib.sha256(contents).hexdigest() == expected,
            f"JSON input changed between hashing and parsing: {path}")
    return json.loads(contents)


class Digests:
    """Hash each immutable inode version once, then check it did not change."""
    def __init__(self):
        self.cache, self.observed = {}, {}

    @staticmethod
    def key(path):
        s = path.stat()
        return (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)

    def __call__(self, path):
        path = Path(path)
        require(path.is_file(), f"Missing recorded file: {path}")
        key = self.key(path)
        if str(path) in self.observed:
            require(self.observed[str(path)] == key, f"File changed during review: {path}")
        if key not in self.cache:
            h = hashlib.sha256()
            with path.open("rb") as f:
                for block in iter(lambda: f.read(1024 * 1024), b""):
                    h.update(block)
            require(self.key(path) == key, f"File changed during hashing: {path}")
            self.cache[key] = h.hexdigest()
        self.observed[str(path)] = key
        return self.cache[key]

    def stable(self):
        for path, key in self.observed.items():
            require(self.key(Path(path)) == key, f"File changed during review: {path}")


def indexed(rows, key):
    result = {row[key]: row for row in rows}
    require(len(result) == len(rows), f"Duplicate audit/receipt {key}")
    return result


def audit_inventory(source):
    owners_text = source.split("let owners :", 1)[1].split("let required :", 1)[0]
    owners = re.findall(r"`([A-Za-z_0-9.]+)", owners_text)
    required_text = source.split("let required :", 1)[1].split("let requiredPrivate :", 1)[0]
    triples = re.findall(r'\(`([^`]+), `([^`]+), "(theorem|definition)"\)', required_text)
    required = {name: (owner, kind) for name, owner, kind in triples}
    private_text = source.split("let requiredPrivate :", 1)[1].split("unless owners.size", 1)[0]
    required_private = re.findall(r"`([A-Za-z_0-9.]+)", private_text)
    require(owners == [OWNER], "Wrong source owner inventory")
    require(len(triples) == len(required) == 4 and set(required) == EXPECTED_PUBLIC,
            "Wrong source public inventory")
    require(all(owner == OWNER and kind == "theorem" for owner, kind in required.values()),
            "Wrong source declaration kinds or owners")
    require(len(required_private) == 1 and set(required_private) == EXPECTED_PRIVATE,
            "Wrong source-private helper inventory")
    require(source.count("public import " + OWNER + "\n") == 1 and
            source.count("import all " + OWNER + "\n") == 1,
            "Missing direct public/import-all source exposure")
    return owners, required, required_private


def full_type(row, label):
    require(isinstance(row["type"], str) and row["type"] and "⋯" not in row["type"],
            f"Missing/truncated type: {label}")
    require(type(row["type_fingerprint"]) is int and row["type_fingerprint"] >= 0,
            f"Malformed type fingerprint: {label}")
    require(isinstance(row["level_parameters"], list) and
            all(isinstance(x, str) for x in row["level_parameters"]),
            f"Malformed universe parameters: {label}")
    return {**row, "rendered_type_sha256": hashlib.sha256(row["type"].encode()).hexdigest()}


def verify_audit(log, owners, required, required_private):
    rows = {k: [] for k in ["PUBLIC", "PRIVATE", "CONTRACT", "AXIOMS", "ORIGIN", "TOTAL"]}
    for line in log.read_text().splitlines():
        if MARKER not in line:
            continue
        kind, _, payload = line.split(MARKER, 1)[1].partition(" ")
        require(kind in rows, f"Unknown audit marker: {kind}")
        rows[kind].append(json.loads(payload))
    public = indexed(rows["PUBLIC"], "name")
    private = indexed(rows["PRIVATE"], "name")
    private_users = indexed(rows["PRIVATE"], "user_name")
    axioms = indexed(rows["AXIOMS"], "name")
    origins = indexed(rows["ORIGIN"], "module")
    require(set(public) == set(required), "Missing/extra public audit heads")
    require(set(private_users) == set(required_private), "Missing/extra source-private helper")
    require(not rows["CONTRACT"], "Unexpected contract definition body")
    require(set(origins) == set(owners) and len(rows["TOTAL"]) == 1,
            "Missing/extra origin or total summaries")
    require(set(public) <= set(axioms) and set(private) <= set(axioms),
            "Required public/private declaration absent from actual-origin traversal")
    permitted_kinds = {"definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}
    for name, row in axioms.items():
        require(row["module"] in owners, f"Unowned audit declaration: {name}")
        require(row["kind"] in permitted_kinds and row["unsafe"] is False and
                row["partial"] is False, f"Forbidden declaration: {name}")
        require(all(type(row[k]) is bool for k in
                    ["private", "exported", "required_public", "required_private", "unsafe", "partial"]),
                f"Malformed declaration flags: {name}")
        require(isinstance(row["axioms"], list) and set(row["axioms"]) <= ALLOWED and
                len(row["axioms"]) == len(set(row["axioms"])),
                f"Unexpected/duplicate recursive axiom: {name}")
        require(type(row["type_fingerprint"]) is int, f"Missing declaration type fingerprint: {name}")
        require(row["required_public"] == (name in required),
                f"Incorrect required-public flag: {name}")
        require(row["required_private"] == (name in private),
                f"Incorrect required-private flag: {name}")
    full_public, full_private = [], []
    for name, (owner, kind) in required.items():
        row, ax = public[name], axioms[name]
        require(row["module"] == ax["module"] == owner and
                row["kind"] == ax["kind"] == kind and ax["exported"] and
                not ax["private"] and row["type_fingerprint"] == ax["type_fingerprint"],
                f"Public/origin/type disagreement: {name}")
        full_public.append(full_type(row, name))
    for name, row in private.items():
        ax = axioms[name]
        require(row["module"] == ax["module"] == OWNER and
                row["kind"] == ax["kind"] == "theorem" and ax["private"] and
                not ax["required_public"] and row["user_name"] in required_private and
                row["type_fingerprint"] == ax["type_fingerprint"],
                f"Private helper/origin/type disagreement: {name}")
        require(name.startswith("_private.") and name.endswith("." + row["user_name"]),
                f"Private helper name does not retain its actual user name: {name}")
        full_private.append(full_type(row, name))

    def expected(selected_owners):
        selected = [r for r in axioms.values() if r["module"] in selected_owners]
        heads = [k for o, k in required.values() if o in selected_owners]
        return {
            "declarations": len(selected), "private": sum(r["private"] for r in selected),
            "exported": sum(r["exported"] for r in selected),
            "required_public": len(heads), "required_theorems": heads.count("theorem"),
            "required_definitions": 0, "required_inductives": 0,
            "required_constructors": 0, "contract_definitions": 0,
            "distinct_axioms": set().union(*(set(r["axioms"]) for r in selected)),
        }

    def check_summary(row, wanted, context):
        for key, value in wanted.items():
            if key == "distinct_axioms":
                require(isinstance(row[key], list) and len(row[key]) == len(set(row[key])),
                        f"Malformed axiom summary: {context}")
                actual = set(row[key])
            else:
                require(type(row[key]) is int, f"Malformed count: {context} / {key}")
                actual = row[key]
            require(actual == value, f"Summary mismatch: {context} / {key}")

    for owner in owners:
        check_summary(origins[owner], expected({owner}), owner)
    total = rows["TOTAL"][0]
    require(type(total["modules"]) is int and total["modules"] == len(owners) and
            type(total["required_private"]) is int and
            total["required_private"] == len(required_private) and
            isinstance(total["allowed_axioms"], list) and
            set(total["allowed_axioms"]) == ALLOWED and len(total["allowed_axioms"]) == len(ALLOWED),
            "Incorrect total modules/private requirements/allowed axioms")
    check_summary(total, expected(set(owners)), "TOTAL")
    return {
        "rows": {k: len(v) for k, v in rows.items()},
        "origins": list(origins.values()), "total": total,
        "declaration_kinds_observed": dict(Counter(row["kind"] for row in axioms.values())),
        "full_public_types": full_public, "full_private_helper_types": full_private,
        "full_types_present": True,
        "generated_counts": "derived exclusively from actual-origin AXIOMS rows; no fixed generated count",
        "actual_contract_comparison": "full emitted types require the separate independent mathematical comparison",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True, help="original producer checkout")
    parser.add_argument("--run", type=Path, required=True, help="completed original state/runs directory")
    args = parser.parse_args()
    repo, run = args.repo.resolve(), args.run.resolve()
    sha = Digests()
    spec = read_json(repo / MANIFEST, sha)
    expected_sources = {PREFIX + n: h for n, h in SOURCES.items()}
    audit = PREFIX + "RegionalReadoutJetsAudit"
    require(sha(repo / MANIFEST) == MANIFEST_SHA, "Contribution manifest changed")
    require(spec["roots"] == [OWNER] and
            spec["audits"] == [audit], "Wrong contribution inventory")
    plan = read_json(run / "plan.json", sha)
    summary = read_json(run / "summary.json", sha)
    strict = read_json(run / "strict-results.json", sha)
    inherited = read_json(run / "strict-inherited.json", sha)
    require(plan["schema"] == "jain-lean-checkpoint-v1" and
            plan["roots"] == sorted(expected_sources) and plan["audits"] == [audit] and
            plan["source_sha256"] == expected_sources and plan["action"] == spec["action"] and
            plan["whole_project"] is False, "Final source plan does not match reviewed scope")
    require(summary["plan"] == plan and summary["status"] == "strict-roots-passed-review-required"
            and summary["exit_code"] == 0, "Fresh wrapper did not complete successfully")
    identity = summary["identity"]
    require(identity["compiler_sha256"] == COMPILER and identity["configuration"] == CONFIG and
            identity["platform"] == "Linux" and identity["architecture"] == "x86_64",
            "Compiler/configuration identity mismatch")
    require(strict["audits"] == [audit] and strict["acceptance"] ==
            "compiler-results-only-independent-audit-review-required", "Wrong strict receipt scope")
    require(inherited["owned_roots"] == plan["roots"] and inherited["inputs_stable"] is True,
            "Missing stable fresh-namespace provenance")
    commit = plan["source_commit"]
    require(commit == REVIEWED_SOURCE_COMMIT, "Source commit is not the reviewed regional producer")
    pins = {**DRIVERS, **CONFIG, MANIFEST: MANIFEST_SHA,
            **{m.replace(".", "/") + ".lean": h for m, h in expected_sources.items()}}
    for relative, expected_hash in pins.items():
        require(sha(repo / relative) == expected_hash, f"Current reviewed input changed: {relative}")
        original = subprocess.check_output(["git", "show", f"{commit}:{relative}"], cwd=repo,
            env={**os.environ, "GIT_NO_LAZY_FETCH": "1", "GIT_OPTIONAL_LOCKS": "0"})
        require(hashlib.sha256(original).hexdigest() == expected_hash,
                f"Source commit does not contain reviewed bytes: {relative}")
    owners, required, required_private = audit_inventory((repo / (audit.replace(".", "/") + ".lean")).read_text())
    require(set(owners) == set(spec["roots"]), "Audit owners disagree with contribution")
    records = indexed(strict["records"], "module")
    require(set(records) == set(expected_sources), "Missing/extra fresh compiler records")
    fresh, built = run / "strict", repo / ".lake/build/lib/lean"
    owned = [Path(*m.split(".")) for m in expected_sources]
    borrowed = inherited["borrowed"]
    for target, row in borrowed.items():
        relative = Path(target).relative_to(fresh)
        require(not any(relative.parent == stem.parent and
                        relative.name.startswith(stem.name + ".") for stem in owned),
                f"Borrowed owned output: {target}")
        require(Path(row["source"]).relative_to(built) == relative,
                f"Wrong inherited source mapping: {target}")
        require(sha(Path(row["source"])) == row["sha256"], f"Inherited input changed: {target}")
        if Path(target).exists():
            require(sha(Path(target)) == row["sha256"], f"Inherited alias changed: {target}")
    all_imports = {}
    record_results = []
    for module, record in records.items():
        require(record["status"] == "passed" and record["exit_code"] == 0 and
                record["inputs_stable"] is True and record["compiler_sha256"] == COMPILER and
                record["source_sha256"] == expected_sources[module], f"Failed fresh root: {module}")
        command, invocation = record["compiler_command"], record["command"]
        require(len(command) == 9 and re.fullmatch(r"-M[1-9][0-9]*", command[3]),
                f"Unexpected fresh compiler command: {module}")
        destination = fresh.joinpath(*module.split("."))
        require(command[1:] == ["-DwarningAsError=true", "-j1", command[3], "-o",
                str(destination.with_suffix(".olean")), "-i", str(destination.with_suffix(".ilean")),
                str(repo / (module.replace(".", "/") + ".lean"))] and invocation[1:] == command[1:],
                f"Fresh command changed: {module}")
        require(sha(Path(command[0])) == COMPILER and
                sha(Path(invocation[0])) == DRIVERS["tools/lean/lean_gate.py"],
                f"Compiler/gate executable changed: {module}")
        log = run / "logs" / (module + ".log")
        require(sha(log) == record["log_sha256"], f"Compiler log hash mismatch: {module}")
        actual_outputs = {str(p.relative_to(run)): sha(p)
                          for p in destination.parent.glob(destination.name + ".*") if p.is_file()}
        require(actual_outputs == record["outputs_sha256"] and
                str(destination.with_suffix(".olean").relative_to(run)) in actual_outputs and
                str(destination.with_suffix(".ilean").relative_to(run)) in actual_outputs,
                f"Fresh output inventory/hash mismatch: {module}")
        require(record["imports_sha256"], f"Missing imported-artifact inventory: {module}")
        for path, expected_hash in record["imports_sha256"].items():
            require(path not in all_imports or all_imports[path] == expected_hash,
                    f"Import changed between fresh roots: {path}")
            all_imports[path] = expected_hash
            resolved = Path(borrowed[path]["source"]) if path in borrowed else Path(path)
            require(sha(resolved) == expected_hash, f"Import byte mismatch: {path}")
        record_results.append({"module": module, "status": "passed", "log_sha256": record["log_sha256"],
                               "outputs": len(actual_outputs), "imports": len(record["imports_sha256"])})
    audit_result = verify_audit(run / "logs" / (audit + ".log"), owners, required, required_private)
    receipts = {name: sha(run / name) for name in
                ["plan.json", "summary.json", "strict-results.json", "strict-inherited.json"]}
    sha.stable()
    print(json.dumps({"schema": "regional-readout-jets-independent-executable-review/v1",
        "status": "PASS", "source_commit": commit, "source_sha256": expected_sources,
        "run": str(run), "receipt_sha256": receipts, "compiler_sha256": COMPILER,
        "pinned_drivers": DRIVERS, "fresh_records": record_results, "audit": audit_result,
        "borrowed_artifacts_verified": len(borrowed), "distinct_import_paths_verified": len(all_imports),
        "distinct_inode_versions_hashed": len(sha.cache),
        "bytes_hashed": sum(key[2] for key in sha.cache),
        "scope": "exact two-root executable evidence; complete four public types and private helper type emitted for independent mathematical contract review",
        "original_action_status": "Open"}, indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, IndexError, subprocess.CalledProcessError) as error:
        print(json.dumps({"status": "FAIL", "error": str(error)}), file=sys.stderr)
        sys.exit(1)
