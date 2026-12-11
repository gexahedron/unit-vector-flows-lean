#!/usr/bin/env python3
"""Read-only verification of this contribution's final local compiler evidence.

Runs no Lean/Lake process and writes no file. Use against a completed original
run while its recorded dependency sources remain available. This supplements
the unchanged producer and the independent mathematical review; it closes no
geometric action. Pins include the reviewed explicit weight and geometric family premises.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

PREFIX = "JainFirst.Unconditional.ContinuationBreakingSlicedInverse."
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
SOURCES = {
    "PhaseBound": "7b312d39cf3492fc54d87ddd142eb46780ecb4c57d0208f0f8e7b9681a2aadfd",
    "PhaseAttachment": "fc47b980550979ac4bd111aceb95fff10194965a90b29f30ab52d262e2ac756d",
    "PhaseColumn": "fa97eb2fdae47dc9c25e059dc6c022aff0570c7471909bdf209407777abf8fae",
    "PhaseColumnResponse": "c828ce48360bc625f44f25662efda7c7da5a27d1bff7e71028fe64df4545bba6",
    "PhaseFinite": "ed7c9b46223dec8b74ac2d98a630192a50d8db80c3c7621e7c312d2de3e5141a",
    "PlateauData": "f0affa418aaaaf7ad40e2429a6657da9e3fc67ba6dde8069fe959a99f84de4ff",
    "PhaseColumnOperator": "cf8a6b15dac53d0c2c7ca9e4219e1dc96cd3d5b357da1885e3c8f5f1b2f6ea53",
    "PlateauCoefficients": "6dba7a643c52032588b8afa23d65c5193c00ea6f66cc2e12d96a377dd73c3a24",
    "PhaseAuditScan": "5cc761db4e4a55cddaa8b9bd486ce6b5cb5babdb3f208fa9ec2c946fe31c925f",
}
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
MANIFEST = "ci/lean/contributions/continuation-native-phase-20261210-6e96.json"
MANIFEST_SHA = "77b1bacb76d8e768602a5b93ebe528615ce5a2a05e3a0a4d48bdfe927fe33971"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MARKER = "CONTINUATION_NATIVE_PHASE_"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_json(path):
    return json.loads(path.read_text())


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
    required_text = source.split("let required :", 1)[1].split("unless owners.size", 1)[0]
    triples = re.findall(r'\(`([^`]+), `([^`]+), "(theorem|definition)"\)', required_text)
    required = {name: (owner, kind) for name, owner, kind in triples}
    require(len(owners) == len(set(owners)) == 8, "Wrong source owner inventory")
    require(len(triples) == len(required) == 46, "Wrong source public inventory")
    require(Counter(kind for _, kind in required.values()) ==
            {"theorem": 42, "definition": 4}, "Wrong source declaration kinds")
    return owners, required


def verify_audit(log, owners, required):
    rows = {k: [] for k in ["PUBLIC", "CONTRACT", "AXIOMS", "ORIGIN", "TOTAL"]}
    for line in log.read_text().splitlines():
        if MARKER not in line:
            continue
        kind, _, payload = line.split(MARKER, 1)[1].partition(" ")
        require(kind in rows, f"Unknown audit marker: {kind}")
        rows[kind].append(json.loads(payload))
    public = indexed(rows["PUBLIC"], "name")
    contracts = indexed(rows["CONTRACT"], "name")
    axioms = indexed(rows["AXIOMS"], "name")
    origins = indexed(rows["ORIGIN"], "module")
    require(set(public) == set(required), "Missing/extra public audit heads")
    definitions = {n for n, (_, k) in required.items() if k == "definition"}
    require(set(contracts) == definitions, "Missing/extra contract bodies")
    require(set(origins) == set(owners) and len(rows["TOTAL"]) == 1,
            "Missing/extra origin or total summaries")
    for name, row in axioms.items():
        require(row["module"] in owners, f"Unowned audit declaration: {name}")
        require(row["kind"] != "axiom" and row["unsafe"] is False and
                row["partial"] is False, f"Forbidden declaration: {name}")
        require(all(type(row[k]) is bool for k in
                    ["private", "exported", "required_public", "unsafe", "partial"]),
                f"Malformed declaration flags: {name}")
        require(set(row["axioms"]) <= ALLOWED and
                len(row["axioms"]) == len(set(row["axioms"])),
                f"Unexpected/duplicate recursive axiom: {name}")
        require(row["required_public"] == (name in required),
                f"Incorrect required-public flag: {name}")
    for name, (owner, kind) in required.items():
        row, ax = public[name], axioms[name]
        require(row["module"] == ax["module"] == owner and
                row["kind"] == ax["kind"] == kind and ax["exported"] and
                not ax["private"] and row["type_fingerprint"] == ax["type_fingerprint"],
                f"Public/origin/type disagreement: {name}")
        require(isinstance(row["type"], str) and row["type"] and "⋯" not in row["type"],
                f"Missing/truncated public type: {name}")
    for name, row in contracts.items():
        require(row["module"] == required[name][0] and
                isinstance(row["body"], str) and row["body"] and "⋯" not in row["body"],
                f"Missing/truncated contract body: {name}")
        require(type(row["body_fingerprint"]) is int, f"Missing body fingerprint: {name}")

    def expected(selected_owners):
        selected = [r for r in axioms.values() if r["module"] in selected_owners]
        heads = [k for o, k in required.values() if o in selected_owners]
        return {
            "declarations": len(selected), "private": sum(r["private"] for r in selected),
            "exported": sum(r["exported"] for r in selected),
            "required_public": len(heads), "required_theorems": heads.count("theorem"),
            "required_definitions": heads.count("definition"),
            "required_inductives": 0, "required_constructors": 0,
            "contract_definitions": heads.count("definition"),
            "distinct_axioms": set().union(*(set(r["axioms"]) for r in selected)),
        }

    for owner in owners:
        for key, value in expected({owner}).items():
            actual = set(origins[owner][key]) if key == "distinct_axioms" else origins[owner][key]
            require(actual == value, f"Origin summary mismatch: {owner} / {key}")
    total = rows["TOTAL"][0]
    require(total["modules"] == 8 and set(total["allowed_axioms"]) == ALLOWED,
            "Incorrect total modules/allowed axioms")
    for key, value in expected(set(owners)).items():
        actual = set(total[key]) if key == "distinct_axioms" else total[key]
        require(actual == value, f"Total summary mismatch: {key}")
    return {"rows": {k: len(v) for k, v in rows.items()}, "origins": list(origins.values()),
            "total": total, "full_types_and_contract_bodies_present": True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True, help="original producer checkout")
    parser.add_argument("--run", type=Path, required=True, help="completed original state/runs directory")
    args = parser.parse_args()
    repo, run = args.repo.resolve(), args.run.resolve()
    sha = Digests()
    spec = read_json(repo / MANIFEST)
    expected_sources = {PREFIX + n: h for n, h in SOURCES.items()}
    audit = PREFIX + "PhaseAuditScan"
    require(sha(repo / MANIFEST) == MANIFEST_SHA, "Contribution manifest changed")
    require(set(spec["roots"]) == set(expected_sources) - {audit} and
            spec["audits"] == [audit], "Wrong contribution inventory")
    plan = read_json(run / "plan.json")
    summary = read_json(run / "summary.json")
    strict = read_json(run / "strict-results.json")
    inherited = read_json(run / "strict-inherited.json")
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
    require(re.fullmatch(r"[0-9a-f]{40}", commit), "Malformed source commit")
    pins = {**DRIVERS, **CONFIG, MANIFEST: MANIFEST_SHA,
            **{m.replace(".", "/") + ".lean": h for m, h in expected_sources.items()}}
    for relative, expected_hash in pins.items():
        require(sha(repo / relative) == expected_hash, f"Current reviewed input changed: {relative}")
        original = subprocess.check_output(["git", "show", f"{commit}:{relative}"], cwd=repo)
        require(hashlib.sha256(original).hexdigest() == expected_hash,
                f"Source commit does not contain reviewed bytes: {relative}")
    owners, required = audit_inventory((repo / (audit.replace(".", "/") + ".lean")).read_text())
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
    audit_result = verify_audit(run / "logs" / (audit + ".log"), owners, required)
    receipts = {name: sha(run / name) for name in
                ["plan.json", "summary.json", "strict-results.json", "strict-inherited.json"]}
    sha.stable()
    print(json.dumps({"schema": "continuation-native-phase-independent-executable-review/v1",
        "status": "PASS", "source_commit": commit, "source_sha256": expected_sources,
        "run": str(run), "receipt_sha256": receipts, "compiler_sha256": COMPILER,
        "pinned_drivers": DRIVERS, "fresh_records": record_results, "audit": audit_result,
        "borrowed_artifacts_verified": len(borrowed), "distinct_import_paths_verified": len(all_imports),
        "distinct_inode_versions_hashed": len(sha.cache),
        "bytes_hashed": sum(key[2] for key in sha.cache),
        "scope": "exact nine-root executable evidence; independent mathematical scope review still required",
        "original_action_status": "Open"}, indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        print(json.dumps({"status": "FAIL", "error": str(error)}), file=sys.stderr)
        sys.exit(1)
