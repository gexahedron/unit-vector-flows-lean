#!/usr/bin/env python3
"""Reopen PR125's scoped archive; verify bytes and fresh/audit receipt consistency.

Run after successful common fresh checks and evidence packaging, before upload.
This neither changes Lean's gates nor grants original-contract acceptance.
Borrowed dependency bytes are intentionally absent; their stable-input receipts
are checked, but this verifier does not claim to rehash those external bytes.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import re
import subprocess
import tarfile

PREFIX = "JainFirst.Unconditional.ContinuationCollaredAreaDegree."
OWNER_COUNTS = {
    "ActualClasses": (3, 0), "Core": (4, 0), "LowerDegree": (8, 3),
    "SelectedApplication": (2, 0), "SelectedRelativeApplication": (2, 0),
    "UpperArea": (3, 0), "UpperDegree": (1, 0), "UpperFrozenDegree": (2, 0),
}
OWNERS = {PREFIX + name for name in OWNER_COUNTS}
AUDIT = PREFIX + "Audit"
ROOTS = OWNERS | {AUDIT}
STD3 = {"propext", "Classical.choice", "Quot.sound"}
ACTION = "cylindrical-continuation-energy--equal-end-area-degree"
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
SPEC = "ci/lean/contributions/collared-area-degree-20261208-63e3.json"
WORKFLOW = ".github/workflows/collared-area-degree-check-63e3.yml"
REQUIRED_PARTS = {".olean", ".olean.private", ".olean.server", ".ilean"}
HASH = re.compile(r"[0-9a-f]{64}")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def no_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"Duplicate JSON key: {key}")
        result[key] = value
    return result


def decode(data):
    return json.loads(data, object_pairs_hook=no_duplicate_keys)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def command(repo, *args):
    return subprocess.check_output(args, cwd=repo)


def safe_name(name):
    path = PurePosixPath(name)
    return bool(name) and not path.is_absolute() and ".." not in path.parts \
        and "\\" not in name and path.as_posix() == name


def rows(log, marker):
    result = []
    for line in log.splitlines():
        if marker in line:
            result.append(decode(line.split(marker, 1)[1].strip()))
    return result


def indexed(items, key, label):
    result = {}
    for item in items:
        require(item[key] not in result, f"Duplicate {label}: {item[key]}")
        result[item[key]] = item
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--state", type=Path, default=Path(".lean-ci"))
    parser.add_argument("--evidence-dir", type=Path,
                        default=Path(".collared-area-degree-evidence-63e3"))
    args = parser.parse_args()
    repo, state, evidence = args.repo.resolve(), args.state.resolve(), args.evidence_dir.resolve()
    manifest_bytes = (evidence / "manifest.json").read_bytes()
    manifest = decode(manifest_bytes)
    require(manifest["schema"] == "collared-area-degree-scoped-check-evidence-63e3/v1", "Manifest schema")
    inventory = manifest["files"]
    require(isinstance(inventory, dict), "Manifest file inventory")
    for name, info in inventory.items():
        require(safe_name(name) and name.startswith(("run/", "source/")), f"Unsafe inventory name: {name}")
        require(HASH.fullmatch(info["sha256"]) is not None, f"Invalid hash: {name}")
        require(type(info["bytes"]) is int and info["bytes"] >= 0, f"Invalid byte count: {name}")
    require(sum(v["bytes"] for v in inventory.values()) == manifest["uncompressed_bytes"], "Inventory size total")
    require(manifest["uncompressed_bytes"] <= 384 * 1024**2, "Oversize inventory")
    archive = evidence / "evidence.tar.gz"
    archive_hash = file_hash(archive)
    checksum = (evidence / "evidence.sha256").read_text().split()
    require(checksum == [archive_hash, "evidence.tar.gz"], "Archive SHA256 receipt")
    small = {}
    with tarfile.open(archive, "r:gz") as tar:
        members = tar.getmembers()
        require(len(members) == len({m.name for m in members}), "Duplicate archive members")
        require({m.name for m in members} == set(inventory) | {"manifest.json"}, "Archive inventory mismatch")
        for member in members:
            require(member.isfile() and safe_name(member.name), f"Nonregular/unsafe archive member: {member.name}")
            if member.name == "manifest.json":
                require(member.size == len(manifest_bytes), "Embedded manifest size")
                require(tar.extractfile(member).read() == manifest_bytes, "Embedded/external manifest mismatch")
                continue
            info = inventory[member.name]
            require(member.size == info["bytes"], f"Archive size: {member.name}")
            stream = tar.extractfile(member)
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
            require(digest == info["sha256"], f"Archive bytes/hash: {member.name}")
            if member.name.startswith("source/") or member.name.endswith(".json") or member.name == f"run/logs/{AUDIT}.log":
                small[member.name] = tar.extractfile(member).read()

    latest = decode((state / "latest.json").read_bytes())
    run = Path(latest["run"]).resolve()
    require(run.parent == state / "runs", "Run outside state/runs")
    for name, info in inventory.items():
        path = (run / name[4:]) if name.startswith("run/") else (repo / name[7:])
        require(path.is_file() and not path.is_symlink(), f"Missing or linked packaged input: {name}")
        require(path.stat().st_size == info["bytes"] and file_hash(path) == info["sha256"], f"Packaged input changed: {name}")
    current_commit = command(repo, "git", "rev-parse", "HEAD").decode().strip()
    require(manifest["source_commit"] == current_commit, "Checked source commit")
    for name, data in small.items():
        if name.startswith("source/"):
            require(data == command(repo, "git", "show", f"{current_commit}:{name[7:]}"), f"Source differs from checked Git commit: {name}")
    required_sources = {"source/" + module.replace(".", "/") + ".lean" for module in ROOTS}
    required_sources |= {"source/" + path for path in (*CONFIGS, SPEC, WORKFLOW,
        "tools/lean/ci.py", "tools/lean/lean_gate.py", "tools/lean/collared_area_degree_evidence_63e3.py",
        "tools/lean/collared_area_degree_verify_63e3.py")}
    require(required_sources <= set(inventory), "Missing source/configuration/build-script evidence")
    require(file_hash(__file__) == inventory["source/tools/lean/collared_area_degree_verify_63e3.py"]["sha256"],
            "Running verifier differs from archived exact Git source")
    require({"run/logs/incremental.log", "run/logs/fresh-driver.log"} <= set(inventory),
            "Missing complete incremental/fresh driver logs")
    spec = decode(small["source/" + SPEC])
    require(spec["action"] == ACTION and spec["roots"] == sorted(OWNERS) and spec["audits"] == [AUDIT], "Contribution scope")
    require(manifest["action"] == ACTION and manifest["owned_roots"] == sorted(ROOTS)
            and manifest["audit_roots"] == [AUDIT], "Manifest scope")
    require(manifest["strict_results_present"] is True and manifest["borrowed_inventory_present"] is True
            and manifest["borrowed_dependency_files_included"] is False, "Manifest evidence flags")
    plan = decode(small["run/plan.json"])
    summary = decode(small["run/summary.json"])
    inherited = decode(small["run/strict-inherited.json"])
    strict = decode(small["run/strict-results.json"])
    require(plan["schema"] == summary["schema"] == "jain-lean-checkpoint-v1", "Common receipt schema")
    require(summary["plan"] == plan and plan["source_commit"] == current_commit, "Plan/summary source")
    require(plan["action"] == ACTION and plan["roots"] == sorted(ROOTS)
            and plan["audits"] == [AUDIT] and plan["whole_project"] is False, "Planned exact nine roots")
    require(set(plan["source_sha256"]) == ROOTS, "Source hash scope")
    for module, digest in plan["source_sha256"].items():
        require(digest == sha(small["source/" + module.replace(".", "/") + ".lean"]), f"Planned source hash: {module}")
    good = "strict-roots-passed-review-required"
    require(manifest["build_status"] == summary["status"] == latest["status"] == good
            and summary["exit_code"] == 0, "Common fresh build did not pass")
    require(inherited["owned_roots"] == sorted(ROOTS) and inherited["inputs_stable"] is True,
            "Inherited namespace inputs changed or scope differs")
    require(inherited["acceptance"] == "dependency-progress-only", "Unexpected inherited acceptance field")
    require(strict["audits"] == [AUDIT]
            and strict["acceptance"] == "compiler-results-only-independent-audit-review-required", "Strict audit scope/acceptance")

    identity = manifest["identity"]
    prefix = Path(command(repo, "lean", "--print-prefix").decode().strip())
    real_lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    runtime = {
        "schema": "jain-lean-checkpoint-v1", "platform": platform.system(),
        "architecture": platform.machine(), "compiler_sha256": file_hash(real_lean),
        "compiler_version": command(repo, "lean", "--version").decode().strip(),
        "lake_version": command(repo, "lake", "--version").decode().strip(),
        "configuration": {name: sha(small["source/" + name]) for name in CONFIGS},
    }
    require(summary["identity"] == identity == runtime, "Source/config/compiler identity mismatch")
    producer = manifest["producer"]
    for key, value in producer.items():
        if key in os.environ:
            require(value == os.environ[key], f"Producer environment: {key}")
    require(producer["GITHUB_SHA"] == current_commit, "Producer checked commit")
    require(producer["GITHUB_REPOSITORY"] == "gexahedron/unit-vector-flows-lean"
            and producer["GITHUB_EVENT_NAME"] == "pull_request", "Unexpected producer repository/event")
    parents = command(repo, "git", "rev-list", "--parents", "-n", "1", current_commit).decode().split()
    require(len(parents) == 3 and parents[1] == producer["CHECKED_BASE_SHA"]
            and parents[2] == producer["PR_HEAD_SHA"], "Exact integration parents")
    require(plan["base"] == plan["comparison_base"] == parents[1], "Integration base in plan")
    for path in (*CONFIGS, "tools/lean/ci.py", "tools/lean/lean_gate.py"):
        require(small["source/" + path] == command(repo, "git", "show", f"{parents[1]}:{path}"),
                f"Common gate/config differs from integration base: {path}")
    subprocess.run(["git", "merge-base", "--is-ancestor", producer["BASE_SHA"], parents[1]], cwd=repo, check=True)

    abi = sha(json.dumps(identity, sort_keys=True).encode())[:32]
    gate = state / "toolchains" / abi / "bin" / "lean"
    require(gate.is_file() and file_hash(gate) == inventory["source/tools/lean/lean_gate.py"]["sha256"],
            "Executed gate differs from unchanged archived lean_gate.py")
    fresh = (run / "strict").resolve()
    borrowed = inherited["borrowed"]
    require(isinstance(borrowed, dict) and borrowed, "Missing borrowed dependency inventory")
    for name, binding in borrowed.items():
        path = Path(name).resolve()
        require(path.is_relative_to(fresh), f"Borrowed artifact outside fresh namespace: {name}")
        require(HASH.fullmatch(binding["sha256"]) is not None, f"Malformed borrowed artifact hash: {name}")
        require(Path(binding["source"]).is_absolute(), f"Nonabsolute borrowed source: {name}")
        for module in ROOTS:
            stem = fresh / Path(*module.split("."))
            require(not (path.parent == stem.parent and path.name.startswith(stem.name + ".")),
                    f"Owned cached artifact present in borrowed inventory: {module}")
    records = indexed(strict["records"], "module", "strict root")
    require(set(records) == ROOTS, "Not exactly nine fresh root records")
    outputs = {}
    parts = {}
    for module, record in records.items():
        require(record["status"] == "passed" and record["exit_code"] == 0
                and record["inputs_stable"] is True, f"Failed/unstable root: {module}")
        require(record["source_sha256"] == plan["source_sha256"][module]
                and record["compiler_sha256"] == identity["compiler_sha256"], f"Root source/compiler identity: {module}")
        require(record["log_sha256"] == inventory[f"run/logs/{module}.log"]["sha256"], f"Root log hash: {module}")
        stem = Path("strict", *module.split("."))
        compiler_command, invocation = record["compiler_command"], record["command"]
        require(Path(invocation[0]).resolve() == gate.resolve(), f"Unexpected worker gate: {module}")
        require(compiler_command[1:] == invocation[1:], f"Gate changed compiler flags: {module}")
        require(Path(compiler_command[0]).resolve() == real_lean.resolve(), f"Unexpected real compiler: {module}")
        require(compiler_command[1:] == ["-DwarningAsError=true", "-j1", "-M10000",
            "-o", str(run / stem.with_suffix(".olean")), "-i", str(run / stem.with_suffix(".ilean")),
            str(repo.joinpath(*module.split(".")).with_suffix(".lean"))], f"Unexpected fresh compiler invocation: {module}")
        declared = record["outputs_sha256"]
        emitted = {p.relative_to(run).as_posix(): file_hash(p)
                   for p in (run / stem.parent).glob(stem.name + ".*") if p.is_file()}
        packaged = {name[4:]: info["sha256"] for name, info in inventory.items()
                    if name.startswith("run/" + stem.as_posix() + ".")}
        require(declared == emitted == packaged, f"Missing/unhashed/emitted output: {module}")
        suffixes = {name[len(stem.as_posix()):] for name in declared}
        require(REQUIRED_PARTS <= suffixes, f"Missing required Lean companions: {module}")
        parts[module] = sorted(suffixes)
        outputs.update({str((run / name).resolve()): digest for name, digest in declared.items()})
    all_strict = {name for name in inventory if name.startswith("run/strict/")}
    require(all_strict == {"run/" + name for r in records.values() for name in r["outputs_sha256"]},
            "Unrecorded strict output in archive")
    for module, record in records.items():
        imports = {str(Path(name).resolve()): digest for name, digest in record["imports_sha256"].items()}
        for name, digest in imports.items():
            if Path(name).is_relative_to(fresh) and name not in outputs:
                require(name in borrowed and digest == borrowed[name]["sha256"],
                        f"Imported borrowed artifact not bound to inherited inventory: {module}: {name}")
        source = small["source/" + module.replace(".", "/") + ".lean"].decode()
        direct = set(re.findall(r"^(?:public\s+)?import(?:\s+all)?\s+([A-Za-z0-9_.]+)", source, re.M)) & ROOTS
        for dependency in direct:
            stem = str((run / "strict" / Path(*dependency.split("."))).resolve())
            for path, digest in outputs.items():
                if path.startswith(stem + "."):
                    require(imports.get(path) == digest, f"Owned import not the freshly checked output: {module} <- {dependency}")

    audit_source = small["source/" + AUDIT.replace(".", "/") + ".lean"].decode()
    required = re.findall(r'\(`([A-Za-z0-9_.]+),\s*`([A-Za-z0-9_.]+),\s*"(theorem|definition)"\)', audit_source)
    require(len(required) == 28 and len({r[0] for r in required}) == 28, "Required-head source inventory")
    expected_heads = {name: (owner, kind) for name, owner, kind in required}
    log = small[f"run/logs/{AUDIT}.log"].decode()
    public = indexed(rows(log, "COLLARED_AREA_DEGREE_PUBLIC "), "name", "public head")
    declarations = indexed(rows(log, "COLLARED_AREA_DEGREE_AXIOMS "), "name", "actual-origin declaration")
    origins = indexed(rows(log, "COLLARED_AREA_DEGREE_ORIGIN "), "module", "origin")
    totals = rows(log, "COLLARED_AREA_DEGREE_TOTAL ")
    require(set(public) == set(expected_heads) and set(origins) == OWNERS and len(totals) == 1,
            "Audit public/origin/total inventory")
    for name, row in public.items():
        require((row["module"], row["kind"]) == expected_heads[name], f"Public owner/kind: {name}")
        require(isinstance(row["type"], str) and bool(row["type"].strip()), f"Missing full elaborated type: {name}")
        require(isinstance(row["level_parameters"], list)
                and all(isinstance(v, str) for v in row["level_parameters"])
                and type(row["type_fingerprint"]) is int, f"Type metadata: {name}")
    for name, row in declarations.items():
        require(row["module"] in OWNERS and set(row["axioms"]) <= STD3, f"Foreign origin/axiom: {name}")
        require(type(row["private"]) is bool and type(row["exported"]) is bool
                and row["required_public"] == (name in public), f"Declaration flags: {name}")
        if name in public:
            require(row["exported"] and not row["private"] and row["kind"] == public[name]["kind"]
                    and row["module"] == public[name]["module"]
                    and row["type_fingerprint"] == public[name]["type_fingerprint"], f"Public inventory mismatch: {name}")
    require(set(public) <= set(declarations), "Public heads missing from exhaustive inventory")
    for owner, origin in origins.items():
        entries = [r for r in declarations.values() if r["module"] == owner]
        thms, defs = OWNER_COUNTS[owner.removeprefix(PREFIX)]
        heads = [r for r in public.values() if r["module"] == owner]
        require(len(heads) == thms + defs
                and sum(r["kind"] == "theorem" for r in heads) == thms
                and sum(r["kind"] == "definition" for r in heads) == defs
                and sum(r["required_public"] for r in entries) == thms + defs,
                f"Public-head/origin cross-count: {owner}")
        require(entries and origin["declarations"] == len(entries), f"Origin declaration count: {owner}")
        require(origin["private"] == sum(r["private"] for r in entries)
                and origin["exported"] == sum(r["exported"] for r in entries), f"Origin visibility counts: {owner}")
        require(origin["required_public"] == thms + defs and origin["required_theorems"] == thms
                and origin["required_definitions"] == defs and origin["required_inductives"] == 0,
                f"Origin required counts: {owner}")
        require(set(origin["distinct_axioms"]) == {a for r in entries for a in r["axioms"]}, f"Origin axiom union: {owner}")
    total = totals[0]
    require(total["modules"] == 8 and total["required_public"] == 28
            and total["required_theorems"] == 25 and total["required_definitions"] == 3
            and total["required_inductives"] == 0, "Audit required totals")
    require(total["declarations"] == len(declarations) == sum(r["declarations"] for r in origins.values()), "Dynamic declaration total")
    require(total["private"] == sum(r["private"] for r in declarations.values())
            and total["exported"] == sum(r["exported"] for r in declarations.values()), "Audit visibility totals")
    require(set(total["allowed_axioms"]) == STD3
            and set(total["distinct_axioms"]) == {a for r in declarations.values() for a in r["axioms"]}, "Audit axiom totals")
    verification = {
        "schema": "collared-area-degree-independent-evidence-verification-63e3/v1",
        "source_commit": current_commit, "pr_head_sha": producer["PR_HEAD_SHA"],
        "integration_base_sha": parents[1], "run_id": producer["GITHUB_RUN_ID"],
        "run_attempt": producer["GITHUB_RUN_ATTEMPT"], "build_status": good,
        "archive_sha256": archive_hash, "archive_files": len(inventory) + 1,
        "source_files_checked_against_git": sum(name.startswith("source/") for name in inventory),
        "compiler_sha256": identity["compiler_sha256"], "fresh_roots": 9,
        "strict_inputs_stable": True, "inherited_inputs_stable": True,
        "owned_output_files": len(outputs), "output_parts_by_module": parts,
        "audit_modules": 8, "required_public_heads": 28,
        "audit_declarations": len(declarations), "audit_private": total["private"],
        "audit_exported": total["exported"], "recursive_axioms": sorted(total["distinct_axioms"]),
        "borrowed_dependency_bytes_rehashed": False,
        "borrowed_receipts_crosslinked": True,
        "borrowed_inventory_files": len(borrowed),
        "verifier_sha256": file_hash(__file__),
        "acceptance": "evidence-bytes-and-audit-consistency-only; independent-original-contract-review-required",
    }
    (evidence / "verification.json").write_text(json.dumps(verification, indent=2, sort_keys=True) + "\n")
    print("COLLARED_AREA_DEGREE_EVIDENCE_VERIFIED " + json.dumps(verification, sort_keys=True))


if __name__ == "__main__":
    main()
