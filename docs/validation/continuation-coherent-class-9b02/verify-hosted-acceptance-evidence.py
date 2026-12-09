#!/usr/bin/env python3
"""Check an authenticated hosted packet; never grant mathematical acceptance.

The caller must obtain the provider artifact and job documents through the
authenticated repository API. This program checks their bindings and the
downloaded bytes; it does not authenticate arbitrary local JSON documents.
No Lean invocation, network access, repository mutation or blueprint edit occurs.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import zipfile

PREFIX = "JainFirst.Unconditional.ContinuationCoherentClass."
IMPLEMENTATION, AUDIT = PREFIX + "Implementation", PREFIX + "Audit"
ROOTS = sorted([IMPLEMENTATION, AUDIT])
REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/paper-gap-20261209-9b02"
WORKFLOW = ".github/workflows/continuation-coherent-class-9b02.yml"
CONTRIBUTION = "ci/lean/contributions/continuation-coherent-class-9b02.json"
SPEC = {"action": "capped-weights--continuation-coherent-class-addition",
        "roots": [IMPLEMENTATION], "audits": [AUDIT]}
COMPILER_SHA = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
STD3 = {"propext", "Classical.choice", "Quot.sound"}
FACETS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
MARKER = "CONTINUATION_COHERENT_CLASS_"
MARKER_KINDS = {"PUBLIC", "CONTRACT", "AXIOMS", "ORIGIN", "TOTAL"}
DECL_KINDS = {"axiom", "definition", "theorem", "opaque", "quotient",
              "inductive", "constructor", "recursor"}


class EvidenceError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise EvidenceError(message)


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def unique_json_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"Duplicate JSON key: {key}")
        result[key] = value
    return result


def loads(text):
    return json.loads(text, object_pairs_hook=unique_json_pairs)


def read_json(path):
    return loads(Path(path).read_text())


def provider_document(path):
    value = read_json(path)
    for _ in range(5):
        require(not isinstance(value, dict) or value.get("isError") is not True,
                "Provider document contains an error")
        if isinstance(value, dict) and "structuredContent" in value:
            value = value["structuredContent"]
        elif isinstance(value, dict) and isinstance(value.get("content"), str):
            value = loads(value["content"])
        else:
            return value
    raise EvidenceError("Unsupported nested provider document")


def safe_path(name):
    path = PurePosixPath(name)
    require(name and not path.is_absolute() and ".." not in path.parts
            and "\\" not in name and str(path) == name,
            f"Unsafe or noncanonical evidence path: {name!r}")
    return path


def git_bytes(repo, source, name):
    safe_path(name)
    return subprocess.check_output(["git", "show", source + ":" + name], cwd=repo)


def source_inventory(audit_source):
    """Read the actual literal inventory, not a guessed output total."""
    owners_block = audit_source.split("let owners : Array Name := #[", 1)[1].split("]", 1)[0]
    owners = re.findall(r"`([A-Za-z0-9_.]+)", owners_block)
    required_block = audit_source.split("let required : Array (Name × Name × String) := #[", 1)[1]
    required_block = required_block.split("]\n  unless owners.size", 1)[0]
    required = re.findall(r'\(`([A-Za-z0-9_.]+), `([A-Za-z0-9_.]+), "([a-z]+)"\)', required_block)
    bodies_block = audit_source.split("let contractDefinitions : Array Name := #[", 1)[1]
    bodies_block = bodies_block.split("]\n  for contractName", 1)[0]
    bodies = re.findall(r"`([A-Za-z0-9_.]+)", bodies_block)
    require(owners == [IMPLEMENTATION], "Unexpected implementation owner inventory")
    require(len(required) == 71 and len(bodies) == 26,
            "Reviewed source inventory changed: review the new inventory explicitly")
    require(len({r[0] for r in required}) == len(required), "Duplicate required source head")
    require(len(set(bodies)) == len(bodies), "Duplicate source contract body")
    require(all(owner == IMPLEMENTATION for _, owner, _ in required), "Unexpected source owner")
    require(set(bodies) <= {name for name, _, kind in required if kind == "definition"},
            "Contract body lacks a required definition")
    return {"owners": owners, "required": required, "bodies": bodies}


def unique_rows(rows, key, label):
    values = [row[key] for row in rows]
    require(len(set(values)) == len(values), f"Duplicate {label}")
    return dict(zip(values, rows))


def natural(value):
    return type(value) is int and value >= 0


def validate_transcript(text, inventory):
    """Validate complete machine rows; human interpretation is still required."""
    rows = collections.defaultdict(list)
    sequence = []
    other_lines = []
    for line_number, line in enumerate(text.splitlines(), 1):
        if MARKER not in line:
            if line.strip():
                require(not re.search(r"(?:^|\s)(?:error|warning):", line),
                        f"Diagnostic in strict audit log at line {line_number}")
                other_lines.append({"line": line_number, "text": line})
            continue
        before, rest = line.split(MARKER, 1)
        require(not before.strip() or re.fullmatch(r".*?:\d+:\d+:\s*(?:info|information):\s*", before),
                f"Unexpected marker prefix at line {line_number}")
        kind, separator, payload = rest.partition(" ")
        require(separator and kind in MARKER_KINDS, f"Unknown audit marker at line {line_number}")
        row = loads(payload)
        require(isinstance(row, dict), "Audit row is not an object")
        rows[kind].append(row)
        sequence.append(kind)
    require(sequence and sequence[-1] == "TOTAL" and len(rows["TOTAL"]) == 1,
            "Missing or repeated terminal TOTAL")
    required = inventory["required"]
    required_by_name = {name: (owner, kind) for name, owner, kind in required}
    require([r["name"] for r in rows["PUBLIC"]] == [r[0] for r in required],
            "Public heads differ from the complete ordered source inventory")
    public = unique_rows(rows["PUBLIC"], "name", "public head")
    for name, row in public.items():
        owner, kind = required_by_name[name]
        require(row["module"] == owner and row["kind"] == kind, "Public origin/kind mismatch")
        require(isinstance(row["type"], str) and row["type"].strip()
                and "⋯" not in row["type"] and "failed to pretty print" not in row["type"],
                f"Incomplete public type: {name}")
        require(natural(row["type_fingerprint"]), "Invalid public type fingerprint")
        levels = row["level_parameters"]
        require(isinstance(levels, list) and all(isinstance(v, str) for v in levels)
                and len(set(levels)) == len(levels), "Invalid universe-parameter inventory")
    expected_bodies = [name for name, _, _ in required if name in inventory["bodies"]]
    require([r["name"] for r in rows["CONTRACT"]] == expected_bodies,
            "Contract bodies differ from the complete source inventory")
    contracts = unique_rows(rows["CONTRACT"], "name", "contract body")
    for name, row in contracts.items():
        require(row["module"] == required_by_name[name][0], "Contract origin mismatch")
        require(isinstance(row["body"], str) and row["body"].strip()
                and "⋯" not in row["body"] and "failed to pretty print" not in row["body"],
                f"Incomplete contract body: {name}")
        require(natural(row["body_fingerprint"]), "Invalid contract fingerprint")
    axioms = unique_rows(rows["AXIOMS"], "name", "actual-origin declaration")
    require(axioms, "Empty actual-origin inventory")
    for name, row in axioms.items():
        require(row["module"] in inventory["owners"] and row["kind"] in DECL_KINDS,
                "Invalid actual origin or declaration kind")
        require(all(type(row[k]) is bool for k in ("private", "exported", "required_public")),
                "Invalid declaration flags")
        require(row["required_public"] == (name in public), "Required-public flag mismatch")
        require(natural(row["type_fingerprint"]), "Invalid actual-origin type fingerprint")
        deps = row["axioms"]
        require(isinstance(deps, list) and len(set(deps)) == len(deps) and set(deps) <= STD3,
                f"Unexpected recursive axiom or duplicate axiom in {name}")
        if name in public:
            p = public[name]
            require(not row["private"] and row["exported"]
                    and row["module"] == p["module"] and row["kind"] == p["kind"]
                    and row["type_fingerprint"] == p["type_fingerprint"],
                    f"Public/actual-origin mismatch: {name}")
    require(set(public) <= set(axioms), "Required public declaration omitted from origin audit")
    origins = unique_rows(rows["ORIGIN"], "module", "origin summary")
    require(set(origins) == set(inventory["owners"]), "Origin-summary inventory mismatch")
    def check_summary(summary, members, selected):
        counts = {"declarations": len(members),
                  "private": sum(r["private"] for r in members),
                  "exported": sum(r["exported"] for r in members),
                  "required_public": len(selected),
                  "required_theorems": sum(r[2] == "theorem" for r in selected),
                  "required_definitions": sum(r[2] == "definition" for r in selected),
                  "required_inductives": sum(r[2] == "inductive" for r in selected)}
        require(all(type(summary[k]) is int and summary[k] == value for k, value in counts.items()),
                "Audit summary counts disagree with actual rows")
        union = set().union(*(set(r["axioms"]) for r in members))
        require(len(summary["distinct_axioms"]) == len(set(summary["distinct_axioms"]))
                and set(summary["distinct_axioms"]) == union, "Axiom-union summary mismatch")
    for owner, summary in origins.items():
        check_summary(summary, [r for r in axioms.values() if r["module"] == owner],
                      [r for r in required if r[1] == owner])
    expected_sequence = []
    for name, _, _ in required:
        expected_sequence.append("PUBLIC")
        if name in inventory["bodies"]:
            expected_sequence.append("CONTRACT")
    for owner in inventory["owners"]:
        expected_sequence.extend(["AXIOMS"] * sum(r["module"] == owner for r in axioms.values()))
        expected_sequence.append("ORIGIN")
    expected_sequence.append("TOTAL")
    require(sequence == expected_sequence, "Audit phases differ from the reviewed emitter order")
    total = rows["TOTAL"][0]
    check_summary(total, list(axioms.values()), required)
    require(type(total["modules"]) is int and total["modules"] == len(origins)
            and set(total["allowed_axioms"]) == STD3 and len(total["allowed_axioms"]) == 3,
            "Total owner/allowed-axiom inventory mismatch")
    return {"public": list(public.values()), "contracts": list(contracts.values()),
            "actual_origin": list(axioms.values()), "origins": list(origins.values()),
            "total": total, "other_log_lines": other_lines,
            "scope": "Machine completeness and consistency only; inspect full types and bodies independently."}


def validate_packet(args):
    require(re.fullmatch(r"[0-9a-f]{40}", args.source_commit), "Use a full immutable commit SHA")
    artifacts = provider_document(args.provider_artifacts)["artifacts"]
    matches = [a for a in artifacts if a["id"] == args.artifact_id]
    require(len(matches) == 1, "Artifact absent or duplicated in provider listing")
    artifact = matches[0]
    require(artifact["workflow_run"]["id"] == args.run_id
            and artifact["workflow_run"]["head_sha"] == args.source_commit
            and artifact["workflow_run"]["head_branch"] == BRANCH,
            "Provider artifact source/run mismatch")
    require(artifact["name"] == f"continuation-coherent-class-9b02-{args.run_id}-{args.attempt}",
            "Artifact name/run-attempt mismatch")
    require(artifact["digest"] == "sha256:" + sha(args.artifact_zip)
            and artifact["size_in_bytes"] == args.artifact_zip.stat().st_size,
            "Provider ZIP digest/size mismatch")
    jobs = provider_document(args.provider_jobs)["jobs"]
    jobs = [j for j in jobs if j["name"] == "scoped-proof-check" and j["run_id"] == args.run_id
            and j["run_attempt"] == args.attempt and j["head_sha"] == args.source_commit]
    require(len(jobs) == 1, "Unique exact-source scoped job missing")
    job = jobs[0]
    for name in ("Plan and bind the complete implementation and exhaustive audit",
                 "Incremental dependencies and fresh owned-root checks",
                 "Collect exact source and bounded owned compiler evidence"):
        steps = [s for s in job["steps"] if s["name"] == name]
        require(len(steps) == 1 and steps[0]["status"] == "completed"
                and steps[0]["conclusion"] == "success", f"Required provider step did not pass: {name}")
    packet = args.packet.resolve()
    manifest = read_json(packet / "manifest.json")
    require(manifest["schema"] == "continuation-coherent-class-raw-evidence-9b02/v1",
            "Unknown packet schema")
    require(manifest["source_commit"] == args.source_commit and manifest["contribution"] == SPEC
            and manifest["owned_roots"] == ROOTS, "Packet source/contribution mismatch")
    require(manifest["build_status"] == "strict-roots-passed-review-required"
            and manifest["build_step_outcome"] == "success",
            "Packet does not record a successful build")
    producer = manifest["producer"]
    expected_producer = {"GITHUB_RUN_ID": str(args.run_id), "GITHUB_RUN_ATTEMPT": str(args.attempt),
                         "GITHUB_SHA": args.source_commit, "GITHUB_WORKFLOW_SHA": args.source_commit,
                         "GITHUB_REPOSITORY": REPOSITORY, "GITHUB_EVENT_NAME": "push",
                         "GITHUB_REF": "refs/heads/" + BRANCH,
                         "GITHUB_WORKFLOW_REF": REPOSITORY + "/" + WORKFLOW + "@refs/heads/" + BRANCH}
    require(producer == expected_producer, "Producer identity mismatch")
    inventory = manifest["files"]
    with zipfile.ZipFile(args.artifact_zip) as archive:
        names = archive.namelist()
        require(len(names) == len(set(names)), "Duplicate ZIP member")
        require(set(names) == set(inventory) | {"manifest.json"}, "ZIP/manifest member set mismatch")
        for name in names:
            safe_path(name)
            member = archive.getinfo(name)
            mode = member.external_attr >> 16
            require(not stat.S_ISLNK(mode) and not member.is_dir(), "Nonregular ZIP member")
            path = packet.joinpath(*PurePosixPath(name).parts)
            require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(packet),
                    "Unsafe extracted packet member")
            with archive.open(member) as stream:
                zipped_sha = hashlib.file_digest(stream, "sha256").hexdigest()
            require(zipped_sha == sha(path) and member.file_size == path.stat().st_size,
                    f"Extracted byte mismatch: {name}")
            if name != "manifest.json":
                require(inventory[name]["sha256"] == zipped_sha
                        and inventory[name]["bytes"] == member.file_size, f"Manifest mismatch: {name}")
    source_files = [m.replace(".", "/") + ".lean" for m in ROOTS] + [CONTRIBUTION,
                    "lean-toolchain", "lakefile.toml", "lake-manifest.json", "tools/lean/ci.py",
                    "tools/lean/lean_gate.py", "tools/lean/continuation_class_constancy_577a_bootstrap.py", WORKFLOW]
    require({p[7:] for p in inventory if p.startswith("source/")} == set(source_files),
            "Frozen source inventory mismatch")
    for name in source_files:
        require((packet / "source" / name).read_bytes() == git_bytes(args.repo, args.source_commit, name),
                f"Frozen source differs from immutable Git object: {name}")
    plan = read_json(packet / "run/plan.json")
    require(plan == read_json(packet / "control/plan.json"), "Run/control plan mismatch")
    require(plan["source_commit"] == args.source_commit and plan["roots"] == ROOTS
            and plan["audits"] == [AUDIT] and plan["action"] == SPEC["action"]
            and plan["whole_project"] is False, "Unexpected fresh plan")
    require(plan["source_sha256"] == {m: sha(packet / "source" / (m.replace(".", "/") + ".lean")) for m in ROOTS},
            "Plan/source hash mismatch")
    summary = read_json(packet / "run/summary.json")
    require(summary["plan"] == plan and summary["status"] == "strict-roots-passed-review-required"
            and summary["exit_code"] == 0,
            "Build summary not successful or not source-bound")
    require(summary["identity"]["compiler_sha256"] == COMPILER_SHA, "Official compiler identity mismatch")
    require(summary["identity"]["configuration"] == {name: sha(packet / "source" / name)
            for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}, "Configuration identity mismatch")
    inherited = read_json(packet / "run/strict-inherited.json")
    require(inherited["owned_roots"] == ROOTS and inherited["inputs_stable"] is True,
            "Borrowed namespace unstable or incorrectly scoped")
    selected_run = manifest["selected_run"]
    require(isinstance(selected_run, str) and "/.lean-ci/runs/" in selected_run,
            "Invalid selected run directory")
    for destination, row in inherited["borrowed"].items():
        require(destination.startswith(selected_run + "/strict/"), "Borrowed destination outside strict namespace")
        require(not any(destination.startswith(selected_run + "/strict/" + m.replace(".", "/") + ".") for m in ROOTS),
                "Owned output borrowed into fresh namespace")
        require(re.fullmatch(r"[0-9a-f]{64}", row["sha256"]), "Invalid borrowed digest")
    strict = read_json(packet / "run/strict-results.json")
    require(strict["audits"] == [AUDIT], "Strict audit scope mismatch")
    require([r["module"] for r in strict["records"]] == [IMPLEMENTATION, AUDIT],
            "Missing, repeated or incorrectly ordered fresh roots")
    records = {r["module"]: r for r in strict["records"]}
    for module, record in records.items():
        require(record["status"] == "passed" and record["exit_code"] == 0
                and record["inputs_stable"] is True and record["compiler_sha256"] == COMPILER_SHA
                and record["source_sha256"] == plan["source_sha256"][module], f"Failed/stale fresh root: {module}")
        source = module.replace(".", "/") + ".lean"
        stem = "strict/" + module.replace(".", "/")
        command = record["compiler_command"]
        require(command[1:4] == ["-DwarningAsError=true", "-j1", "-M10000"]
                and len(command) == 9 and command[4] == "-o" and command[6] == "-i"
                and command[5] == selected_run + "/" + stem + ".olean"
                and command[7] == selected_run + "/" + stem + ".ilean"
                and command[8].endswith("/" + source), "Fresh compiler command differs from reviewed gate")
        require(record["command"][1:] == command[1:]
                and "/.lean-ci/toolchains/" in record["command"][0]
                and record["command"][0].endswith("/bin/lean"), "Unrecognized compiler-gate invocation")
        log = "run/logs/" + module + ".log"
        require(sha(packet / log) == record["log_sha256"], "Strict log hash mismatch")
        expected_outputs = {stem + suffix for suffix in FACETS}
        require(set(record["outputs_sha256"]) == expected_outputs, "Missing or unexpected fresh output facets")
        for relative, digest in record["outputs_sha256"].items():
            member = "run/" + relative
            require(sha(packet / member) == digest == inventory[member]["sha256"], "Fresh output hash mismatch")
            require(inventory[member]["mtime_ns"] >= int(record["started_unix"] * 1_000_000_000),
                    "Owned output predates fresh compiler invocation")
        require(record["elapsed_seconds"] >= 0 and record["started_unix"] > 0, "Invalid compiler timing")
        for imported, digest in record["imports_sha256"].items():
            for owner in ROOTS:
                owner_stem = owner.replace(".", "/")
                if "/" + owner_stem + "." in imported:
                    require(module == AUDIT and owner == IMPLEMENTATION
                            and imported.startswith(selected_run + "/strict/"), "Owned dependency used cached artifacts")
                    relative = imported[len(selected_run) + 1:]
                    require(records[IMPLEMENTATION]["outputs_sha256"].get(relative) == digest,
                            "Audit did not import the freshly compiled Implementation facet")
    implementation_outputs = records[IMPLEMENTATION]["outputs_sha256"]
    require(all(records[AUDIT]["imports_sha256"].get(selected_run + "/" + relative) == digest
                for relative, digest in implementation_outputs.items()), "Audit omitted a fresh Implementation facet")
    audit_source = (packet / "source" / (AUDIT.replace(".", "/") + ".lean")).read_text()
    transcript = validate_transcript((packet / "run/logs" / (AUDIT + ".log")).read_text(), source_inventory(audit_source))
    return {"schema": "coherent-class-hosted-evidence-machine-review/v1",
            "verdict": "Machine evidence checks passed; independent mathematical acceptance still required",
            "source_commit": args.source_commit, "run_id": args.run_id, "attempt": args.attempt,
            "job_id": job["id"], "provider_job_status": job["status"],
            "artifact_id": args.artifact_id, "zip_sha256": sha(args.artifact_zip),
            "manifest_sha256": sha(packet / "manifest.json"), "payload_files": len(inventory),
            "fresh_roots": ROOTS, "fresh_facets": 12, "transcript": transcript,
            "limits": ["Provider documents must be independently authenticated; local JSON alone cannot establish provenance.",
                       "Borrowed dependency binaries are omitted from the bounded packet; original before/after stability is recorded by the unchanged authenticated producer gate.",
                       "Full public types and contract bodies require semantic review against the original paper contract.",
                       "No blueprint status change, merge authorization or unconditional Jain result is granted by this program."]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("repo", "packet", "artifact-zip", "provider-artifacts", "provider-jobs", "output"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--source-commit", required=True)
    for name in ("artifact-id", "run-id", "attempt"):
        parser.add_argument("--" + name, required=True, type=int)
    args = parser.parse_args()
    try:
        result = validate_packet(args)
    except (EvidenceError, KeyError, ValueError, OSError, IndexError, subprocess.CalledProcessError) as error:
        result = {"schema": "coherent-class-hosted-evidence-machine-review/v1", "verdict": "REJECTED",
                  "reason": str(error), "source_commit": args.source_commit,
                  "run_id": args.run_id, "attempt": args.attempt, "mathematical_acceptance": False}
        code = 1
    else:
        code = 0
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({key: value for key, value in result.items() if key != "transcript"}, indent=2))
    return code


if __name__ == "__main__":
    sys.exit(main())
