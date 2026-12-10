#!/usr/bin/env python3
"""Verify the completed native hosted five-root DAG-audit artifact.

This is a distinct variant. The historical string-repr verifier is preserved.
Every raw root must have a complete exact-schema postorder expression graph;
closedness is recomputed independently and all emitted nodes must be reachable.
No Lean compilation is performed.

Requires full official run-attempt/artifact responses and the normal evidence
ZIP. Raw fallback artifacts are progress-only and are not accepted here.
The ZIP remains intact. No network request, cache restoration or Git mutation
occurs. Hosted compiler/dependency bytes absent from the archive are explicitly
reported as unavailable; their local rehash is never claimed.
"""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import tarfile
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
BRANCH = "astra-573d-paper-gap"
PR = "199"
ANCHOR = "8657d7b9cd522c188d968a8cafa7407a5627bcf7"
ABI = "46bc52e7df9951794fac271d46a5013a"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
P = "JainFirst.Unconditional.ContinuationBreakingValueUniqueness"
ROOTS = {P + "." + s for s in ("Core", "Family", "Classes", "Paper", "Audit")}
ORIGINS = ROOTS - {P + ".Audit"}
FACETS = {".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
WORKFLOW = ".github/workflows/continuation-breaking-value-uniqueness-check-573d.yml"
HELPER = "tools/lean/continuation_breaking_value_uniqueness_evidence_573d.py"
CONTRIBUTION = "ci/lean/contributions/continuation-breaking-value-uniqueness-573d.json"
PINNED = {
    "JainFirst/Unconditional/ContinuationBreakingValueUniqueness/Core.lean": "4c8a25f222e16753bc6fc156acbeb84da283c407113836d71fdaa086f8e1f5af",
    "JainFirst/Unconditional/ContinuationBreakingValueUniqueness/Family.lean": "e23f1453c5263070a182308f2ad9440696bfceaa87677f331acce3a46c509630",
    "JainFirst/Unconditional/ContinuationBreakingValueUniqueness/Classes.lean": "30b8aba1b29b8cd0719d9e2be4e04fdaf16b88eb1d748b537e2c420f9dbb7eac",
    "JainFirst/Unconditional/ContinuationBreakingValueUniqueness/Paper.lean": "115c3e93523e922dbfdf237d14f5349c2dfc10d2b2ff23006b8954a84fcc644b",
    "JainFirst/Unconditional/ContinuationBreakingValueUniqueness/Audit.lean": "fbc39d5bac92b81dd1b2496e64cb5ec514e4bb682753f49e5e6f62cc8241d852",
    CONTRIBUTION: "f6760a3b8f41f6a2aa2fe645bf2a07f4af2513463bb31469e39f588ef3d37a32",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/local_ci.py": "860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
    ".github/workflows/lean-ci.yml": "1810ad87399d2b1814c2b6eed86401532c14db881e8d9961d6db48a500982c45",
    HELPER: "f67c2f51f391f441e1fb8ae43e5b44a7a62d73ef6e6805d6f7f92273d993f566",
    WORKFLOW: "c188a67f45cbbfe7618a06438e98a828d457abd127b8cc863b6c5fb98a12d0d8",
}
DATA = {P + ".SuppliedCorrections." + s for s in
        ("threshold", "inverseBound", "phase", "inverse", "correction", "normBound")}
PROOFS = {P + ".SuppliedCorrections." + s for s in
          ("start_le", "inverseBound_pos", "derivative_comp_inverse", "norm_inverse_le",
           "inverse_range", "correction_range", "correction_zero", "normBound_tendsto",
           "correction_norm_le")}
FIELDS = DATA | PROOFS
REQUIRED = {
    "Core": ("inverse_apply_derivative_of_mem_range", "inverse_centre_eq_of_known_zero",
             "norm_inverse_centre_le_of_known_zero", "norm_inverse_centre_le_of_quadratic",
             "norm_le_two_inverse_centre_of_value_remainder", "eq_of_zeros_mem_range_of_quadratic",
             "norm_spatial_remainder_le_value", "norm_spatial_offset_remainder_le_value",
             "framed_section_remainder_le_value", "exists_fixed_value_absorption"),
    "Family": ("SuppliedCorrections", "SuppliedCorrections.mk", "ValueUniqueAfter",
               "ValueUniqueAfter.mono", "exists_value_uniqueness", "FamilyValueUniqueness",
               "familyValueUniqueness", "exists_common_constants"),
    "Classes": ("CompactSuppliedAt", "compactCorrectionThreshold", "CompactValueUniqueAfter",
                "compact_exists_value_uniqueness", "compact_value_unique_mono",
                "CompactFiniteValueUniqueness", "compactFiniteValueUniqueness", "MovingSuppliedAt",
                "movingCorrectionThreshold", "MovingValueUniqueAfter", "moving_exists_value_uniqueness",
                "moving_value_unique_mono", "MovingFiniteValueUniqueness", "movingFiniteValueUniqueness"),
    "Paper": ("PaperValueUniqueness", "paperValueUniqueness_of_nonnegative", "paperValueUniqueness"),
}
REQUIRED_ORIGIN = {P + "." + n: P + "." + owner for owner, names in REQUIRED.items() for n in names}
CONTRACTS = {P + "." + n for n in (
    "ValueUniqueAfter", "FamilyValueUniqueness", "CompactSuppliedAt", "compactCorrectionThreshold",
    "CompactValueUniqueAfter", "CompactFiniteValueUniqueness", "MovingSuppliedAt",
    "movingCorrectionThreshold", "MovingValueUniqueAfter", "MovingFiniteValueUniqueness",
    "PaperValueUniqueness")}
MAX_JSON = 64 * 1024**2
DAG_DECODER_SHA256 = "8bd6e5cc13519f7c84118eaf1fb8856ab5dee2ce3115c0090707b62288e433ab"
DAG_FORMAT = "lean-expr-dag-v1"


def load_dag_decoder():
    path = Path(__file__).with_name("lean_expr_dag_v1.py")
    require(sha_file(path) == DAG_DECODER_SHA256, "Independent DAG decoder source changed")
    spec = importlib.util.spec_from_file_location("jain_independent_expr_dag_v1", path)
    require(spec is not None and spec.loader is not None, "Missing DAG decoder module")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.LeanExprDAG()

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()

def sha_stream(stream):
    h = hashlib.sha256()
    for block in iter(lambda: stream.read(1024 * 1024), b""):
        h.update(block)
    return h.hexdigest()

def sha_file(path):
    with Path(path).open("rb") as stream:
        return sha_stream(stream)

def read_json(path):
    return json.loads(Path(path).read_text())

def valid_sha(value, length=64):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{" + str(length) + "}", value) is not None

def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo)

def named(rows, description):
    result = {row["name"]: row for row in rows}
    require(len(result) == len(rows), "Duplicate " + description)
    return result

def audit_row(groups, raw, dag):
    marker = b"CONTINUATION_VALUE_UNIQUENESS_"
    if marker not in raw:
        return
    label, payload = raw.split(marker, 1)[1].split(b" ", 1)
    label = label.decode("ascii")
    row = json.loads(payload)
    if label == "EXPR_NODE":
        dag.add(row)
        return
    require(label in groups, "Unexpected audit record kind: " + label)
    semantic = ()
    raw_field = None
    if label == "PUBLIC":
        require(type(row["type"]) is str and row["type"] and "⋯" not in row["type"], "Incomplete public type")
        semantic = ("type",)
        raw_field = "type_expr"
    elif label in {"DEFINITION", "PROJECTION_PROOF"}:
        require(type(row["body"]) is str and row["body"] and "⋯" not in row["body"], "Incomplete semantic body")
        semantic = ("body",)
        raw_field = "body_expr"
    if raw_field is not None:
        reference = row.pop(raw_field)
        dag.root(reference, row["name"], raw_field, require_closed=True)
        row[raw_field + "_dag"] = reference
        row[raw_field + "_reference_sha256"] = sha_bytes(
            json.dumps(reference, sort_keys=True, separators=(",", ":")).encode())
    for field in semantic:
        value = row.pop(field).encode()
        row[field + "_bytes"] = len(value)
        row[field + "_sha256"] = sha_bytes(value)
    groups[label].append(row)

def check_audit(groups, dag):
    require(len(groups["TOTAL"]) == 1, "Missing or repeated audit total")
    total = groups["TOTAL"][0]
    axioms = named(groups["AXIOMS"], "axiom declarations")
    public = named(groups["PUBLIC"], "public types")
    definitions = named(groups["DEFINITION"], "definition bodies")
    proof_bodies = named(groups["PROJECTION_PROOF"], "proof projection bodies")
    origins = {row["module"]: row for row in groups["ORIGIN"]}
    require(set(origins) == ORIGINS and len(groups["ORIGIN"]) == 4, "Wrong actual origins")
    require(set(public) == {n for n, r in axioms.items() if r["exported"]}, "Exported-type coverage mismatch")
    require(set(definitions) == {n for n, r in axioms.items() if r["kind"] == "definition"},
            "Definition-body coverage mismatch")
    require(set(proof_bodies) == PROOFS, "Wrong complete proof-projection inventory")
    require({n for n, r in public.items() if r["structure_field"]} == FIELDS, "Wrong complete field-type inventory")
    require({n for n, r in definitions.items() if r["structure_field"]} == DATA, "Wrong data-field bodies")
    require({n for n, r in public.items() if r["required_public"]} == set(REQUIRED_ORIGIN),
            "Wrong exact 35 public heads")
    require({n for n, r in definitions.items() if r["contract"]} == CONTRACTS, "Wrong 11 contract bodies")
    observed = set()
    for name, row in axioms.items():
        require(row["module"] in ORIGINS, "Foreign actual-origin declaration")
        require(set(row["axioms"]) <= ALLOWED, "Unexpected recursive axiom in " + name)
        observed.update(row["axioms"])
        if name in FIELDS:
            require(row["kind"] == ("definition" if name in DATA else "theorem"), "Wrong field kind")
    for name, owner in REQUIRED_ORIGIN.items():
        require(public[name]["module"] == owner, "Wrong required-head origin")
        expected_kind = ("inductive" if name == P + ".SuppliedCorrections" else
                         "constructor" if name == P + ".SuppliedCorrections.mk" else
                         "definition" if name in CONTRACTS else "theorem")
        require(public[name]["kind"] == expected_kind, "Wrong required-head kind")
    for owner, row in origins.items():
        members = [r for r in axioms.values() if r["module"] == owner]
        require(row["declarations"] == len(members), "Wrong origin declaration total")
        require(row["private"] == sum(r["private"] for r in members), "Wrong origin private total")
        require(row["exported"] == sum(r["exported"] for r in members), "Wrong origin exported total")
        require(row["required_public"] == len(REQUIRED[owner.rsplit(".", 1)[1]]), "Wrong origin required heads")
        union = set().union(*(set(r["axioms"]) for r in members))
        require(set(row["distinct_axioms"]) == union, "Wrong origin axiom union")
    expected = {"origins": 4, "declarations": len(axioms), "private": sum(r["private"] for r in axioms.values()),
                "exported": len(public), "required_public": 35, "printed_definition_bodies": len(definitions),
                "printed_projection_proofs": 9, "required_contract_definitions": 11,
                "required_structure_fields": 15, "required_data_fields": 6, "required_proof_fields": 9}
    for key, value in expected.items():
        require(total[key] == value, "Wrong final audit total: " + key)
    require(set(total["allowed_axioms"]) == ALLOWED and set(total["distinct_axioms"]) == observed,
            "Wrong final axiom inventory")
    require(total["raw_expression_format"] == DAG_FORMAT, "Wrong final raw-expression format")
    require(total["expr_dag_roots"] == len(public) + len(definitions) + len(proof_bodies),
            "Wrong full semantic expression-root inventory")
    graph = dag.finish(total["expr_dag_nodes"], total["expr_dag_roots"], require_closed=True)
    return {"total": total, "origins": list(origins.values()), "expression_dag": graph,
            "semantic_rows": {"public_types": list(public.values()), "definition_bodies": list(definitions.values()),
                              "projection_proofs": list(proof_bodies.values())}}

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--artifact-zip", type=Path, required=True)
    p.add_argument("--provider-run-json", type=Path, required=True)
    p.add_argument("--provider-artifact-json", type=Path, required=True)
    p.add_argument("--expected-run-id", type=int, required=True)
    p.add_argument("--expected-attempt", type=int, required=True)
    p.add_argument("--expected-artifact-id", type=int, required=True)
    p.add_argument("--expected-head", required=True)
    p.add_argument("--output", type=Path, required=True)
    args = p.parse_args()
    repo = args.repo.resolve()
    require(valid_sha(args.expected_head, 40), "Invalid expected branch head")
    run = read_json(args.provider_run_json)
    artifact = read_json(args.provider_artifact_json)
    expected_run = {"id": args.expected_run_id, "run_attempt": args.expected_attempt,
                    "head_sha": args.expected_head, "head_branch": BRANCH, "event": "pull_request",
                    "path": WORKFLOW, "status": "completed", "conclusion": "success"}
    require(all(run.get(k) == v for k, v in expected_run.items()), "Provider run is not the exact successful attempt")
    require(all(run.get(k, {}).get("full_name") == REPO for k in ("repository", "head_repository")),
            "Wrong provider repository identity")
    name = f"continuation-breaking-value-uniqueness-check-573d-{args.expected_run_id}-{args.expected_attempt}"
    require(artifact.get("id") == args.expected_artifact_id and artifact.get("name") == name, "Wrong artifact identity")
    require(artifact.get("expired") is False, "Provider artifact expired")
    require(artifact.get("workflow_run", {}).get("id") == args.expected_run_id
            and artifact["workflow_run"].get("head_sha") == args.expected_head, "Wrong artifact producer")
    require(isinstance(artifact.get("digest"), str) and re.fullmatch(r"sha256:[0-9a-f]{64}", artifact["digest"]),
            "Missing provider digest")
    require(args.artifact_zip.stat().st_size == artifact["size_in_bytes"], "Provider ZIP size mismatch")
    zip_sha = sha_file(args.artifact_zip)
    require("sha256:" + zip_sha == artifact["digest"], "Provider ZIP digest mismatch")
    groups = {k: [] for k in ("AXIOMS", "PUBLIC", "DEFINITION", "PROJECTION_PROOF", "ORIGIN", "TOTAL")}
    dag = load_dag_decoder()
    payload, captured = {}, {}
    audit_log_name = "run/logs/" + P + ".Audit.log"
    with zipfile.ZipFile(args.artifact_zip) as zipped:
        entries = zipped.infolist()
        require(len(entries) == 3 and {e.filename for e in entries} == {"manifest.json", "evidence.tar.gz", "evidence.sha256"},
                "Not the normal evidence ZIP inventory; raw fallback is progress-only")
        for entry in entries:
            require(not entry.is_dir() and not entry.flag_bits & 1
                    and stat.S_IFMT(entry.external_attr >> 16) in (0, stat.S_IFREG), "Nonregular/encrypted ZIP member")
        require(zipped.getinfo("manifest.json").file_size <= MAX_JSON
                and zipped.getinfo("evidence.sha256").file_size <= 256, "Oversized outer metadata")
        manifest_raw = zipped.read("manifest.json")
        manifest = json.loads(manifest_raw)
        checksum = zipped.read("evidence.sha256").decode("ascii").split()
        require(len(checksum) == 2 and valid_sha(checksum[0]) and checksum[1] == "evidence.tar.gz", "Bad inner checksum")
        with zipped.open("evidence.tar.gz") as stream:
            require(sha_stream(stream) == checksum[0], "Inner evidence digest mismatch")
        with zipped.open("evidence.tar.gz") as compressed, tarfile.open(fileobj=compressed, mode="r|gz") as packed:
            seen = set()
            for member in packed:
                path = PurePosixPath(member.name)
                require(member.isfile() and not path.is_absolute() and ".." not in path.parts
                        and path.as_posix() == member.name, "Unsafe/nonregular TAR member")
                require(member.name not in seen, "Duplicate TAR member")
                seen.add(member.name)
                stream = packed.extractfile(member)
                require(stream is not None, "Missing TAR payload")
                with stream:
                    if member.name == "manifest.json":
                        require(member.size == len(manifest_raw) and stream.read() == manifest_raw, "Outer/inner manifest mismatch")
                        continue
                    if member.name == audit_log_name:
                        h = hashlib.sha256()
                        for line in stream:
                            h.update(line)
                            audit_row(groups, line, dag)
                        digest = h.hexdigest()
                    elif member.name.startswith("source/") or member.name.endswith(".json"):
                        require(member.size <= MAX_JSON, "Oversized source/JSON payload")
                        raw = stream.read()
                        captured[member.name] = raw
                        digest = sha_bytes(raw)
                    else:
                        digest = sha_stream(stream)
                payload[member.name] = {"sha256": digest, "bytes": member.size}
    require(manifest.get("schema") == "continuation-breaking-value-uniqueness-scoped-check-evidence-573d/v1", "Wrong evidence schema")
    require(payload == manifest["files"], "Exact TAR inventory/digest mismatch")
    require("manifest.json" in seen, "Missing inner manifest")
    require(manifest["uncompressed_bytes"] == sum(r["bytes"] for r in payload.values()), "Wrong payload byte total")
    require(manifest["action"] == "continuation-maps--breaking-value-uniqueness"
            and set(manifest["owned_roots"]) == ROOTS and len(manifest["owned_roots"]) == 5
            and manifest["audit_roots"] == [P + ".Audit"], "Wrong manifest proof scope")
    require(manifest["proof_source_reference"] == ANCHOR, "Wrong ancestry anchor")
    source = manifest["source_commit"]
    require(valid_sha(source, 40) and source != args.expected_head, "Invalid or conflated integration commit")
    producer = manifest["producer"]
    expected_producer = {"GITHUB_REPOSITORY": REPO, "GITHUB_RUN_ID": str(args.expected_run_id),
                         "GITHUB_RUN_ATTEMPT": str(args.expected_attempt), "GITHUB_EVENT_NAME": "pull_request",
                         "GITHUB_SHA": source, "PR_HEAD_SHA": args.expected_head, "PR_NUMBER": PR, "PR_HEAD_REF": BRANCH}
    require(all(producer.get(k) == v for k, v in expected_producer.items()), "Wrong archived producer")
    parents = git(repo, "rev-list", "--parents", "-n", "1", source).decode().split()
    require(len(parents) == 3 and parents[0] == source and parents[2] == args.expected_head,
            "Checked source is not the exact two-parent PR integration")
    base = parents[1]
    require(producer.get("CHECKED_BASE_SHA") == base and valid_sha(producer.get("BASE_SHA"), 40), "Wrong integration base")
    subprocess.run(["git", "merge-base", "--is-ancestor", producer["BASE_SHA"], base], cwd=repo, check=True)
    subprocess.run(["git", "merge-base", "--is-ancestor", ANCHOR, args.expected_head], cwd=repo, check=True)
    workflow_sha = producer.get("GITHUB_WORKFLOW_SHA")
    require(valid_sha(workflow_sha, 40), "Missing executed workflow source revision")
    require(sha_bytes(git(repo, "show", workflow_sha + ":" + WORKFLOW)) == PINNED[WORKFLOW], "Executed workflow bytes differ")
    require({n[7:] for n in payload if n.startswith("source/")} == set(PINNED), "Wrong archived source/control set")
    for path, digest in PINNED.items():
        require(payload["source/" + path]["sha256"] == digest, "Changed reviewed source/control " + path)
        require(sha_bytes(git(repo, "show", source + ":" + path)) == digest, "Integration/source mismatch " + path)
    spec = json.loads(captured["source/" + CONTRIBUTION])
    require(spec["action"] == manifest["action"] and spec["roots"] == [P + "." + n for n in ("Core", "Family", "Classes", "Paper")]
            and spec["audits"] == [P + ".Audit"], "Changed original contribution scope")
    js = lambda n: json.loads(captured["run/" + n])
    plan, summary, strict, inherited = map(js, ("plan.json", "summary.json", "strict-results.json", "strict-inherited.json"))
    require(plan["source_commit"] == source and plan["base"] == base and plan["comparison_base"] == base, "Wrong native plan binding")
    require(plan["action"] == manifest["action"] and plan["roots"] == sorted(ROOTS)
            and plan["audits"] == [P + ".Audit"] and not plan["whole_project"], "Wrong native plan roots")
    for module in ROOTS:
        require(plan["source_sha256"][module] == PINNED["/".join(module.split(".")) + ".lean"], "Wrong plan source digest")
    require(summary["plan"] == plan and summary["status"] == "strict-roots-passed-review-required"
            and summary["exit_code"] == 0 and manifest["build_status"] == summary["status"], "Native gate did not pass")
    identity = summary["identity"]
    require(identity == manifest["identity"] and identity["compiler_sha256"] == COMPILER, "Wrong producer compiler identity")
    require(sha_bytes(json.dumps(identity, sort_keys=True).encode())[:32] == ABI, "Wrong native ABI identity")
    require(manifest["strict_results_present"] is True and manifest["borrowed_inventory_present"] is True
            and manifest["borrowed_dependency_files_included"] is False, "Wrong availability claims")
    require(inherited["inputs_stable"] is True and set(inherited["owned_roots"]) == ROOTS, "Changed inherited inputs")
    records = {r["module"]: r for r in strict["records"]}
    require(set(records) == ROOTS and len(strict["records"]) == 5 and strict["audits"] == [P + ".Audit"], "Wrong five fresh records")
    stems = {n: PurePosixPath(*n.split(".")) for n in ROOTS}
    fresh_roots, root_report = set(), {}
    for module, record in records.items():
        require(record["status"] == "passed" and record["exit_code"] == 0 and record["inputs_stable"] is True, "Failed/changed fresh root")
        require(record["compiler_sha256"] == COMPILER and record["source_sha256"] == plan["source_sha256"][module], "Wrong record identity")
        command = record["compiler_command"]
        require(all(flag in command for flag in ("-DwarningAsError=true", "-j1", "-M10000")), "Wrong hosted strict flags")
        require(record["command"][1:] == command[1:], "Gate/compiler argument mismatch")
        destination = PurePosixPath(command[command.index("-o") + 1])
        rel = stems[module].with_suffix(".olean")
        require(destination.parts[-len(rel.parts):] == rel.parts, "Wrong owned destination")
        fresh = PurePosixPath(*destination.parts[:-len(rel.parts)])
        require(fresh.name == "strict", "Wrong fresh namespace")
        fresh_roots.add(fresh)
        require(command[command.index("-i") + 1] == str(fresh / stems[module].with_suffix(".ilean")), "Wrong .ilean destination")
        require(command[-1].endswith("/" + str(stems[module].with_suffix(".lean"))), "Wrong compiled source")
        outputs = record["outputs_sha256"]
        require(set(outputs) == {"strict/" + str(stems[module]) + s for s in FACETS}, "Wrong six fresh output facets")
        for path, digest in outputs.items():
            require(payload["run/" + path]["sha256"] == digest, "Changed fresh output")
        log = "run/logs/" + module + ".log"
        require(payload[log]["sha256"] == record["log_sha256"], "Changed complete compiler log")
        root_report[module] = {"source_sha256": record["source_sha256"], "log_sha256": record["log_sha256"],
                               "output_facets": len(outputs), "elapsed_seconds": record["elapsed_seconds"]}
    require(len(fresh_roots) == 1, "Fresh roots used different namespaces")
    fresh = fresh_roots.pop()
    for path, row in inherited["borrowed"].items():
        relative = PurePosixPath(path).relative_to(fresh)
        require(not any(relative.parent == stem.parent and relative.name.startswith(stem.name + ".") for stem in stems.values()),
                "Owned output was inherited")
        require(valid_sha(row["sha256"]), "Invalid inherited digest")
    seen_imports, owned_imports, borrowed_imports = {}, 0, 0
    owned_suffixes = {str(stem) + s: "run/strict/" + str(stem) + s for stem in stems.values() for s in FACETS}
    for record in records.values():
        for path, digest in record["imports_sha256"].items():
            require(valid_sha(digest), "Invalid import digest")
            if path in seen_imports:
                require(seen_imports[path] == digest, "Inconsistent import digest")
                continue
            seen_imports[path] = digest
            matches = [suffix for suffix in owned_suffixes if path.endswith("/" + suffix)]
            if matches:
                require(len(matches) == 1 and path == str(fresh / matches[0]), "Owned import outside fresh namespace")
                require(payload[owned_suffixes[matches[0]]]["sha256"] == digest, "Fresh owned imported bytes differ")
                owned_imports += 1
            elif path in inherited["borrowed"]:
                require(inherited["borrowed"][path]["sha256"] == digest, "Inherited import identity mismatch")
                borrowed_imports += 1
    audit = check_audit(groups, dag)
    require(payload[audit_log_name]["bytes"] > 0, "Empty actual audit log")
    report = {
        "status": "accepted-compiler-and-actual-audit-evidence",
        "scope": "Independent native hosted artifact/source/fresh-output/actual-audit verification; original-contract review separate",
        "provider": {"repository": REPO, "run_id": args.expected_run_id, "run_attempt": args.expected_attempt,
                     "artifact_id": args.expected_artifact_id, "branch_head": args.expected_head,
                     "integration_source_commit": source, "integration_base": base, "workflow_source_commit": workflow_sha},
        "archive": {"zip_sha256": zip_sha, "zip_bytes": args.artifact_zip.stat().st_size,
                    "inner_sha256": checksum[0], "payload_files": len(payload), "payload_bytes": manifest["uncompressed_bytes"]},
        "provider_record_sha256": {"run": sha_file(args.provider_run_json), "artifact": sha_file(args.provider_artifact_json)},
        "reviewed_source_control_sha256": PINNED, "compiler_identity": identity, "roots": root_report,
        "fresh_output_facets_rehashed": 30, "complete_audit_log": payload[audit_log_name], "audit": audit,
        "independent_dag_decoder_sha256": DAG_DECODER_SHA256,
        "dependency_evidence": {"recorded_unique_import_facets": len(seen_imports),
            "fresh_owned_import_facets_rehashed": owned_imports, "borrowed_project_import_facets_matched_to_inventory": borrowed_imports,
            "unavailable_nonowned_import_facets": len(seen_imports) - owned_imports,
            "physical_hosted_compiler_locally_rehashed": False, "borrowed_dependency_bytes_locally_rehashed": False,
            "basis": "Recorded hashes and positive source/import/inherited postchecks from the exact pinned unchanged common controller; physical hosted dependencies were not included in this bounded artifact."},
        "raw_output_retention": "Complete provider-authenticated ZIP retained; no audit payload truncated or substituted.",
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": report["status"], "source_commit": source, "fresh_output_facets": 30,
                      "audit_total": audit["total"], "report": str(args.output)}, indent=2))

if __name__ == "__main__":
    main()
