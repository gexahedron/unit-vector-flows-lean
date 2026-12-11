#!/usr/bin/env python3
"""Verify the archived exact-source proper-ray build; no Lean acceptance by itself.

Run from any directory. The adjacent acceptance report supplies the independent
mathematical and original-contract review, which this receipt checker cannot do.
"""
import collections
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
SOURCE = "87902d293203e075fdf8d377aa7db3c0acc51da7"
CONTROLLER = "39d76f100ec036eaaa8bb1d3b7d9e0766e6cdb07"
RUN = 48751392686
JOB = 149867760961
ARTIFACT = 16504570173
EXPECTED_ZIP = "5869e6cf1c1f69c70c628ff1ae655195eeba92183008c6233b80ed369c039dca"
ACTION = "generic-topology--proper-ray"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
REMOTE = "/home/runner/work/unit-vector-flows-lean/unit-vector-flows-lean/"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = "JainFirst.Topology.ProperRayAudit"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_file(path):
    return subprocess.check_output(["git", "show", f"{SOURCE}:{path}"], cwd=REPO)


def read_json(path):
    return json.loads(path.read_text())


def verify(root):
    prov = read_json(root / ".lean-ci/source-provenance.json")
    assert prov["source_commit"] == SOURCE
    assert prov["controller_commit"] == CONTROLLER
    assert int(prov["run_id"]) == RUN and int(prov["run_attempt"]) == 1
    assert len(prov["sha256"]) == 20
    sources = {}
    for path, digest in prov["sha256"].items():
        archived = root / ".lean-ci/source-copy" / path
        assert sha(archived.read_bytes()) == digest == sha(git_file(path))
        assert sha((REPO / path).read_bytes()) == digest
        sources[path] = digest

    run_dirs = list((root / ".lean-ci/runs").iterdir())
    assert len(run_dirs) == 1
    run = run_dirs[0]
    plan = read_json(run / "plan.json")
    summary = read_json(run / "summary.json")
    strict = read_json(run / "strict-results.json")
    inherited = read_json(run / "strict-inherited.json")
    manifest = json.loads(git_file("ci/lean/contributions/proper-ray-270.json"))
    roots = set(manifest["roots"] + manifest["audits"])
    assert len(roots) == 7 and manifest["audits"] == [AUDIT]
    assert plan == read_json(root / ".lean-ci/plan.json") == summary["plan"]
    assert plan["action"] == ACTION == manifest["action"]
    assert plan["source_commit"] == SOURCE and not plan["whole_project"]
    assert set(plan["roots"]) == roots and plan["audits"] == [AUDIT]
    assert summary["exit_code"] == 0
    assert summary["status"] == "strict-roots-passed-review-required"
    assert summary["acceptance"] == "none"
    assert summary["identity"]["compiler_sha256"] == COMPILER
    assert "version 4.36.0" in summary["identity"]["compiler_version"]
    for path, digest in summary["identity"]["configuration"].items():
        assert sources[path] == digest

    closure = set()

    def visit(module):
        if module in closure:
            return
        closure.add(module)
        path = module.replace(".", "/") + ".lean"
        for imported in re.findall(r"^(?:public )?import (?:all )?(JainFirst\.[\w.]+)$",
                                   git_file(path).decode(), flags=re.M):
            visit(imported)

    for module in roots:
        visit(module)
    helpers = closure - roots
    assert helpers == {"JainFirst.Analysis.NativeCurveLocalFullness",
                       "JainFirst.Topology.CompactPathArcsBasic",
                       "JainFirst.Topology.CompactPathArcsLocal",
                       "JainFirst.Topology.CompactPathArcs"}
    assert len(closure) == 11
    assert inherited["inputs_stable"] and set(inherited["owned_roots"]) == roots
    assert inherited["acceptance"] == "dependency-progress-only"
    borrowed_modules = set()
    for target, info in inherited["borrowed"].items():
        assert target.startswith(REMOTE) and info["source"].startswith(REMOTE)
        local = root / info["source"].removeprefix(REMOTE)
        assert sha(local.read_bytes()) == info["sha256"]
        stem = target.split("/strict/", 1)[1].split(".", 1)[0].replace("/", ".")
        assert stem not in roots
        borrowed_modules.add(stem)
    assert borrowed_modules == helpers
    assert len(inherited["borrowed"]) == 52

    records = strict["records"]
    assert strict["audits"] == [AUDIT]
    assert len(records) == 7 and {r["module"] for r in records} == roots
    assert strict["acceptance"] == "compiler-results-only-independent-audit-review-required"
    outputs = {}
    project_imports = 0
    external_import_hashes = 0
    fresh_links = []
    for rec in records:
        module = rec["module"]
        assert rec["status"] == "passed" and rec["exit_code"] == 0 and rec["inputs_stable"]
        assert rec["compiler_sha256"] == COMPILER
        assert rec["source_sha256"] == sources[module.replace(".", "/") + ".lean"]
        assert plan["source_sha256"][module] == rec["source_sha256"]
        for command in [rec["command"], rec["compiler_command"]]:
            assert "-DwarningAsError=true" in command and "-j1" in command and "-M10000" in command
            assert command[-1] == REMOTE + module.replace(".", "/") + ".lean"
        assert "/leanprover--lean4---v4.36.0/bin/lean" in rec["compiler_command"][0]
        assert sha((run / "logs" / (module + ".log")).read_bytes()) == rec["log_sha256"]
        assert len(rec["outputs_sha256"]) == 6
        for path, digest in rec["imports_sha256"].items():
            if "/strict/JainFirst/" in path:
                project_imports += 1
                if path in inherited["borrowed"]:
                    assert inherited["borrowed"][path]["sha256"] == digest
                else:
                    relative = "strict/" + path.split("/strict/", 1)[1]
                    assert outputs[relative] == digest, (module, relative)
                    fresh_links.append({"consumer": module, "artifact": relative, "sha256": digest})
            else:
                assert "/.lake/packages/" in path or "/.elan/toolchains/" in path
                external_import_hashes += 1
        for path, digest in rec["outputs_sha256"].items():
            assert sha((run / path).read_bytes()) == digest
            assert path not in outputs
            outputs[path] = digest
    assert len(outputs) == 42

    receipts = collections.defaultdict(list)
    audit_log = run / "logs" / (AUDIT + ".log")
    for line in audit_log.read_text().splitlines():
        if not line.strip():
            continue
        prefix, content = line.split(" ", 1)
        assert prefix in {"PROPER_RAY_PUBLIC", "PROPER_RAY_CONTRACT", "PROPER_RAY_AXIOMS",
                          "PROPER_RAY_ORIGIN", "PROPER_RAY_TOTAL"}
        receipts[prefix].append(json.loads(content))
    assert {k: len(v) for k, v in receipts.items()} == {
        "PROPER_RAY_PUBLIC": 67, "PROPER_RAY_CONTRACT": 18,
        "PROPER_RAY_AXIOMS": 117, "PROPER_RAY_ORIGIN": 6, "PROPER_RAY_TOTAL": 1}
    audit_source = git_file(AUDIT.replace(".", "/") + ".lean").decode()
    required = re.findall(r'\(`([\w.]+), `([\w.]+), "(theorem|definition|inductive|constructor)"\)', audit_source)
    assert len(required) == 67
    public = {x["name"]: x for x in receipts["PROPER_RAY_PUBLIC"]}
    axioms = {x["name"]: x for x in receipts["PROPER_RAY_AXIOMS"]}
    contracts = {x["name"]: x for x in receipts["PROPER_RAY_CONTRACT"]}
    assert len(public) == 67 and len(axioms) == 117 and len(contracts) == 18
    assert set(public) == {x[0] for x in required}
    for name, owner, kind in required:
        entry = public[name]
        assert entry["module"] == owner and entry["kind"] == kind
        ax = axioms[name]
        assert ax["required_public"] and ax["exported"] and not ax["private"]
        assert ax["module"] == owner and ax["kind"] == kind
        assert ax["type_fingerprint"] == entry["type_fingerprint"]
        assert "..." not in entry["type"] and "⋯" not in entry["type"]
        if kind == "definition":
            assert contracts[name]["body_kind"] == "definition"
            assert "..." not in contracts[name]["body"] and "⋯" not in contracts[name]["body"]
    for entry in axioms.values():
        assert set(entry["axioms"]) <= ALLOWED
        assert entry["module"] in roots - {AUDIT}
    total = receipts["PROPER_RAY_TOTAL"][0]
    assert total == {"allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
                     "declarations": 117, "distinct_axioms": ["Quot.sound", "Classical.choice", "propext"],
                     "expanded_contract_bodies": 18, "expanded_definition_bodies": 18,
                     "expanded_instance_proof_bodies": 0, "exported": 84, "literal_guard_heads": 14,
                     "modules": 6, "private": 33, "required_constructors": 1,
                     "required_definitions": 18, "required_inductives": 1,
                     "required_public": 67, "required_theorems": 47}
    for origin in receipts["PROPER_RAY_ORIGIN"]:
        entries = [x for x in axioms.values() if x["module"] == origin["module"]]
        assert origin["declarations"] == len(entries)
        for key in ["exported", "private", "required_public"]:
            assert origin[key] == sum(x[key] for x in entries)
    for key in ["declarations", "exported", "private", "required_public",
                "required_theorems", "required_definitions", "required_inductives", "required_constructors"]:
        assert total[key] == sum(x[key] for x in receipts["PROPER_RAY_ORIGIN"])
    assert public["JainFirst.Topology.ProperRay.exists_exactProperRay"]["type_fingerprint"] == 1783774367
    assert public["JainFirst.Topology.ProperRay.ExactProperRay.mk"]["type_fingerprint"] == 1904890528
    baseline = json.loads(git_file("blueprint/milestones.json"))
    prereq = next(n for n in baseline["nodes"] if n["id"] == "generic-topology--compact-path-arcs")
    original = next(n for n in baseline["nodes"] if n["id"] == ACTION)
    assert prereq["status"] == "proved" and original["needs"] == [prereq["id"]]
    current = read_json(REPO / "blueprint/milestones.json")
    current_node = next(n for n in current["nodes"] if n["id"] == ACTION)
    for key in ["statement", "needs", "assumptions"]:
        assert original[key] == current_node[key]
    return {"source_sha256": sources, "closure": sorted(closure), "strict_roots": sorted(roots),
            "strict_output_hashes_verified": len(outputs), "borrowed_helper_hashes_verified": 52,
            "project_import_hash_references_verified": project_imports,
            "fresh_owned_import_links": fresh_links,
            "external_import_hash_references_recorded": external_import_hashes,
            "external_import_verification": "Stable runtime hashes in unchanged gate receipts; official pinned package cache, not rehashed locally because package/toolchain binaries are not in the artifact.",
            "audit_total": total, "audit_origins": receipts["PROPER_RAY_ORIGIN"],
            "audit_log_sha256": sha(audit_log.read_bytes()), "run_directory": run.name,
            "exact_public_theorem": public["JainFirst.Topology.ProperRay.exists_exactProperRay"],
            "exact_constructor": public["JainFirst.Topology.ProperRay.ExactProperRay.mk"],
            "original_node": original, "prerequisite_status": "proved"}


def main():
    archive = HERE / "proper-ray-evidence.zip"
    metadata = read_json(HERE / "proper-ray-artifact.json")["artifacts"]
    assert len(metadata) == 1
    artifact = metadata[0]
    assert artifact["id"] == ARTIFACT and artifact["workflow_run"]["id"] == RUN
    assert artifact["workflow_run"]["head_sha"] == CONTROLLER
    assert archive.stat().st_size == artifact["size_in_bytes"] == 1552617
    assert sha(archive.read_bytes()) == EXPECTED_ZIP == artifact["digest"].removeprefix("sha256:")
    remote_details = read_json(HERE / "proper-ray-remote-verification.json")
    assert remote_details["jobs"]["total_count"] == 1
    job = remote_details["jobs"]["jobs"][0]
    assert job["id"] == JOB and job["run_id"] == RUN and job["head_sha"] == CONTROLLER
    assert job["status"] == "completed" and job["conclusion"] == "success"
    assert all(s["status"] == "completed" and s["conclusion"] == "success" for s in job["steps"])
    assert remote_details["artifacts"]["total_count"] == 1
    independent_artifact = remote_details["artifacts"]["artifacts"][0]
    for key in ["id", "name", "size_in_bytes", "digest", "workflow_run"]:
        assert independent_artifact[key] == artifact[key]
    remote = read_json(HERE / "proper-ray-run-and-controller.json")
    assert remote["id"] == RUN and remote["head_sha"] == CONTROLLER
    assert remote["status"] == "completed" and remote["conclusion"] == "success"
    assert remote["run_attempt"] == 1
    controller = remote["controller_content"].encode()
    assert hashlib.sha1(f"blob {len(controller)}\0".encode() + controller).hexdigest() == remote["controller_git_blob"]
    assert remote["controller_git_blob"] == "0919eebc6aa25ab21afb1d934c26639e6ab32da5"
    assert f"ref: {SOURCE}" in remote["controller_content"]
    assert "local_ci.py build --plan .lean-ci/plan.json --fresh --jobs 1 --memory-mib 10000" in remote["controller_content"]
    with zipfile.ZipFile(archive) as zipped, tempfile.TemporaryDirectory(prefix="proper-ray-review-") as temporary:
        names = zipped.namelist()
        assert len(names) == len(set(names))
        assert all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts for n in names)
        zipped.extractall(temporary)
        result = verify(Path(temporary))
    result.update({"decision": "PASS", "action": ACTION,
                   "decision_scope": "Receipt verification plus the separate independent original-contract and mathematical acceptance in proper-ray-acceptance.md; full action eligible for proved.",
                   "source_commit": SOURCE, "controller_commit": CONTROLLER,
                   "run_id": RUN, "job_id": JOB, "artifact_id": ARTIFACT,
                   "run_url": remote["html_url"], "archive_sha256": EXPECTED_ZIP,
                   "remote_job_and_artifact_independently_verified": True,
                   "compiler_sha256": COMPILER, "controller_git_blob": remote["controller_git_blob"],
                   "controller_sha256": sha(controller), "whole_project_replay": False,
                   "proof_author": "Existing issue #270 implementation; this review contributes validation and independent acceptance."})
    (HERE / "proper-ray-verification.json").write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({k: result[k] for k in ["decision", "action", "strict_output_hashes_verified",
          "borrowed_helper_hashes_verified", "project_import_hash_references_verified", "audit_total"]}, indent=2))


if __name__ == "__main__":
    main()
