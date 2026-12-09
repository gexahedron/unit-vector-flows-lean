#!/usr/bin/env python3
"""Independent byte/receipt/audit receiver. Never executes supplied proof code.

The bounded producer packet is authenticated before diagnostics are interpreted.
A failed producer build yields diagnostic-only evidence, never acceptance.
No Lean installation, dependency-cache restore, or common-checker import occurs.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tarfile
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
SOURCE = "57df6d3ead188442dbffab30cd1df1678b668eab"
RUN = 48220111669
ATTEMPT = 1
PRODUCER_BRANCH = "codex/disc-smooth-recovery-20261209-cae9"
PRODUCER_WORKFLOW = ".github/workflows/disc-smooth-recovery-cae9.yml"
ACTION = "face-pregluing--disc-coherent-smooth-recovery"
PREFIX = "JainFirst.Unconditional.DiscSmoothRecovery."
TRINE = "JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroRegularity"
OWNERS = [PREFIX + x for x in ("OrdinaryGeometry", "OrdinaryCore", "Ordinary", "Main", "Consumer")] + [TRINE]
AUDIT = PREFIX + "Audit"
ROOTS = sorted(OWNERS + [AUDIT])
PARTS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CONTRIBUTION = "ci/lean/contributions/disc-smooth-recovery-20261209-cae9.json"
REVIEW = "blueprint/evidence/disc-smooth-recovery-cae9/source-review.md"
ORIGINAL = "blueprint/evidence/disc-smooth-recovery-cae9/original-action.json"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
ABI = "46bc52e7df9951794fac271d46a5013a"
CONFIG = {
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
}
COMMON = {
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
}
REVIEWED = {
    PREFIX + "OrdinaryGeometry": "ad391560d209142b66f4f61a074a14a8e6dbdef19a98a89cac0c0a683033d592",
    PREFIX + "OrdinaryCore": "df66f9246d6f330ce76db4d6440dd77ee3ec4967a4be24f6de23b7ca65d93fca",
    PREFIX + "Ordinary": "9bc92e96a254e4fdc5973aa27ed9dfc0a0a5911813b4bd083a662b6b4156b713",
    TRINE: "d10e52b075c55867dddc870ccc67db2579749e8337ebaf17624c6a1bd7991e77",
    PREFIX + "Main": "8832caafc53311064405c0c71e4f0fb94b25c5f6423ae382e3b0380633dd599a",
    PREFIX + "Consumer": "fe4a74a20782a2e494f8a012c4249eca255c4674cf276bc0385870d9127ff912",
    AUDIT: "62f1292f0d1a3bb97086e0294d892a5203544931d377e0ef7302987372c6f166",
}
HEADS = {}
for owner, heads in {
    PREFIX + "OrdinaryGeometry": [
        ("ordinary_full_coefficientDomain", "theorem"),
        ("ordinary_offShell_jet_smooth", "theorem"),
        ("ordinary_native_pair_geometry", "theorem"),
        ("ordinary_native_physicalReadout", "definition")],
    PREFIX + "OrdinaryCore": [
        ("NativeOrdinaryTubeZeroRegularity", "definition"),
        ("NativeOrdinaryTubeZeroRegularity.of_heq", "theorem"),
        ("ordinary_native_tube_zero_regular", "theorem")],
    PREFIX + "Ordinary": [("actual_ordinary_measured_zero_regular", "theorem")],
    PREFIX + "Main": [("ordinary_regional_zero_smooth", "theorem"), ("trine_regional_zero_smooth", "theorem")],
    PREFIX + "Consumer": [
        ("Consumer.original_ordinary_correction_maps_smooth", "theorem"),
        ("Consumer.original_trine_correction_maps_smooth", "theorem"),
        ("Consumer.original_empty_stage_zero_smooth", "theorem")],
}.items():
    HEADS.update({PREFIX + name: (owner, kind) for name, kind in heads})
HEADS["JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.actual_trine_measured_zero_regular"] = (TRINE, "theorem")


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pairs(items):
    result = {}
    for key, value in items:
        need(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def decode(data):
    return json.loads(data, object_pairs_hook=pairs)


def digest_string(value):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None


def api(endpoint):
    return decode(subprocess.check_output(["gh", "api", "--method", "GET", endpoint], timeout=120))


def git_bytes(repo, relative):
    return subprocess.check_output(["git", "show", SOURCE + ":" + relative], cwd=repo, timeout=60)


def safe_name(name):
    p = PurePosixPath(name)
    return isinstance(name, str) and bool(name) and not p.is_absolute() and ".." not in p.parts and "\\" not in name and p.as_posix() == name


def verify_provider(pins, report):
    need(pins["schema"] == "disc-smooth-recovery-artifact-pins-cae9/v1", "Pins schema differs")
    for key, value in {"repository": REPO, "run_id": RUN, "run_attempt": ATTEMPT,
                       "source_commit": SOURCE, "workflow_path": PRODUCER_WORKFLOW,
                       "head_branch": PRODUCER_BRANCH}.items():
        need(pins.get(key) == value, "Fixed producer pin differs: " + key)
    need(type(pins["artifact_id"]) is int and pins["artifact_id"] > 0, "Artifact ID is not fixed")
    need(type(pins["artifact_bytes"]) is int and 0 < pins["artifact_bytes"] < 160 * 1024**2, "Artifact size is not bounded")
    need(digest_string(pins["artifact_sha256"]), "Artifact digest is not fixed")
    endpoint = "repos/" + REPO + "/actions/runs/" + str(RUN)
    run = api(endpoint + "/attempts/" + str(ATTEMPT))
    expected = {"id": RUN, "run_attempt": ATTEMPT, "head_sha": SOURCE,
                "head_branch": PRODUCER_BRANCH, "event": "push", "path": PRODUCER_WORKFLOW}
    need(all(run.get(k) == v for k, v in expected.items()), "Run identity differs from scoped push")
    need(all(run[k]["full_name"] == REPO for k in ("repository", "head_repository")), "Run repository differs")
    artifact = api("repos/" + REPO + "/actions/artifacts/" + str(pins["artifact_id"]))
    expected_artifact = {"id": pins["artifact_id"], "name": pins["artifact_name"],
                         "size_in_bytes": pins["artifact_bytes"], "expired": False,
                         "digest": "sha256:" + pins["artifact_sha256"]}
    need(all(artifact.get(k) == v for k, v in expected_artifact.items()), "Artifact provider metadata differs")
    need(pins["artifact_name"] == "disc-smooth-recovery-cae9-" + str(RUN) + "-" + str(ATTEMPT), "Artifact name differs")
    need(all(artifact["workflow_run"].get(k) == v for k, v in {
        "id": RUN, "head_sha": SOURCE, "head_branch": PRODUCER_BRANCH,
        "repository_id": 1477884363, "head_repository_id": 1477884363}.items()), "Artifact belongs to another producer")
    jobs = api(endpoint + "/attempts/" + str(ATTEMPT) + "/jobs?per_page=100")
    need(jobs["total_count"] == len(jobs["jobs"]) == 1, "Unexpected or incomplete producer job list")
    job = jobs["jobs"][0]
    need(job["name"] == "scoped-proof-check" and job["head_sha"] == SOURCE, "Producer job differs")
    steps = {}
    for name in ("Incremental dependencies and all seven fresh strict roots",
                 "Package complete bounded owned compiler evidence", "Upload complete bounded owned compiler evidence"):
        matches = [step for step in job["steps"] if step["name"] == name]
        need(len(matches) == 1 and matches[0]["status"] == "completed", "Required producer step incomplete: " + name)
        steps[name] = matches[0]["conclusion"]
    need(all(steps[name] == "success" for name in list(steps)[1:]), "Evidence packaging/upload did not succeed")
    report["producer"] = {**expected, "overall_status": run["status"], "overall_conclusion": run.get("conclusion"),
                          "job_id": job["id"], "steps": steps, "artifact": expected_artifact}
    return steps


def read_packet(pins, output, report):
    destination = output / "producer-artifact.zip"
    with destination.open("xb") as target:
        subprocess.run(["gh", "api", "--method", "GET",
                        "repos/" + REPO + "/actions/artifacts/" + str(pins["artifact_id"]) + "/zip"],
                       stdout=target, check=True, timeout=600)
    raw = destination.read_bytes()
    need(len(raw) == pins["artifact_bytes"] and sha(raw) == pins["artifact_sha256"], "Actual downloaded ZIP differs from provider pin")
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        members = z.infolist()
        need(len(members) == 3 and {m.filename for m in members} == {"evidence.tar.gz", "evidence.sha256", "manifest.json"}, "ZIP inventory differs")
        for m in members:
            need(not m.is_dir() and not stat.S_ISLNK(m.external_attr >> 16) and not (m.flag_bits & 1), "ZIP contains a link, directory or encrypted entry")
        limits = {"evidence.tar.gz": 128 * 1024**2, "manifest.json": 16 * 1024**2, "evidence.sha256": 1024}
        need(all(0 <= m.file_size <= limits[m.filename] for m in members), "ZIP member exceeds bound")
        compressed, sidecar, outer = (z.read(name) for name in ("evidence.tar.gz", "evidence.sha256", "manifest.json"))
    checksum = re.fullmatch(rb"([0-9a-f]{64})[ \t]+evidence\.tar\.gz\s*", sidecar)
    need(checksum is not None and sha(compressed) == checksum.group(1).decode(), "Inner archive checksum differs")
    data = {}
    with tarfile.open(fileobj=io.BytesIO(compressed), mode="r:gz") as t:
        members = t.getmembers()
        need(len(members) <= 500 and len({m.name for m in members}) == len(members), "Tar inventory duplicated or too large")
        need(sum(m.size for m in members) <= 400 * 1024**2, "Tar payload exceeds bound")
        for m in members:
            need(m.isfile() and safe_name(m.name), "Unsafe tar member: " + m.name)
            data[m.name] = t.extractfile(m).read()
            need(len(data[m.name]) == m.size, "Truncated tar member")
    need(data.get("manifest.json") == outer, "Outer and inner manifests differ")
    manifest = decode(outer)
    inventory = manifest["files"]
    need(set(data) == set(inventory) | {"manifest.json"}, "Inner inventory incomplete or has extras")
    for name, row in inventory.items():
        need(digest_string(row["sha256"]) and type(row["bytes"]) is int, "Malformed inventory record")
        need(sha(data[name]) == row["sha256"] and len(data[name]) == row["bytes"], "Inventory byte/hash mismatch: " + name)
    need(sum(len(data[name]) for name in inventory) == manifest["uncompressed_bytes"] <= 384 * 1024**2, "Manifest byte count differs")
    report["transport"] = {"zip_sha256": sha(raw), "zip_bytes": len(raw), "inner_sha256": sha(compressed),
                           "inner_bytes": len(compressed), "manifest_sha256": sha(outer), "verified_members": len(inventory)}
    destination.unlink()  # Only this receiver's download; retain the bounded factual report/logs.
    return manifest, data


def verify_sources(repo, manifest, data, report):
    need(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip() == SOURCE, "Independent checkout is not the fixed source")
    need(manifest["schema"] == "disc-smooth-recovery-scoped-evidence-cae9/v1" and manifest["source_commit"] == SOURCE, "Evidence source/schema differs")
    producer = manifest["producer"]
    for key, value in {"GITHUB_REPOSITORY": REPO, "GITHUB_RUN_ID": str(RUN), "GITHUB_RUN_ATTEMPT": str(ATTEMPT),
                       "GITHUB_WORKFLOW_SHA": SOURCE, "GITHUB_SHA": SOURCE, "GITHUB_EVENT_NAME": "push",
                       "GITHUB_REF": "refs/heads/" + PRODUCER_BRANCH, "GITHUB_WORKFLOW": "Disc smooth recovery cae9"}.items():
        need(producer.get(key) == value, "Evidence producer differs: " + key)
    need(manifest["action"] == ACTION and manifest["owned_roots"] == ROOTS and manifest["audit_roots"] == [AUDIT], "Evidence scope differs")
    sources = {m.replace(".", "/") + ".lean" for m in ROOTS} | set(CONFIG) | set(COMMON) | {
        CONTRIBUTION, PRODUCER_WORKFLOW, "tools/lean/disc_smooth_recovery_cae9_evidence.py",
        "tools/lean/disc_smooth_recovery_cae9_bootstrap.py"}
    need({name[7:] for name in data if name.startswith("source/")} == sources, "Packaged source set differs")
    source_hashes = {}
    for relative in sorted(sources):
        frozen = git_bytes(repo, relative)
        need(data["source/" + relative] == frozen, "Packaged source differs from independent frozen Git checkout: " + relative)
        source_hashes[relative] = sha(frozen)
    for path, digest in {**CONFIG, **COMMON}.items():
        need(source_hashes[path] == digest, "Reviewed configuration/common checker changed: " + path)
    for module, digest in REVIEWED.items():
        need(source_hashes[module.replace(".", "/") + ".lean"] == digest, "Reviewed proof source changed: " + module)
    review = git_bytes(repo, REVIEW)
    entries = re.findall(r"\| " + chr(96) + r"([^" + chr(96) + r"]+)" + chr(96) + r" \| " + chr(96) + r"([0-9a-f]{64})" + chr(96) + r" \|", review.decode())
    fingerprints = {m.replace(".", "/") + ".lean": d for m, d in REVIEWED.items()}
    fingerprints[CONTRIBUTION] = "b4345af163dd71ab5b4813b42dc30592f91d212f1d58a51ae1c6ec257126c1fb"
    fingerprints[ORIGINAL] = "54ac92d1b7a86148900c5bc6cf0e414993574888fd10f82d46fc774db84ae5d6"
    need(len(entries) == len(fingerprints) and dict(entries) == fingerprints, "Independent source-review fingerprints differ")
    need(all(sha(git_bytes(repo, path)) == digest for path, digest in fingerprints.items()), "Frozen original contract/source fingerprint differs")
    spec = decode(data["source/" + CONTRIBUTION])
    need(spec["action"] == ACTION and sorted(spec["roots"]) == sorted(OWNERS) and spec["audits"] == [AUDIT], "Frozen manifest scope differs")
    identity = manifest["identity"]
    need(identity.get("schema") == "jain-lean-checkpoint-v1" and identity.get("platform") == "Linux"
         and identity.get("architecture") == "x86_64" and identity.get("compiler_sha256") == COMPILER
         and identity.get("configuration") == CONFIG, "Compiler/configuration identity differs")
    need(sha(json.dumps(identity, sort_keys=True).encode())[:32] == ABI, "Complete recorded ABI differs")
    report["source"] = {"commit": SOURCE, "verified_source_sha256": source_hashes,
                        "source_review_sha256": sha(review), "original_contract_sha256": fingerprints[ORIGINAL],
                        "reviewed_fingerprints_match": True}
    report["compiler_identity"] = identity
    return identity


def diagnostics(data, output, report):
    logs = {}
    directory = output / "producer-logs"
    directory.mkdir()
    for name in sorted(data):
        if not name.startswith("run/logs/"):
            continue
        relative = name.removeprefix("run/logs/")
        need("/" not in relative and relative.endswith(".log"), "Unexpected log path")
        raw = data[name]
        (directory / relative).write_bytes(raw)
        text = raw.decode("utf-8", errors="replace")
        lines = text.splitlines()
        hits = [i for i, line in enumerate(lines) if re.search(r"\berror:|\bwarning:|✖|failed|out of memory", line, re.I)]
        selected = set()
        for i in hits:
            selected.update(range(max(0, i - 4), min(len(lines), i + 21)))
        if not selected:
            selected.update(range(max(0, len(lines) - 25), len(lines)))
        excerpt = "\n".join(str(i + 1) + ": " + lines[i] for i in sorted(selected))
        encoded = excerpt.encode()
        clipped = len(encoded) > 65536
        if clipped:
            excerpt = encoded[:49152].decode(errors="replace") + "\n[... bounded excerpt ...]\n" + encoded[-16384:].decode(errors="replace")
        logs[name] = {"sha256": sha(raw), "bytes": len(raw), "matching_lines": len(hits),
                      "excerpt_truncated": clipped, "diagnostic_excerpt": excerpt}
    report["compiler_logs"] = logs


def audit_rows(text):
    rows, origins, summaries = [], [], []
    kinds = {"axiom", "definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}
    for line in text.splitlines():
        matched = False
        for tag, target in (("AXIOMS", rows), ("ORIGIN", origins), ("SUMMARY", summaries)):
            marker = "DISC_SMOOTH_RECOVERY_" + tag + " "
            if marker in line:
                need(not matched and line.count(marker) == 1, "Ambiguous audit record")
                matched = True
                target.append(decode(line.split(marker, 1)[1]))
        need("DISC_SMOOTH_RECOVERY_" not in line or matched, "Unknown audit marker")
    need(rows and len(origins) == 6 and len(summaries) == 1, "Audit transcript is incomplete")
    need(len({r["name"] for r in rows}) == len(rows), "Duplicate originating declaration")
    need(len({r["module"] for r in origins}) == 6 and {r["module"] for r in origins} == set(OWNERS), "Audit origin inventory differs")
    observed, heads = set(), {}
    for row in rows:
        need(set(row) == {"name", "module", "private", "required_public", "kind", "axioms"}, "Malformed declaration row")
        need(row["module"] in OWNERS and row["kind"] in kinds, "Unexpected declaration origin/kind")
        need(type(row["private"]) is bool and type(row["required_public"]) is bool, "Invalid declaration flags")
        need(row["private"] == row["name"].startswith("_private."), "Private-name classification differs")
        need(isinstance(row["axioms"], list) and len(set(row["axioms"])) == len(row["axioms"]) and set(row["axioms"]) <= ALLOWED, "Unexpected or repeated recursive axiom")
        observed.update(row["axioms"])
        need(row["required_public"] == (row["name"] in HEADS), "Required-public flag differs")
        if row["required_public"]:
            need(not row["private"] and (row["module"], row["kind"]) == HEADS[row["name"]], "Required head origin/kind differs")
            heads[row["name"]] = {"module": row["module"], "kind": row["kind"]}
    need(set(heads) == set(HEADS) and len(heads) == 14, "Required public inventory differs")
    for origin in origins:
        group = [r for r in rows if r["module"] == origin["module"]]
        expected = {"module": origin["module"], "declarations": len(group),
                    "private": sum(r["private"] for r in group),
                    "required_public": sum(r["required_public"] for r in group)}
        need(group and origin == expected, "Origin counts differ from actual rows")
    summary = summaries[0]
    need(summary.get("origins") == 6 and summary.get("declarations") == len(rows)
         and summary.get("private") == sum(r["private"] for r in rows) and summary.get("required_public") == 14,
         "Audit total counts differ")
    need(len(summary["distinct_axioms"]) == len(observed) and set(summary["distinct_axioms"]) == observed, "Audit axiom union differs")
    return {"summary": summary, "origins": origins, "required_public_heads": heads, "allowed_axioms": sorted(ALLOWED)}


def verify_build(repo, manifest, data, identity, steps, report):
    plan = decode(data["run/plan.json"])
    summary = decode(data["run/summary.json"])
    need(plan["schema"] == "jain-lean-checkpoint-v1" and plan["action"] == ACTION
         and plan["roots"] == ROOTS and plan["audits"] == [AUDIT] and plan["source_commit"] == SOURCE, "Run plan differs")
    need(plan["source_sha256"] == REVIEWED, "Plan source hashes differ")
    base = manifest["producer"]["CHECKED_BASE_SHA"]
    need(isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base) and plan["base"] == base and plan["comparison_base"] == base, "Integration base differs")
    subprocess.run(["git", "merge-base", "--is-ancestor", base, SOURCE], cwd=repo, check=True, timeout=60)
    need(summary["plan"] == plan and summary["identity"] == identity and summary["status"] == manifest["build_status"], "Run summary differs")
    report["build"] = {"status": summary["status"], "exit_code": summary["exit_code"], "checked_base": base}
    receipts = decode(data["run/strict-results.json"]) if "run/strict-results.json" in data else None
    inherited = decode(data["run/strict-inherited.json"]) if "run/strict-inherited.json" in data else None
    records = receipts["records"] if receipts else []
    need(len({r["module"] for r in records}) == len(records) and all(r["module"] in ROOTS for r in records), "Unexpected or repeated strict root")
    if receipts:
        need(receipts["audits"] == [AUDIT], "Receipt audit scope differs")
    borrowed = inherited["borrowed"] if inherited else {}
    if inherited:
        need(inherited["owned_roots"] == ROOTS, "Inherited namespace owned scope differs")
        for path, row in borrowed.items():
            need(digest_string(row["sha256"]), "Malformed inherited digest")
            for root in ROOTS:
                need("/" + root.replace(".", "/") + "." not in path, "Owned artifact leaked into borrowed namespace")
    output_map, all_inputs, passed, strict_report = {}, {}, set(), []
    for row in records:
        module = row["module"]
        status = row["status"]
        if status == "blocked-by-failed-owned-import":
            strict_report.append({"module": module, "status": status})
            continue
        need(status in ("passed", "failed"), "Unknown strict status")
        need(row["source_sha256"] == REVIEWED[module] and row["compiler_sha256"] == COMPILER, "Strict source/compiler differs")
        log_name = "run/logs/" + module + ".log"
        need(log_name in data and sha(data[log_name]) == row["log_sha256"], "Strict log hash differs")
        command, invocation = row["compiler_command"], row["command"]
        need(isinstance(command, list) and len(command) == 9 and command[1:4] == ["-DwarningAsError=true", "-j1", "-M10000"]
             and command[4] == "-o" and command[6] == "-i" and invocation[1:] == command[1:],
             "Strict command changes proof options or output layout")
        source_suffix = "/" + module.replace(".", "/") + ".lean"
        output_suffix = "/strict/" + module.replace(".", "/") + ".olean"
        need(command[-1].endswith(source_suffix) and command[5].endswith(output_suffix)
             and command[7] == command[5][:-6] + ".ilean", "Strict command paths differ")
        need(command[0].endswith("/bin/lean") and "/toolchains/" in invocation[0] and invocation[0].endswith("/bin/lean"), "Strict compiler/gate path differs")
        stem = "strict/" + module.replace(".", "/")
        expected_outputs = {stem + suffix for suffix in PARTS}
        need(set(row["outputs_sha256"]) <= expected_outputs, "Unexpected owned output companion")
        for name, digest in row["outputs_sha256"].items():
            need("run/" + name in data and sha(data["run/" + name]) == digest, "Strict output byte/hash differs")
        inputs = row["imports_sha256"]
        need(isinstance(inputs, dict) and inputs, "Strict imported-artifact inventory absent")
        for path, digest in inputs.items():
            need(digest_string(digest) and (path not in all_inputs or all_inputs[path] == digest), "Imported hash malformed or inconsistent")
            all_inputs[path] = digest
            matched_owner = next((root for root in ROOTS if "/" + root.replace(".", "/") + "." in path), None)
            if matched_owner:
                need(matched_owner in passed and output_map.get(path) == digest, "Strict root used an inherited or unverified owned import")
            elif "/JainFirst/" in path:
                need(path in borrowed and borrowed[path]["sha256"] == digest, "Project input missing from inherited inventory")
        text = data[log_name].decode(errors="replace")
        warning_or_error = re.search(r"(?:^|:\s)(?:warning|error):\s", text, re.M | re.I) is not None
        if status == "passed":
            need(row["exit_code"] == 0 and row["inputs_stable"] is True and not warning_or_error
                 and set(row["outputs_sha256"]) == expected_outputs, "Passing strict root has incomplete/unstable/warning-bearing evidence")
            passed.add(module)
            absolute_stem = command[5][:-6]
            for suffix in PARTS:
                output_map[absolute_stem + suffix] = row["outputs_sha256"][stem + suffix]
        strict_report.append({"module": module, "status": status, "exit_code": row["exit_code"],
                              "inputs_stable": row["inputs_stable"], "outputs": len(row["outputs_sha256"]),
                              "source_sha256": row["source_sha256"], "log_sha256": row["log_sha256"]})
    strict_report.extend({"module": m, "status": "no-strict-record-in-artifact"} for m in ROOTS if m not in {r["module"] for r in records})
    report["strict_roots"] = strict_report
    report["dependency_evidence"] = {
        "borrowed_inventory_present": inherited is not None, "borrowed_inventory_stable": inherited.get("inputs_stable") if inherited else None,
        "borrowed_files": len(borrowed), "recorded_direct_input_paths": len(all_inputs),
        "raw_borrowed_bytes_rechecked_by_receiver": False,
        "basis": "Pinned source's unchanged Lake transitive build and strict inherited/input stability records; packet contains only owned output bytes."}
    success = summary["status"] == "strict-roots-passed-review-required"
    if not success:
        report["classification"] = "diagnostic-only-producer-build-failed"
        report["artifact_acceptance"] = False
        return False
    need(summary["exit_code"] == 0 and passed == set(ROOTS) and inherited and inherited["inputs_stable"] is True, "Passing build lacks complete fresh success")
    need(steps["Incremental dependencies and all seven fresh strict roots"] == "success", "Provider build step did not succeed")
    need(manifest["strict_results_present"] is True and manifest["borrowed_inventory_present"] is True, "Passing manifest omits evidence")
    expected_output_files = {"run/strict/" + m.replace(".", "/") + suffix for m in ROOTS for suffix in PARTS}
    need({n for n in data if n.startswith("run/strict/")} == expected_output_files, "Fresh owned output inventory differs")
    need("run/logs/incremental.log" in data and "run/logs/fresh-driver.log" in data, "Full build logs missing")
    report["audit"] = audit_rows(data["run/logs/" + AUDIT + ".log"].decode())
    report["classification"] = "owned-artifact-and-executed-audit-verified"
    report["artifact_acceptance"] = True
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-repo", type=Path, required=True)
    parser.add_argument("--pins", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    report = {"schema": "disc-smooth-recovery-independent-artifact-review-cae9/v1",
              "source_commit": SOURCE, "producer_run": RUN, "producer_attempt": ATTEMPT,
              "artifact_acceptance": False, "classification": "verification-incomplete",
              "mathematical_acceptance": "Separate source review and unchanged correction-family prerequisite; receiver changes no blueprint status.",
              "receiver": {key: os.environ.get(key) for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA")}}
    ok = False
    try:
        pins = decode(args.pins.read_bytes())
        report["pins_sha256"] = sha(args.pins.read_bytes())
        steps = verify_provider(pins, report)
        manifest, data = read_packet(pins, args.output, report)
        identity = verify_sources(args.source_repo, manifest, data, report)
        # Preserve and print authenticated real diagnostics even when no strict pass was reached.
        diagnostics(data, args.output, report)
        ok = verify_build(args.source_repo, manifest, data, identity, steps, report)
    except Exception as error:
        report["classification"] = "verification-rejected"
        report["artifact_acceptance"] = False
        report["verification_error"] = type(error).__name__ + ": " + str(error)
    encoded = json.dumps(report, indent=2, sort_keys=True) + "\n"
    (args.output / "report.json").write_text(encoded)
    print("DISC_SMOOTH_RECOVERY_INDEPENDENT_ARTIFACT_REPORT")
    print(encoded, flush=True)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
