#!/usr/bin/env python3
"""Independent actual fresh-provenance review; no receiver import, Lean, or network."""
import argparse
import collections
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import subprocess

ap = argparse.ArgumentParser()
ap.add_argument("--evidence", type=Path, required=True)
ap.add_argument("--git-repo", type=Path, required=True)
ap.add_argument("--output", type=Path, required=True)
args = ap.parse_args()
E = args.evidence.resolve()
PROOF = "5c2b6c836dd548fc1d7125d48ca10e27bcd769c8"
RECIPE = "a1d5d8eeb9c57cfc1bbf33697a0355c5d53b63e7"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
HEX = re.compile(r"[0-9a-f]{64}\Z")
read_files = {}
checks = collections.Counter()

def check(ok, label):
    if not ok:
        raise RuntimeError(label)
    checks[label.split(":")[0]] += 1

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def gitsha(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def unique_object(pairs):
    d = {}
    for k, v in pairs:
        check(k not in d, "unique_json_key")
        d[k] = v
    return d

def raw(name):
    p = E / name
    check(p.is_file() and not p.is_symlink(), "present_regular_input:" + name)
    b = p.read_bytes()
    read_files[name] = {"bytes": len(b), "sha256": sha(b)}
    return b

def data(name):
    return json.loads(raw(name), object_pairs_hook=unique_object)

def abs_path(s):
    check(isinstance(s, str) and s.startswith("/") and "\\" not in s
          and str(PurePosixPath(s)) == s
          and all(x not in ("", ".", "..") for x in s.split("/")[1:]),
          "canonical_absolute_path")
    return PurePosixPath(s)

def relative(s, parent):
    try:
        return abs_path(s).relative_to(abs_path(parent)).as_posix()
    except ValueError as ex:
        raise RuntimeError("outside_exact_namespace:" + s) from ex

def file_owned(path, stems):
    # Match every output family, not merely the six currently emitted suffixes.
    parts = PurePosixPath(path).parts
    for m, stem in stems.items():
        sp = PurePosixPath(stem).parts
        if len(parts) >= len(sp) and parts[-len(sp):-1] == sp[:-1] \
                and parts[-1].startswith(sp[-1] + "."):
            return m
    return None

inventory = data("evidence-files.json")
retained = inventory["complete_retained_files"]
request = data("verification-request.json")
verification = data("verification.json")
source_bindings = data("source-bindings.json")
plan = data("progress/plan.json")
summary = data("progress/summary.json")
strict = data("progress/strict-results.json")
inherited = data("progress/strict-inherited.json")
marker = data("metadata/checkpoint.json")
reported_fresh = data("fresh-provenance.json")
diagnostics = data("diagnostics.json")

provider = request["provider_to_bind"]
compiler = request["expected_compiler"]
scope = request["expected_scope"]
roots = scope["sorted_plan_roots"]
audits = scope["audits"]
stems = {m: m.replace(".", "/") for m in roots}
check(len(roots) == len(set(roots)) == 43 and roots == sorted(roots), "exact_43_roots")
check(len(audits) == len(set(audits)) == 6 and set(audits) <= set(roots), "exact_six_audits")
check(request["reviewed_proof_source"] == PROOF, "exact_proof_source")
check(provider["compiled_checkout"] == provider["actual_workflow_commit"] == RECIPE,
      "exact_compiled_recipe")
check((provider["run_id"], provider["run_attempt"], provider["job_id"])
      == (48696852128, 1, 149686138968), "exact_producer")
check(provider["artifact_id"] == 16482064346
      and provider["artifact_sha256"] == "70c7fa4de67fadd31ec61f37cfe8d3c95eaf4059bc792ae28d5e11cebd481bde"
      and provider["artifact_bytes"] == 4006743620, "exact_outer_provider")
check(provider["checkpoint_tar_sha256"] == "9e04ed5f6446faf8b6dd14c3a46073d7aad303509342c8864978dae30f284b53"
      and provider["checkpoint_tar_bytes"] == 4006743262
      and provider["checkpoint_file_count"] == 107963, "exact_streamed_checkpoint")
check(compiler["compiler_sha256"] == COMPILER and compiler["abi"] == "46bc52e7df9951794fac271d46a5013a"
      and compiler["warning_as_error"] is True and compiler["threads"] == 1
      and compiler["memory_mib"] == 10000, "exact_compiler_policy")
check(marker["schema"] == "jain-lean-checkpoint-v1"
      and marker["source_commit"] == RECIPE
      and marker["acceptance"] == "cache-and-progress-only", "checkpoint_boundary")
expected_producer = {
    "GITHUB_REPOSITORY": "gexahedron/unit-vector-flows-lean",
    "GITHUB_RUN_ID": str(provider["run_id"]),
    "GITHUB_RUN_ATTEMPT": str(provider["run_attempt"]),
    "GITHUB_EVENT_NAME": "push",
    "GITHUB_SHA": RECIPE, "GITHUB_WORKFLOW_SHA": RECIPE}
check(marker["producer"] == expected_producer, "checkpoint_exact_producer")
identity = marker["identity"]
check(identity["compiler_sha256"] == COMPILER
      and identity["platform"] == "Linux" and identity["architecture"] == "x86_64"
      and identity["configuration"] == compiler["configuration_sha256"], "checkpoint_identity")
check(sha(json.dumps(identity, sort_keys=True).encode())[:32] == compiler["abi"], "recomputed_abi")
members = marker["files_sha256"]
check(len(members) == provider["checkpoint_file_count"], "full_checkpoint_inventory_count")
check(all(isinstance(k, str) and isinstance(v, str) and HEX.fullmatch(v)
          for k, v in members.items()), "checkpoint_hash_shapes")

# Rehash all present source bodies against both evidence bindings and immutable Git,
# without filling the two hidden workflow paths missing from the first upload.
source_rows = {}
missing_bound_sources = []
for path, binding in source_bindings.items():
    source = E / "proof-source" / path
    if not source.is_file():
        missing_bound_sources.append(path)
        continue
    b = raw("proof-source/" + path)
    check({"bytes": len(b), "git_blob": gitsha(b), "sha256": sha(b)} == binding,
          "source_binding:" + path)
    g = subprocess.run(["git", "-C", str(args.git_repo), "show", PROOF + ":" + path],
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True).stdout
    check(g == b, "immutable_proof_bytes:" + path)
    source_rows[path] = binding

check(len(source_bindings) == 50 and len(source_rows) in (49, 50), "guarded_source_count")
check(set(missing_bound_sources) <= {".github/workflows/lean-ci.yml"}, "missing_guard_scope")
workflow_rel = "proof-source/.github/workflows/relative-parameter-fredholm-validation-23c584.yml"
if (E / workflow_rel).is_file():
    workflow_raw = raw(workflow_rel)
    check(len(workflow_raw) == 35469
          and gitsha(workflow_raw) == provider["actual_workflow_git_blob"]
          == "1352154baed7398e12b55faa535185ede0fa9d5d"
          and sha(workflow_raw) == "35483eb28714f5111478b0066a3c6cd7c9cf79615ec4791582e94390265244eb",
          "exact_preflight_reviewed_producer_workflow")
for m, stem in stems.items():
    check(stem + ".lean" in source_rows, "owned_source_present:" + m)
source_hashes = {m: source_rows[stems[m] + ".lean"]["sha256"] for m in roots}
for name, expected in compiler["configuration_sha256"].items():
    check(source_rows[name]["sha256"] == expected, "configuration_bytes:" + name)

expected_plan = {
    "schema": "jain-lean-checkpoint-v1",
    "action": "continuation-analysis--parameter-fredholm",
    "base": None, "comparison_base": None, "source_commit": RECIPE,
    "roots": roots, "audits": audits, "whole_project": False,
    "source_sha256": source_hashes, "changed_paths": []}
check(plan == expected_plan, "complete_explicit_plan")
check(summary["plan"] == plan and summary["identity"] == identity
      and summary["exit_code"] == 0 and summary["status"] == "strict-roots-passed-review-required"
      and summary["acceptance"] == "none", "summary_success_boundary")
check(strict["audits"] == audits
      and strict["acceptance"] == "compiler-results-only-independent-audit-review-required",
      "strict_receipt_boundary")
records = strict["records"]
check(len(records) == 43 and len({r["module"] for r in records}) == 43
      and {r["module"] for r in records} == set(roots), "every_root_once")
check(inherited["owned_roots"] == roots and inherited["inputs_stable"] is True
      and inherited["acceptance"] == "dependency-progress-only", "borrowed_boundary")
workspace = provider["producer_workspace_prefix"]
state = provider["producer_state_prefix"]
prefix = "runs/" + provider["run_tag"] + "/"
fresh = state + "/" + prefix + "strict"
borrowed = inherited["borrowed"]
borrowed_digest_count = collections.Counter()
for dest, item in borrowed.items():
    rel = relative(dest, fresh)
    check(relative(item["source"], workspace + "/.lake/build/lib/lean") == rel,
          "borrowed_exact_source_path")
    check(file_owned(rel, stems) is None, "owned_family_excluded_from_borrowed")
    check(isinstance(item["sha256"], str) and HEX.fullmatch(item["sha256"]), "borrowed_sha256")
    borrowed_digest_count[item["sha256"]] += 1

formats = {f["module"]: f for f in request["audit_inventory"]["formats"]}
check(set(formats) == set(audits), "exact_audit_formats")
all_outputs = {}
row_reviews = []
total_classes = collections.Counter()
owned_edges = {}
external_paths = {}
unique_owned_paths = set()
unique_borrowed_paths = set()
cache_hashes = set(v for k, v in members.items() if k.startswith("cache/"))
previous_start = None
for order, r in enumerate(records):
    module = r["module"]
    stem = stems[module]
    check(r["status"] == "passed" and r["exit_code"] == 0 and r["inputs_stable"] is True,
          "fresh_passed_stable:" + module)
    check(r["source_sha256"] == source_hashes[module]
          and r["compiler_sha256"] == COMPILER, "fresh_source_compiler:" + module)
    tail = ["-DwarningAsError=true", "-j1", "-M10000", "-o", fresh + "/" + stem + ".olean",
            "-i", fresh + "/" + stem + ".ilean", workspace + "/" + stem + ".lean"]
    check(r["command"] == [state + "/toolchains/" + compiler["abi"] + "/bin/lean", *tail],
          "exact_gated_command:" + module)
    check(r["compiler_command"] == [provider["native_compiler_path"], *tail],
          "exact_native_command:" + module)
    check(isinstance(r["started_unix"], (int, float)) and math.isfinite(r["started_unix"])
          and isinstance(r["elapsed_seconds"], (int, float))
          and math.isfinite(r["elapsed_seconds"]) and r["elapsed_seconds"] >= 0,
          "recorded_timings:" + module)
    check(previous_start is None or previous_start <= r["started_unix"], "record_order_timestamps")
    previous_start = r["started_unix"]
    classes = collections.Counter()
    prior_modules = set()
    matched_owned = {}
    imports = r["imports_sha256"]
    for path, digest in imports.items():
        abs_path(path)
        check(isinstance(digest, str) and HEX.fullmatch(digest), "import_hash_shape")
        owner = file_owned(path, stems)
        if owner is not None:
            rel = relative(path, fresh)
            check(all_outputs.get("strict/" + rel) == digest, "owned_import_exact_prior_output")
            classes["owned_prior_fresh"] += 1
            prior_modules.add(owner)
            matched_owned[path] = digest
            unique_owned_paths.add(path)
        elif path.startswith(fresh + "/"):
            check(path in borrowed and borrowed[path]["sha256"] == digest,
                  "borrowed_import_exact_path_and_hash")
            classes["borrowed_project"] += 1
            unique_borrowed_paths.add(path)
        else:
            compiler_prefix = str(PurePosixPath(provider["native_compiler_path"]).parent.parent) + "/lib/lean/"
            if path.startswith(compiler_prefix):
                classes["compiler_distribution"] += 1
            elif path.startswith(workspace + "/.lake/packages/"):
                classes["locked_package"] += 1
            else:
                raise RuntimeError("Unexpected external import namespace:" + path)
            external_paths[path] = digest
    if module in formats:
        for origin in formats[module]["expected_origins"]:
            check(fresh + "/" + stems[origin] + ".olean" in matched_owned,
                  "audit_reads_actual_prior_fresh_origin:" + origin)
    expected_outputs = {"strict/" + stem + suffix for suffix in SUFFIXES}
    check(set(r["outputs_sha256"]) == expected_outputs, "all_six_exact_output_companions:" + module)
    for name, digest in r["outputs_sha256"].items():
        check(name not in all_outputs and members.get(prefix + name) == digest
              and HEX.fullmatch(digest), "fresh_output_checkpoint_binding")
        all_outputs[name] = digest
    logname = "progress/logs/" + module + ".log"
    logbytes = raw(logname)
    check(sha(logbytes) == r["log_sha256"]
          == members[prefix + "logs/" + module + ".log"], "complete_root_log_rehash:" + module)
    total_classes.update(classes)
    owned_edges[module] = sorted(prior_modules)
    row_reviews.append({
        "order": order, "module": module, "source_sha256": r["source_sha256"],
        "log": {"bytes": len(logbytes), "sha256": sha(logbytes)},
        "compiler_sha256": r["compiler_sha256"],
        "passed_stable": True, "exact_commands": True,
        "recorded_imports": len(imports), "import_classes": dict(classes),
        "prior_fresh_modules": sorted(prior_modules),
        "all_six_output_hashes": r["outputs_sha256"],
        "elapsed_seconds": r["elapsed_seconds"]})

actual_strict_outputs = {k[len(prefix):]: v for k, v in members.items()
                         if k.startswith(prefix + "strict/")}
check(actual_strict_outputs == all_outputs and len(all_outputs) == 258,
      "complete_258_output_inventory")
check(reported_fresh["outputs_sha256"] == all_outputs
      and reported_fresh["owned_inherited_outputs"] == 0
      and reported_fresh["fresh_roots"] == 43 and reported_fresh["audits"] == 6
      and reported_fresh["borrowed_count"] == len(borrowed), "independent_fresh_report_agrees")
check(diagnostics["detected_headers"] == diagnostics["captured_headers"] == 0
      and diagnostics["capture_truncated"] is False, "zero_diagnostic_headers")

# The receiver retained and rehashed these exact progress files from the checkpoint.
for name in ["plan.json", "summary.json", "strict-results.json", "strict-inherited.json"]:
    check(read_files["progress/" + name]["sha256"] == members[prefix + name],
          "complete_progress_archive_binding:" + name)
for name, ident in read_files.items():
    if name in retained:
        check(retained[name] == ident, "retained_input_inventory_binding:" + name)
check(sha((E / "verification.json").read_bytes()) == inventory["verification_sha256"],
      "verification_inventory_binding")

missing_retained = sorted(name for name in retained if not (E / name).is_file())
expected_initial_missing = [
    "proof-source/.github/workflows/lean-ci.yml",
    "proof-source/.github/workflows/relative-parameter-fredholm-validation-23c584.yml"]
check(missing_retained in ([], expected_initial_missing), "explicit_upload_omission_boundary")
report = {
    "schema": "relative-fredholm-independent-fresh-provenance-review-v1",
    "review_status": "fresh-provenance-passed",
    "artifact_handoff_complete": not missing_retained,
    "missing_retained_files": missing_retained,
    "proof_source": PROOF, "executed_recipe": RECIPE, "producer": provider,
    "source_guards_rehashed_from_present_files_and_immutable_git": len(source_rows),
    "owned_lean_sources_rehashed": 43,
    "fresh_roots": 43, "audit_roots": 6,
    "six_companions_per_root": list(SUFFIXES),
    "fresh_output_companions": len(all_outputs),
    "complete_root_logs_rehashed": 43,
    "full_root_log_bytes": sum(r["log"]["bytes"] for r in row_reviews),
    "borrowed_entries_checked": len(borrowed),
    "owned_families_in_borrowed_namespace": 0,
    "total_recorded_imports": sum(r["recorded_imports"] for r in row_reviews),
    "import_occurrences_by_class": dict(total_classes),
    "unique_prior_owned_paths": len(unique_owned_paths),
    "unique_borrowed_import_paths": len(unique_borrowed_paths),
    "unique_external_paths": len(external_paths),
    "external_digests_present_in_streamed_cache": sum(d in cache_hashes for d in external_paths.values()),
    "exact_fresh_order_and_hashes_verified": True,
    "every_audit_read_every_expected_prior_fresh_origin": True,
    "diagnostic_headers": 0,
    "strict_source_rows": row_reviews,
    "input_file_hashes": read_files,
    "check_counts": dict(checks),
    "scope_limits": [
        "Independent local rehashing covers all present proof source bodies and complete owned-root logs.",
        "The 258 native output bodies are bound through all fresh receipts to the complete checkpoint inventory; this reviewer did not independently replay the 4GB producer archive or locally load those binaries.",
        "The full receiver already streamed and hashed every original checkpoint member; its success and input/output manifests remain separately authenticated by the transport owner.",
        "Every owned import is tied to the exact earlier fresh path and digest; no digest-only substitution is accepted for owned outputs.",
        "Borrowed project imports are checked against the complete stable borrowed path/hash inventory; external package/compiler bodies are not independently rebuilt by this reviewer.",
        "The prior dependency baseline assurance remains the reviewed fixed restoration recipe and its successful executed restore step, not independent replay of that upstream archive.",
        "This report does not independently assert mathematical contract, axiom/type/body interpretation, publication approval, or complete handoff while any listed retained file is missing."
    ]}
rebind_path = E.parent / "complete-upload-rebind.json"
if rebind_path.is_file():
    rebind_raw = rebind_path.read_bytes()
    rebind = json.loads(rebind_raw, object_pairs_hook=unique_object)
    provider_path = E.parent / "receiver-provider.json"
    receiver_provider_raw = provider_path.read_bytes()
    receiver_provider = json.loads(receiver_provider_raw, object_pairs_hook=unique_object)
    artifact = receiver_provider["artifact"]
    receiver_run = receiver_provider["run"]
    receiver_jobs = receiver_provider["jobs"]["jobs"]
    check(rebind["complete_artifact"] is True and rebind["complete_file_count"] == 391
          and rebind["shared_files_byte_identical"] == 389
          and rebind["changed_shared_files"] == [] and rebind["removed_files"] == [],
          "complete_upload_rebind")
    check(artifact["id"] == rebind["current_artifact_id"] == 16482894542
          and artifact["size_in_bytes"] == rebind["current_artifact_bytes"] == 19820008
          and artifact["digest"] == "sha256:" + rebind["current_artifact_sha256"]
          == "sha256:4e51950d02ab746d1abf2ebc014049157410ba877921e6177328607bfca159eb",
          "exact_complete_receiver_artifact")
    check(receiver_run["id"] == rebind["receiver_run_id"] == 48705278917
          and receiver_run["run_attempt"] == 1
          and receiver_run["head_sha"] == rebind["receiver_workflow_commit"]
          == "9a774902621207637bf892b25801eb968c62061b"
          and receiver_run["status"] == "completed" and receiver_run["conclusion"] == "success",
          "exact_successful_receiver")
    check(len(receiver_jobs) == 1 and receiver_jobs[0]["id"] == rebind["receiver_job_id"] == 149714751021
          and receiver_jobs[0]["run_id"] == receiver_run["id"]
          and receiver_jobs[0]["status"] == "completed"
          and receiver_jobs[0]["conclusion"] == "success"
          and all(s["conclusion"] == "success" for s in receiver_jobs[0]["steps"]),
          "receiver_job_all_steps_passed")
    archive_path = E.parent / "receiver-artifact.zip"
    with archive_path.open("rb") as stream:
        actual_zip_sha = hashlib.file_digest(stream, "sha256").hexdigest()
    check(archive_path.stat().st_size == artifact["size_in_bytes"]
          and actual_zip_sha == rebind["current_artifact_sha256"],
          "independent_receiver_zip_rehash")
    check(not missing_retained
          and set(rebind["newly_retained_files"]) == set(expected_initial_missing),
          "both_hidden_sources_present")
    for name, binding in rebind["newly_retained_files"].items():
        b = (E / name).read_bytes()
        check(binding == {"bytes": len(b), "sha256": sha(b), "git_blob": gitsha(b)},
              "newly_retained_workflow_rehash")
    partial_path = args.output.parent / "independent-fresh-provenance.partial-upload.json"
    partial_raw = partial_path.read_bytes()
    check(sha(partial_raw) == "33d2045cce669d2ecb8c5986f2c2945a012d3709516bb422db403d317e4652a3",
          "original_provenance_review_identity")
    partial = json.loads(partial_raw, object_pairs_hook=unique_object)
    check(partial["strict_source_rows"] == row_reviews
          and all(read_files.get(n) == h for n, h in partial["input_file_hashes"].items()),
          "all_103_reviewed_inputs_and_43_rows_unchanged")
    report["complete_upload_binding"] = {
        "artifact_id": artifact["id"], "artifact_bytes": artifact["size_in_bytes"],
        "artifact_sha256": actual_zip_sha, "receiver_run_id": receiver_run["id"],
        "receiver_attempt": 1, "receiver_job_id": receiver_jobs[0]["id"],
        "receiver_workflow_commit": receiver_run["head_sha"],
        "complete_file_count": 391, "prior_shared_files_byte_identical": 389,
        "own_prior_reviewed_inputs_byte_identical": len(partial["input_file_hashes"]),
        "prior_review_sha256": sha(partial_raw),
        "transport_rebind_receipt_sha256": sha(rebind_raw),
        "receiver_provider_receipt_sha256": sha(receiver_provider_raw),
        "newly_retained_files": rebind["newly_retained_files"]}
    report["check_counts"] = dict(checks)
args.output.parent.mkdir(parents=True, exist_ok=True)
args.output.write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n")
print(json.dumps({k:v for k,v in report.items()
                  if k not in ("strict_source_rows", "input_file_hashes", "producer", "check_counts")},
                 ensure_ascii=False, sort_keys=True))
print(json.dumps({"report_bytes": args.output.stat().st_size,
                  "report_sha256": sha(args.output.read_bytes()),
                  "input_files_rehashed": len(read_files),
                  "checks": sum(checks.values())}, sort_keys=True))
