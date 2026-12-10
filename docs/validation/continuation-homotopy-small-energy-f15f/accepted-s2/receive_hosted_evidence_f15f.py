#!/usr/bin/env python3
"""Decode the published transport and review existing controller receipts.

This program does not compile Lean, change repository status, execute packet
contents, or turn a producer hash into an independently rehashed output facet.
It writes only the requested analysis directory and a review JSON file.
"""

import argparse
import base64
import collections
import gzip
import hashlib
import json
import pathlib
import re
import subprocess


ACTION = "continuation-homotopies--parameter-small-energy"
SCHEMA = "jain-homotopy-small-energy-evidence-v1"
REPOSITORY = "gexahedron/unit-vector-flows-lean"
PREFIX = "JAIN_F15F_EVIDENCE_"
FIXED = [
    "lean-toolchain", "lakefile.toml", "lake-manifest.json",
    "tools/lean/ci.py", "tools/lean/lean_gate.py", "tools/lean/local_ci.py",
    ".github/workflows/lean-ci.yml",
    "ci/lean/contributions/continuation-homotopy-small-energy-20261210-f15f.json",
]
VERIFIER = "tools/lean/continuation_homotopy_small_energy_audit_f15f.py"


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def safe_relative(name):
    p = pathlib.PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts and "\\" not in name
            and p.as_posix() == name, "Unsafe packet path: " + name)
    return pathlib.Path(*p.parts)


def write_exact(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not path.is_symlink(), "Refusing linked analysis output: " + str(path))
    if path.exists():
        require(path.read_bytes() == raw, "Existing analysis output differs: " + str(path))
    else:
        path.write_bytes(raw)


def dump(path, value):
    write_exact(path, (json.dumps(value, sort_keys=True, indent=2) + "\n").encode())


def decode(log, out):
    text = log.read_text()
    found = collections.defaultdict(list)
    pattern = re.compile(r"^\ufeff?(?:\d{4}-\d\d-\d\dT\S+\s+)?" + PREFIX + r"([A-Z]+) (.*)$")
    for line in text.splitlines():
        match = pattern.match(line)
        if match:
            found[match[1]].append(match[2])
    require(len(found["META"]) == len(found["END"]) == len(found["RECEIPT"]) == 1,
            "Expected exactly one complete transport packet")
    meta = json.loads(found["META"][0])
    require(meta["encoding"] == "base64+gzip", "Unexpected packet encoding")
    chunks = {}
    for line in found["CHUNK"]:
        match = re.fullmatch(r"(\d+)/(\d+) ([A-Za-z0-9+/=]+)", line)
        require(match is not None, "Malformed packet chunk")
        index, count = int(match[1]), int(match[2])
        require(count == meta["chunks"] and 1 <= index <= count and index not in chunks,
                "Repeated or inconsistent chunk inventory")
        chunks[index] = match[3]
    require(len(chunks) == meta["chunks"], "Incomplete packet chunks")
    packed = base64.b64decode("".join(chunks[i] for i in range(1, len(chunks) + 1)), validate=True)
    require(len(packed) == meta["gzip_bytes"] and sha256(packed) == meta["gzip_sha256"]
            and found["END"][0] == meta["gzip_sha256"], "Compressed packet checksum differs")
    raw = gzip.decompress(packed)
    require(len(raw) == meta["json_bytes"] and sha256(raw) == meta["json_sha256"],
            "Uncompressed packet checksum differs")
    packet = json.loads(raw)
    require(packet["schema"] == SCHEMA, "Unexpected packet schema")
    require(len(packet["files"]) == meta["files"], "Packet file count differs")
    compact = json.loads(found["RECEIPT"][0])
    projected = [json.loads(line) for line in found["ROOT"]]
    receipt = packet["receipt"]
    expected_compact = {k: v for k, v in receipt.items() if k != "strict_records"}
    expected_compact["strict_record_count"] = len(receipt["strict_records"])
    require(compact == expected_compact and projected == receipt["strict_records"],
            "Compact records differ from the full packet")
    inventory = []
    for name, item in sorted(packet["files"].items()):
        relative = safe_relative(name)
        data = base64.b64decode(item["base64"], validate=True)
        require(sha256(data) == item["sha256"] and git_blob(data) == item["git_blob_sha1"],
                "Packet member checksum differs: " + name)
        inventory.append({"path": name, "sha256": sha256(data),
                          "git_blob_sha1": git_blob(data), "bytes": len(data)})
        write_exact(out / "files" / relative, data)
    write_exact(out / "packet.json.gz", packed)
    dump(out / "receipt.json", receipt)
    dump(out / "transport-review.json", {
        "status": "lossless-transport-verified", "acceptance": "none",
        "job_log_sha256": sha256(log.read_bytes()), "meta": meta,
        "files": inventory, "compact_and_full_records_identical": True,
    })
    print(json.dumps({"status": "lossless-transport-verified", "meta": meta,
                      "controller_status": receipt["status"],
                      "strict_records": len(receipt["strict_records"])}))


def review(directory, repo, review_head, expected_run, expected_job, provider_run,
           provider_job, merge_commit, provider_artifacts, reference_identity, workflow_source):
    receipt = json.loads((directory / "receipt.json").read_text())
    files = directory / "files"
    run_name = receipt["run"]
    require(re.fullmatch(r"[0-9]+", run_name), "Invalid controller run name")
    run = files / ".lean-ci/runs" / run_name
    plan = json.loads((run / "plan.json").read_text())
    summary = json.loads((run / "summary.json").read_text())
    strict = json.loads((run / "strict-results.json").read_text())
    inherited = json.loads((run / "strict-inherited.json").read_text())
    latest = json.loads((files / ".lean-ci/latest.json").read_text())
    manifest = json.loads((repo / FIXED[-1]).read_text())
    roots = sorted(set(manifest["roots"] + manifest["audits"]))
    audits = sorted(manifest["audits"])
    require(manifest["action"] == plan["action"] == receipt["action"] == ACTION,
            "Action identity differs")
    require(plan == json.loads((files / ".lean-ci/plan.json").read_text()) == summary["plan"],
            "Plan copies differ")
    require(plan["roots"] == roots == receipt["roots"] and len(roots) == 22,
            "Owned-root inventory differs")
    require(plan["audits"] == audits == receipt["audits"] == strict["audits"]
            and len(audits) == 1 and not plan["whole_project"], "Audit/scope inventory differs")
    require(summary["status"] == receipt["status"] == latest["status"]
            == "strict-roots-passed-review-required" and summary["exit_code"] == receipt["exit_code"] == 0,
            "No complete successful scoped fresh receipt")
    require(pathlib.PurePosixPath(latest["run"]).name == run_name, "Latest points to another run")
    require(receipt["identity"] == summary["identity"], "Runtime identity copies differ")
    require(summary["identity"] == reference_identity,
            "Hosted compiler/configuration identity differs from the previously qualified runtime")
    producer = receipt["producer"]
    tested_commit = plan["source_commit"]
    require(tested_commit == receipt["source_commit"] == producer["GITHUB_SHA"],
            "Tested checkout identities differ")
    require(producer["REVIEW_HEAD_SHA"] == review_head
            and producer["GITHUB_REPOSITORY"] == REPOSITORY
            and producer["GITHUB_RUN_ID"] == str(expected_run), "Producer identity differs")
    require(provider_run["id"] == expected_run and provider_run["head_sha"] == review_head
            and provider_run["path"] == ".github/workflows/lean-ci.yml"
            and provider_run["head_repository"]["full_name"] == REPOSITORY,
            "Provider run does not identify this source/workflow")
    attempt = int(producer["GITHUB_RUN_ATTEMPT"])
    require(provider_run["status"] == "completed" and provider_run["conclusion"] == "success"
            and provider_run["event"] == producer["GITHUB_EVENT_NAME"] == "pull_request"
            and provider_run["run_attempt"] == attempt,
            "Provider run is not the successful expected PR attempt")
    require(provider_job["id"] == expected_job and provider_job["run_id"] == expected_run,
            "Provider job identity differs")
    require(provider_job["status"] == "completed" and provider_job["conclusion"] == "success"
            and provider_job.get("run_attempt", attempt) == attempt,
            "Provider job is not the successful expected attempt")
    require(merge_commit["sha"] == tested_commit and len(merge_commit["parents"]) == 2
            and merge_commit["parents"][1]["sha"] == review_head,
            "Tested PR merge does not have the reviewed source as second parent")
    require(plan["comparison_base"] == merge_commit["parents"][0]["sha"],
            "Scoped comparison base differs from the actual PR merge base")
    source_files = []
    paths = [m.replace(".", "/") + ".lean" for m in roots] + FIXED
    require(re.fullmatch(r"[0-9a-f]{40}", review_head), "Invalid reviewed commit identity")
    tree = subprocess.check_output(
        ["git", "ls-tree", "-r", "-z", review_head, "--", *paths, VERIFIER], cwd=repo)
    published_blobs = {}
    for entry in tree.split(b"\0"):
        if entry:
            header, name = entry.split(b"\t", 1)
            published_blobs[name.decode()] = header.decode().split()[2]
    require(workflow_source["requested_ref"] == producer["GITHUB_WORKFLOW_SHA"]
            and workflow_source["sha"] == published_blobs[".github/workflows/lean-ci.yml"]
            and git_blob(workflow_source["content"].encode()) == workflow_source["sha"],
            "Executing workflow is not the reviewed workflow blob")
    for name in sorted(paths):
        raw = (files / name).read_bytes()
        require(raw == (repo / name).read_bytes(), "Packet source differs from published analysis source: " + name)
        row = {"path": name, "sha256": sha256(raw), "git_blob_sha1": git_blob(raw), "bytes": len(raw)}
        require(row["git_blob_sha1"] == published_blobs[name], "Source differs from reviewed Git tree: " + name)
        require(receipt["input_files"][name] == {k: row[k] for k in ("sha256", "git_blob_sha1")},
                "Compact source binding differs: " + name)
        source_files.append(row)
    verifier_bytes = (repo / VERIFIER).read_bytes()
    require(git_blob(verifier_bytes) == published_blobs[VERIFIER], "Verifier differs from reviewed Git tree")
    source_files.append({"path": VERIFIER, "sha256": sha256(verifier_bytes),
                         "git_blob_sha1": git_blob(verifier_bytes), "bytes": len(verifier_bytes),
                         "binding": "independently fetched published source; outside packet"})
    require(set(plan["source_sha256"]) == set(roots), "Planned source hash inventory differs")
    for module in roots:
        require(plan["source_sha256"][module] == sha256((files / (module.replace(".", "/") + ".lean")).read_bytes()),
                "Planned source bytes differ: " + module)
    require(summary["identity"]["configuration"] == {
        name: sha256((files / name).read_bytes()) for name in FIXED[:3]}, "Configuration identity differs")
    records = strict["records"]
    require(len(records) == 22 and sorted(r["module"] for r in records) == roots,
            "Fresh record inventory is incomplete or repeated")
    projected = {r["module"]: r for r in receipt["strict_records"]}
    require(len(projected) == 22 and set(projected) == set(roots), "Compact record inventory differs")
    facets = {}
    owned_import_count = 0
    fresh_path_segment = "/.lean-ci/runs/" + run_name + "/strict/"
    for record in records:
        module = record["module"]
        require(record["status"] == "passed" and record["exit_code"] == 0
                and record["inputs_stable"] is True, "Non-passing fresh root: " + module)
        require(record["compiler_sha256"] == summary["identity"]["compiler_sha256"]
                and record["source_sha256"] == plan["source_sha256"][module],
                "Fresh compiler/source identity differs: " + module)
        cmd, native = record["command"], record["compiler_command"]
        require(len(cmd) == len(native) == 9 and cmd[1:] == native[1:]
                and native[1:5] == ["-DwarningAsError=true", "-j1", "-M10000", "-o"]
                and native[6] == "-i", "Fresh command differs from published controller/workflow: " + module)
        stem = module.replace(".", "/")
        require(native[5].endswith("/.lean-ci/runs/" + run_name + "/strict/" + stem + ".olean")
                and native[7].endswith("/.lean-ci/runs/" + run_name + "/strict/" + stem + ".ilean")
                and native[8].endswith("/" + stem + ".lean"), "Fresh path binding differs: " + module)
        log = run / "logs" / (module + ".log")
        require(sha256(log.read_bytes()) == record["log_sha256"], "Original fresh log hash differs: " + module)
        imports = record["imports_sha256"]
        require(all(re.fullmatch(r"[0-9a-f]{64}", digest) for digest in imports.values()),
                "Malformed imported-artifact digest")
        for path, digest in imports.items():
            if "/JainFirst/" not in path:
                continue
            module_relative = "JainFirst/" + path.split("/JainFirst/", 1)[1]
            owner = next((candidate for candidate in roots
                          if module_relative.startswith(candidate.replace(".", "/") + ".")), None)
            if owner is not None:
                require(fresh_path_segment in path and owner in facets
                        and facets[owner].get("strict/" + module_relative) == digest,
                        "Owned import is not a matching previously fresh facet: " + path)
                owned_import_count += 1
            elif fresh_path_segment in path:
                require(path in inherited["borrowed"]
                        and inherited["borrowed"][path]["sha256"] == digest,
                        "Imported inherited facet differs from its preservation receipt: " + path)
        compact = projected[module]
        for key in ["module", "status", "exit_code", "command", "compiler_command", "source_sha256",
                    "compiler_sha256", "inputs_stable", "log_sha256", "outputs_sha256"]:
            require(compact[key] == record[key], "Compact fresh record differs: " + module)
        require(compact["imports_count"] == len(imports) and compact["imports_manifest_sha256"] ==
                sha256(json.dumps(imports, sort_keys=True, separators=(",", ":")).encode()),
                "Compact imported-artifact map binding differs: " + module)
        outputs = record["outputs_sha256"]
        require("strict/" + stem + ".olean" in outputs and "strict/" + stem + ".ilean" in outputs,
                "Expected owned output facets absent: " + module)
        require(all(p.startswith("strict/" + stem + ".") and re.fullmatch(r"[0-9a-f]{64}", h)
                    for p, h in outputs.items()), "Output facet scope/hash differs: " + module)
        facets[module] = outputs
    require(sorted(inherited["owned_roots"]) == roots and inherited["inputs_stable"] is True,
            "Inherited namespace inventory/stability differs")
    leaked = []
    for borrowed, original in inherited["borrowed"].items():
        require(fresh_path_segment in borrowed, "Inherited target is outside the actual fresh namespace")
        relative = borrowed.split(fresh_path_segment, 1)[1]
        safe_relative(relative)
        require(original["source"].endswith("/.lake/build/lib/lean/" + relative),
                "Inherited source/target module paths differ")
        if any(relative.startswith(module.replace(".", "/") + ".") for module in roots):
            leaked.append(borrowed)
        require(re.fullmatch(r"[0-9a-f]{64}", original["sha256"]), "Malformed inherited-artifact digest")
    require(not leaked, "An owned output was borrowed into the fresh namespace")
    artifacts = provider_artifacts["artifacts"]
    checkpoint_artifacts = [a for a in artifacts if a["name"] == "lean-checkpoint-" + str(attempt)]
    require(len(checkpoint_artifacts) == 1, "Provider checkpoint artifact missing or ambiguous")
    checkpoint = checkpoint_artifacts[0]
    require(not checkpoint.get("expired") and checkpoint["size_in_bytes"] > 0
            and re.fullmatch(r"sha256:[0-9a-f]{64}", checkpoint["digest"]),
            "Provider checkpoint artifact metadata is not usable")
    checksum_file = files / ".lean-ci/checkpoint.sha256"
    require(checksum_file.read_text().split()[0] == receipt["checkpoint_sha256"], "Checkpoint checksum copies differ")
    review = {
        "status": "receipt-structure-and-content-verified", "acceptance": "independent-aggregation-required",
        "review_tool_sha256": sha256(pathlib.Path(__file__).read_bytes()),
        "action": ACTION, "proof_source_commit": review_head, "tested_merge_commit": tested_commit,
        "metadata_base_commit": merge_commit["parents"][0]["sha"], "source_files": source_files,
        "fresh_owned_roots": len(records), "all_root_records_passed": True,
        "all_original_root_logs_rehashed": True, "all_source_bytes_match_published_source": True,
        "all_import_maps_bound_and_stable": True, "owned_outputs_borrowed": leaked,
        "fresh_owned_import_facets_matched": owned_import_count,
        "inherited_inputs_stable": True, "inherited_artifact_count": len(inherited["borrowed"]),
        "controller_identity": summary["identity"], "producer_recorded_output_facets": facets,
        "previously_qualified_runtime_identity_matched": True,
        "executing_workflow_sha": producer["GITHUB_WORKFLOW_SHA"],
        "executing_workflow_blob": workflow_source["sha"],
        "output_facet_boundary": {
            "actual_bytes_in_small_packet": False, "actual_output_facet_bytes_independently_rehashed": False,
            "location": "Original provider checkpoint contains the owned strict basename.* files",
            "claim": "Producer-recorded facet digests verified against full receipts; no byte-level facet rehash claimed",
        },
        "provider": {"run_id": expected_run, "job_id": expected_job, "run_status": provider_run["status"],
                     "run_conclusion": provider_run.get("conclusion"), "job_conclusion": provider_job.get("conclusion"),
                     "artifact": checkpoint, "checkpoint_tar_sha256": receipt["checkpoint_sha256"]},
        "audit_log": str(run / "logs" / (audits[0] + ".log")),
        "audit_type_and_original_contract_review": "separate complete-DAG verifier and mathematical review",
    }
    dump(directory / "receipt-review.json", review)
    print(json.dumps({"status": review["status"], "fresh_owned_roots": len(records),
                      "inherited_artifacts": len(inherited["borrowed"]), "source_files": len(source_files),
                      "actual_output_facet_bytes_independently_rehashed": False}))


def main():
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="operation", required=True)
    dec = sub.add_parser("decode")
    dec.add_argument("--log", type=pathlib.Path, required=True)
    dec.add_argument("--out", type=pathlib.Path, required=True)
    rev = sub.add_parser("review")
    for name in ["directory", "repo", "provider-run", "provider-job", "merge-commit", "provider-artifacts", "reference-summary", "workflow-source"]:
        rev.add_argument("--" + name, type=pathlib.Path, required=True)
    rev.add_argument("--review-head", required=True)
    rev.add_argument("--run", type=int, required=True)
    rev.add_argument("--job", type=int, required=True)
    args = parser.parse_args()
    if args.operation == "decode":
        decode(args.log, args.out)
    else:
        read = lambda p: json.loads(p.read_text())
        review(args.directory, args.repo, args.review_head, args.run, args.job,
               read(args.provider_run), read(args.provider_job), read(args.merge_commit), read(args.provider_artifacts),
               read(args.reference_summary)["identity"], read(args.workflow_source))


if __name__ == "__main__":
    main()
