#!/usr/bin/env python3
"""Read-only review of a provider-pinned section evidence archive."""
import argparse, hashlib, json, pathlib, stat, zipfile

def check(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def unique(raw):
    def pairs(xs):
        out = {}
        for k, v in xs:
            check(k not in out, "Duplicate JSON key: " + k)
            out[k] = v
        return out
    def invalid(value):
        raise ValueError("Nonfinite JSON: " + value)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=invalid)

p = argparse.ArgumentParser()
p.add_argument("archive")
p.add_argument("review_inputs")
args = p.parse_args()
inputs = unique(pathlib.Path(args.review_inputs).read_bytes())
provider, run, spec = inputs["provider"], inputs["run"], inputs["spec"]
raw = pathlib.Path(args.archive).read_bytes()
check(len(raw) == provider["size_in_bytes"], "Provider archive size mismatch")
check("sha256:" + sha(raw) == provider["digest"], "Provider archive digest mismatch")
check(provider["workflow_run"]["id"] == run["id"] == inputs["run_id"], "Wrong provider run")
check(provider["workflow_run"]["head_sha"] == run["head_sha"] == inputs["helper_commit"], "Wrong helper head")
check(run["event"] == "pull_request" and run["status"] == "completed" and run["conclusion"] == "success", "Run is not successful and complete")
with zipfile.ZipFile(args.archive) as z:
    names = [i.filename for i in z.infolist() if not i.is_dir()]
    check(len(names) == len(set(names)), "Duplicate archive member")
    for i in z.infolist():
        path = pathlib.PurePosixPath(i.filename)
        check(not path.is_absolute() and ".." not in path.parts, "Unsafe archive path")
        check(not stat.S_ISLNK(i.external_attr >> 16), "Unexpected archive symlink")
    read = z.read
    obj = lambda n: unique(read(n))
    manifest = obj("manifest.json")
    check(set(names) == set(manifest["files"]) | {"manifest.json"}, "Manifest inventory differs")
    for name, metadata in manifest["files"].items():
        data = read(name)
        check(len(data) == metadata["bytes"] and sha(data) == metadata["sha256"], "Manifest mismatch: " + name)
    check(manifest["source_commit"] == spec["source_commit"] and manifest["run_id"] == str(run["id"]), "Manifest provenance mismatch")
    check(manifest["candidate_complete"] is True, "No complete candidate")
    check(obj("helpers/expected-sources.json") == spec, "Exact published specification differs")
    for entry in inputs["helper_entries"]:
        name = "helpers/" + ("workflow.yml" if "/workflows/" in entry["path"] else pathlib.PurePosixPath(entry["path"]).name)
        data = read(name)
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        check(blob == entry["sha"], "Published helper bytes differ: " + name)
    for name, digest in (spec["files"] | spec["configuration_files"]).items():
        check(sha(read("proof-source/" + name)) == digest, "Pinned proof/config bytes differ: " + name)
    candidate = obj("relative-homotopy-acceptance-candidate.json")
    check(candidate["status"] == "strict-checks-complete-independent-review-required", "Unexpected candidate status")
    check(candidate["proof_source_commit"] == spec["source_commit"], "Candidate source differs")
    check(candidate["run_id"] == str(run["id"]) and candidate["run_attempt"] == str(run["run_attempt"]), "Candidate run differs")
    check(candidate["targets"] == spec["targets"] and candidate["owned_source_sha256"] == spec["files"], "Candidate source scope differs")
    compiler = candidate["compiler_sha256"]
    check(compiler == "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00", "Compiler identity differs")
    check(candidate["workflow_commit"] == candidate["workflow_sha"], "Workflow merge identity differs")
    preparation = obj("ci-prepare.json")
    check(preparation["workflow_commit"] == candidate["workflow_commit"] == preparation["workflow_sha"], "Preparation workflow differs")
    check(preparation["proof_source_commit"] == spec["source_commit"], "Preparation source differs")
    repo = preparation["logical_repo"]
    output_root = repo + "/.lake/build/lib/lean/"
    receipts, output_hashes = {}, {}
    for module in spec["targets"]:
        name = "receipts/" + module + ".json"
        data = read(name)
        check(sha(data) == candidate["target_receipts"][module], "Candidate receipt differs: " + module)
        receipt = unique(data)
        receipts[module] = receipt
        check(receipt["module"] == module and receipt["exit_code"] == 0 and receipt["stable"] is True, "Unsuccessful or unstable root")
        check(receipt["warningAsError"] is True and receipt["all_six_artifacts"] is True, "Root is not strict and complete")
        check(receipt["packageOptions"] == [] and receipt["packageConfiguration"] == {}, "Unexpected owned-root package recipe")
        path = module.replace(".", "/")
        expected = [preparation["logical_lean"], "-j1", "-M10000", "-DwarningAsError=true",
                    "-o", output_root + path + ".olean", "-i", output_root + path + ".ilean", repo + "/" + path + ".lean"]
        check(receipt["command"] == expected and receipt["cwd"] == repo, "Exact compiler command differs: " + module)
        check(receipt["source_and_imports_before"] == receipt["source_and_imports_after"], "Compiler inputs changed")
        check(receipt["compilerDistribution"] == {"release":"v4.36.0","lean_binary_sha256":compiler}, "Receipt compiler differs")
        check(receipt["ciExecution"]["GITHUB_RUN_ID"] == str(run["id"]), "Receipt from another run")
        check(receipt["ciExecution"]["GITHUB_RUN_ATTEMPT"] == str(run["run_attempt"]), "Receipt from another attempt")
        check(receipt["ciExecution"]["GITHUB_SHA"] == candidate["workflow_commit"], "Receipt workflow differs")
        check(receipt["ciExecution"]["CONSERVATION_CI_WORKFLOW_SHA"] == candidate["workflow_commit"], "Receipt workflow guard differs")
        start, finish = receipt["ciExecution"]["started_unix_time"], receipt["ciExecution"]["finished_unix_time"]
        check(candidate["started_unix"] <= start <= finish <= candidate["finished_unix"], "Receipt outside this fresh run")
        replay = receipt["sourceReplay"]
        check(replay["kind"] == "fresh-compiler" and replay["strictInvocation"] is True and replay["before"] == replay["after"], "Stale or nonstrict source replay")
        check(replay["after"]["module"] == module, "Wrong recursive certificate origin")
        expected_outputs = {output_root + path + suffix for suffix in [".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig"]}
        check(set(receipt["artifacts"]) == expected_outputs, "Incomplete six-part artifact inventory")
        for full, digest in receipt["artifacts"].items():
            check(sha(read("target-artifacts/" + full.removeprefix(output_root))) == digest, "Output artifact differs")
            output_hashes[full] = digest
        check(sha(read("logs/" + module + ".log")) == receipt["log_sha256"], "Compiler log differs")
    known_inputs = {repo + "/" + name: digest for name, digest in (spec["files"] | spec["configuration_files"]).items()} | output_hashes
    for module, receipt in receipts.items():
        snapshots = receipt["source_and_imports_before"]
        own = repo + "/" + module.replace(".", "/") + ".lean"
        check(snapshots[own] == known_inputs[own], "Receipt does not bind exact own source")
        for path, digest in snapshots.items():
            if path in known_inputs:
                check(digest == known_inputs[path], "Owned source/output import differs: " + path)
    queue = obj("replay-status.json")
    check(queue["failed"] is False and queue["pending"] == 0 and not queue["running"] and queue["done"] == queue["total"], "Incomplete strict queue")
    check(set(queue["strict_roots_done"]) == set(spec["targets"]), "Missing fresh strict roots")
    check(sha(read("audit-summary.json")) == candidate["audit_summary_sha256"], "Audit summary differs")
    check(obj("audit-summary.json") == candidate["actual_origin_audit"], "Candidate audit differs")
    audit = spec["audits"][0]
    required = audit["required_heads"]
    rows, origins, totals = {}, {}, []
    for line in read("logs/" + audit["audit_module"] + ".log").decode().splitlines():
        if audit["audit_record_prefix"] + " " in line:
            row = unique(line.split(audit["audit_record_prefix"] + " ", 1)[1])
            check(row["name"] not in rows and row["module"] in required, "Duplicate or foreign actual-origin declaration")
            check(set(row["axioms"]) <= {"propext","Classical.choice","Quot.sound"}, "Nonstandard recursive axiom")
            check(row["required_public"] == (row["name"] in required[row["module"]]), "Public-head marker differs")
            check(not row["required_public"] or row["private"] is False, "Required head is private")
            rows[row["name"]] = row
        elif audit["audit_origin_prefix"] + " " in line:
            row = unique(line.split(audit["audit_origin_prefix"] + " ", 1)[1])
            check(row["module"] not in origins, "Duplicate origin summary")
            origins[row["module"]] = row
        elif audit["audit_total_prefix"] + " " in line:
            totals.append(unique(line.split(audit["audit_total_prefix"] + " ", 1)[1]))
    check(set(origins) == set(required) and len(totals) == 1, "Missing actual-origin summaries")
    for module, heads in required.items():
        actual = [r for r in rows.values() if r["module"] == module]
        check({r["name"] for r in actual if r["required_public"]} == set(heads), "Required originating head missing")
        check(origins[module] == {"module":module,"declarations":len(actual),"private":sum(r["private"] for r in actual),"required_public":len(heads)}, "Origin counts differ")
    total = {"origins":len(required),"declarations":len(rows),"private":sum(r["private"] for r in rows.values()),
             "required_public":sum(map(len,required.values())),"distinct_axioms":sorted({a for r in rows.values() for a in r["axioms"]})}
    totals[0]["distinct_axioms"] = sorted(totals[0]["distinct_axioms"])
    check(totals[0] == total, "Whole-audit counts differ")
    replay = candidate["source_replay_validation"]
    check(sha(read("transitive-source-replay-policy.json")) == replay["policy_sha256"], "Changed-source policy differs")
    check(replay["affected_count"] == len(replay["validated"]), "Affected replay inventory incomplete")
    check(set(spec["targets"]) <= {r["module"] for r in replay["validated"]}, "Fresh roots absent from recursive replay")
    for row in replay["validated"]:
        data = read("receipts/" + row["module"] + ".json")
        check(sha(data) == row["receipt_sha256"], "Affected-module receipt differs")
        check(unique(data)["sourceReplay"]["after"] == row["certificate"], "Recursive replay certificate differs")
    print(json.dumps({"provider_artifact":provider["id"],"zip_sha256":sha(raw),"manifest_members":len(names)-1,
        "proof_source_commit":spec["source_commit"],"helper_commit":inputs["helper_commit"],"workflow_commit":candidate["workflow_commit"],
        "run_id":run["id"],"fresh_strict_roots":len(receipts),"actual_origin_audit":total,
        "source_replay_affected":replay["affected_count"],"status":"evidence-checks-passed; independent mathematical acceptance remains separate"},indent=2))
