#!/usr/bin/env python3
"""Independent review of a completed nine-root hosted evidence artifact.

No compiler is started. Every project source, receipt, dependency binding, new
output artifact and audit record is checked. Official external caches remain an
explicit inherited foundation. Only after all checks pass are repository-ready
evidence files written; this program has no GitHub write capability.
"""
import argparse
import collections
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import zipfile

COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
BASELINE = "1cabafaff1e8a0c9833e419511dd08a774218a27"
REPOSITORY = "gexahedron/unit-vector-flows-lean"
REPOSITORY_ID = 1477884363
BRANCH = "codex/continuation-universal-validation-20261206-215c"
WORKFLOW = ".github/workflows/continuation-universal-validation.yml"
PARTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig")
CONFIGS = ("lean-toolchain", "lake-manifest.json", "lakefile.toml")
HELPERS = {"ImportHeaders.lean", "adaptation-provenance.json", "audit_evidence.py",
           "bootstrap_external.py", "ci_common.py", "expected-sources.json",
           "export_checkpoint.py", "fetch_checkpoint.py", "lean_build.py",
           "package_evidence.py", "prepare_ci.py", "run_validation.py",
           "source_policy.py", "stamp_cache.py", "targets.txt",
           "verify_imports.py", "workflow.yml"}
MATHLIB_OPTIONS = [
    "-Dpp.unicode.fun=true", "-DautoImplicit=false", "-DmaxSynthPendingDepth=3",
    "-Dweak.linter.unreachableTactic=false", "-Dweak.linter.unnecessarySeqFocus=false",
    "-Dweak.linter.mathlibStandardSet=true", "-Dweak.linter.style.header=true",
    "-Dweak.linter.checkInitImports=true", "-Dweak.linter.allScriptsDocumented=true",
    "-Dweak.linter.style.longFile=1500"]
TAUCETI_OPTIONS = [
    "-Dweak.linter.mathlibStandardSet=true", "-Dweak.linter.unusedVariables.analyzeTactics=true",
    "-Dweak.linter.style.longFile=1500", "-Dweak.linter.style.longFileDefValue=1500",
    "-Dweak.linter.style.header=true", "-DwarningAsError=true"]

def require(ok, message):
    if not ok:
        raise ValueError(message)

def unique_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key: " + key)
            result[key] = value
        return result
    def invalid(value):
        raise ValueError("Nonfinite JSON number: " + value)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=invalid)

def sha_bytes(raw):
    return hashlib.sha256(raw).hexdigest()

def sha_file(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()

def git_head(repo):
    return subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()

def git_hashes(repo, commit, paths):
    proc = subprocess.Popen(["git", "-C", str(repo), "cat-file", "--batch"],
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    result = {}
    try:
        for path in paths:
            proc.stdin.write((commit + ":" + path + "\n").encode())
            proc.stdin.flush()
            header = proc.stdout.readline().decode().strip().split()
            require(len(header) == 3 and header[1] == "blob", "Missing git blob: " + path)
            data = proc.stdout.read(int(header[2]))
            require(proc.stdout.read(1) == b"\n", "Malformed git batch framing")
            result[path] = sha_bytes(data)
    finally:
        proc.stdin.close()
        proc.wait(timeout=30)
    require(proc.returncode == 0, "git cat-file failed")
    return result

def project_tree(repo, commit):
    raw = subprocess.check_output(["git", "-C", str(repo), "ls-tree", "-rz", "--full-tree", commit])
    result = {}
    for row in raw.split(b"\0"):
        if not row:
            continue
        header, path = row.split(b"\t", 1)
        mode, kind, blob = header.split()
        name = path.decode()
        if kind == b"blob" and name.startswith("JainFirst/") and name.endswith(".lean"):
            require(mode == b"100644", "Unexpected proof source git mode: " + name)
            result[name] = blob.decode()
    return result

def source_certificate(module, nodes, sources, configs, snapshot, logical_repo):
    memo, visiting = {}, set()
    def options(name):
        root = PurePosixPath(nodes[name]["root"]).name
        if root == "mathlib" and name.split(".")[0] in {"Mathlib", "Archive", "Counterexamples"}:
            return MATHLIB_OPTIONS
        return TAUCETI_OPTIONS if root == "TauCeti" and name.split(".")[0] == "TauCeti" else []
    def visit(name):
        if name in memo:
            return memo[name]
        if name not in nodes:
            payload = {"builtin": name, "compiler": COMPILER}
        else:
            require(name not in visiting, "Import cycle: " + name)
            visiting.add(name)
            node = nodes[name]
            package_configs = {} if node["root"] == logical_repo else {
                node["root"] + "/" + key: snapshot[node["root"] + "/" + key]
                for key in ("lakefile.lean", "lakefile.toml", "lean-toolchain", "lake-manifest.json")
                if node["root"] + "/" + key in snapshot}
            payload = {"module": name, "source": node["source"], "source_sha256": sources[name],
                       "configuration": configs, "packageConfiguration": package_configs,
                       "packageOptions": options(name), "compiler": COMPILER,
                       "imports": [[dep, visit(dep)] for dep in node["imports"]]}
            visiting.remove(name)
        memo[name] = sha_bytes(canonical(payload))
        return memo[name]
    value = visit(module)
    return {"schema": "recursive-source-dag-sha256-v1", "module": module, "sha256": value,
            "source_modules": sum(name in nodes for name in memo)}

def main(args):
    pin = unique_json(args.pin.read_bytes())
    provider = unique_json(args.provider.read_bytes())
    run, artifact = provider["run"], provider["artifact"]
    require(run["repository"]["full_name"] == run["head_repository"]["full_name"] == REPOSITORY
            and run["repository"]["id"] == run["head_repository"]["id"] == REPOSITORY_ID
            and run["event"] == "pull_request" and run["path"] == WORKFLOW
            and run["head_branch"] == BRANCH, "Unexpected producer repository/workflow/branch")
    require(run["status"] == "completed" and run["conclusion"] == "success",
            "No acceptance: producer workflow did not complete successfully")
    require(run["id"] == pin["producer_run_id"] and run["run_attempt"] == pin["producer_run_attempt"]
            and run["head_sha"] == pin["producer_helper_commit"], "Producer pin differs")
    require(artifact["id"] == pin["artifact_id"] and not artifact["expired"]
            and artifact["size_in_bytes"] == pin["artifact_bytes"]
            and artifact["digest"] == "sha256:" + pin["artifact_sha256"], "Artifact provider pin differs")
    arun = artifact["workflow_run"]
    require(arun["id"] == run["id"] and arun["head_sha"] == run["head_sha"]
            and arun["repository_id"] == arun["head_repository_id"] == REPOSITORY_ID
            and arun["head_branch"] == BRANCH
            and artifact["name"] == f"continuation-universal-evidence-{run['id']}-{run['run_attempt']}",
            "Artifact producer identity differs")
    require(args.evidence.stat().st_size == artifact["size_in_bytes"]
            and "sha256:" + sha_file(args.evidence) == artifact["digest"],
            "Evidence ZIP bytes differ from authenticated provider")
    require(git_head(args.bundle) == run["head_sha"]
            and git_head(args.repo) == pin["proof_source_commit"], "Immutable checkout HEAD differs")
    with zipfile.ZipFile(args.evidence) as archive:
        members = archive.infolist()
        names = [entry.filename for entry in members]
        require(len(names) == len(set(names)), "Duplicate ZIP member")
        for entry in members:
            path = PurePosixPath(entry.filename)
            require(not path.is_absolute() and ".." not in path.parts and str(path) == entry.filename
                    and not entry.is_dir() and not stat.S_ISLNK(entry.external_attr >> 16),
                    "Unsafe evidence member: " + entry.filename)
        manifest = unique_json(archive.read("manifest.json"))
        require(set(names) == set(manifest["files"]) | {"manifest.json"}, "Incomplete manifest")
        for name, row in manifest["files"].items():
            require(archive.getinfo(name).file_size == row["bytes"], "Manifest size differs: " + name)
            digest = hashlib.sha256()
            with archive.open(name) as stream:
                for block in iter(lambda: stream.read(1024 * 1024), b""):
                    digest.update(block)
            require(digest.hexdigest() == row["sha256"], "Manifest digest differs: " + name)
        def read(name):
            return unique_json(archive.read(name))
        def sha(name):
            return manifest["files"][name]["sha256"]
        require(manifest["candidate_complete"] is True, "No complete nine-root candidate")
        candidate = read("continuation-universal-acceptance-candidate.json")
        require(candidate["status"] == "strict-checks-complete-independent-review-required",
                "Unexpected candidate status")
        spec = read("helpers/expected-sources.json")
        proof, targets = spec["source_commit"], spec["targets"]
        expected_targets = {"JainFirst.Pairwise.NativeSelectedContinuationUniversal" + suffix
                            for suffix in ("", "Tests", "Geometry", "Parameters", "Directions", "Targets", "Readout", "Actual", "Audit")}
        require(len(targets) == 9 and set(targets) == expected_targets and candidate["targets"] == targets,
                "Exact nine-root inventory differs")
        require(candidate["proof_source_commit"] == proof == manifest["source_commit"] == pin["proof_source_commit"],
                "Proof source pins differ")
        require(str(run["id"]) == candidate["run_id"] == manifest["run_id"]
                and str(run["run_attempt"]) == candidate["run_attempt"] == manifest["run_attempt"],
                "Run identity/attempt differs")
        require(candidate["compiler_sha256"] == manifest["compiler_sha256"] == COMPILER,
                "Compiler pin differs")
        helper_hashes, helper_paths = {}, {}
        for name in names:
            if not name.startswith("helpers/"):
                continue
            short = name.removeprefix("helpers/")
            local = (args.bundle / WORKFLOW if short == "workflow.yml" else
                     args.bundle / ".github/scripts/continuation-universal" / short)
            require(local.is_file() and sha_file(local) == sha(name),
                    "Archived helper differs from immutable producer checkout: " + name)
            helper_hashes[short] = sha(name)
            helper_paths[short] = str(local.relative_to(args.bundle))
        expected_helpers = HELPERS | ({"diagnose_failed_roots.py"} if
            (args.bundle / ".github/scripts/continuation-universal/diagnose_failed_roots.py").is_file() else set())
        require(set(helper_hashes) == expected_helpers, "Exact helper inventory differs")
        immutable_helper_hashes = git_hashes(args.bundle, run["head_sha"], sorted(helper_paths.values()))
        require(all(immutable_helper_hashes[helper_paths[name]] == digest for name, digest in helper_hashes.items()),
                "Archived helper differs from immutable producer git blob")
        prepare = read("ci-prepare.json")
        logical_repo, logical_lean = prepare["logical_repo"], prepare["logical_lean"]
        require(prepare["proof_source_commit"] == proof and prepare["compiler_sha256"] == COMPILER
                and prepare["workflow_commit"] == candidate["workflow_commit"], "Preparation pins differ")
        require(isinstance(candidate["workflow_commit"], str)
                and re.fullmatch(r"[0-9a-f]{40}", candidate["workflow_commit"])
                and candidate["workflow_sha"] == prepare["workflow_sha"] == candidate["workflow_commit"],
                "Producer workflow/event SHA binding differs")
        nodes = read("current-closure.json")
        headers = read("exact-import-closure.json")
        require(headers["compiler_sha256"] == COMPILER
                and headers["parser_sha256"] == sha("helpers/ImportHeaders.lean")
                and set(headers["modules"]) == set(nodes), "Import parser/graph coverage differs")
        snapshot = read("ci-bootstrap/source-config-before.json")
        require(snapshot == read("ci-bootstrap/source-config-after.json"),
                "Bootstrap changed source/configuration bytes")
        project = {name for name, node in nodes.items() if node["root"] == logical_repo}
        external = set(nodes) - project
        sources = {name: headers["modules"][name]["source_sha256"] for name in nodes}
        for name, node in nodes.items():
            require(snapshot[node["source"]] == sources[name], "Source inventory differs: " + name)
            parsed = [row[0] for row in headers["modules"][name]["imports"] if row[0] in nodes]
            require(parsed == [dep for dep in node["imports"] if dep in nodes], "Import edges differ: " + name)
            for dep in node["imports"]:
                require(dep in nodes or dep.split(".")[0] in {"Init", "Lean", "Std", "Lake"},
                        "Unaccounted non-core import: " + dep)
        reachable, visiting = set(), set()
        def walk(name):
            if name not in nodes or name in reachable:
                return
            require(name not in visiting, "Import cycle: " + name)
            visiting.add(name)
            for dep in nodes[name]["imports"]:
                walk(dep)
            visiting.remove(name)
            reachable.add(name)
        for name in targets:
            walk(name)
        require(reachable == set(nodes), "Graph contains unreachable or missing module entries")
        relative_sources = {name: str(PurePosixPath(nodes[name]["source"]).relative_to(logical_repo))
                            for name in project}
        git_sources = git_hashes(args.repo, proof, sorted(set(relative_sources.values()) | set(CONFIGS)))
        for name, relative in relative_sources.items():
            require(git_sources[relative] == sources[name], "Source differs from immutable proof git tree: " + name)
        configs = {logical_repo + "/" + name: spec["configuration_files"][name] for name in CONFIGS}
        for name in CONFIGS:
            require(sha("proof-source/" + name) == git_sources[name] == configs[logical_repo + "/" + name]
                    == snapshot[logical_repo + "/" + name], "Project configuration differs: " + name)
        require(set(spec["files"]) == {name.replace(".", "/") + ".lean" for name in targets},
                "Owned source path inventory differs")
        for relative, expected in spec["files"].items():
            require(sha("proof-source/" + relative) == expected == git_sources[relative]
                    and sha_file(args.repo / relative) == expected, "Owned source is not exact: " + relative)
        require(candidate["owned_source_sha256"] == spec["files"] == prepare["files"],
                "Owned source inventory differs")
        external_inventory = read("ci-bootstrap/external-artifacts.json")
        require(set(external_inventory) == external, "External inventory is incomplete")
        outputs = {}
        for name in external:
            row = external_inventory[name]
            require(row["source_sha256"] == sources[name] and set(row["artifacts"]) == set(PARTS),
                    "External source/six-part inventory differs: " + name)
            outputs[name] = {value["path"]: value["sha256"] for value in row["artifacts"].values()}
            prefix = nodes[name]["output"].removesuffix(".olean")
            require(set(outputs[name]) == {prefix + part for part in PARTS}, "External output paths differ: " + name)
        receipts = {name: read("receipts/" + name + ".json") for name in project}
        for name, receipt in receipts.items():
            require(receipt["module"] == name and receipt["exit_code"] == 0 and receipt["stable"] is True
                    and receipt["all_six_artifacts"] is True, "Unsuccessful/incomplete receipt: " + name)
            require(receipt["compilerDistribution"]["lean_binary_sha256"] == COMPILER
                    and receipt["compilerDistribution"]["release"] == "v4.36.0", "Receipt compiler differs: " + name)
            prefix = nodes[name]["output"].removesuffix(".olean")
            require(set(receipt["artifacts"]) == {prefix + part for part in PARTS}, "Output paths differ: " + name)
            require(receipt["log_sha256"] == sha("logs/" + name + ".log"), "Compiler log differs: " + name)
            outputs[name] = receipt["artifacts"]
        for name, receipt in receipts.items():
            node = nodes[name]
            expected_inputs = {node["source"]: sources[name], **configs}
            for dep in node["imports"]:
                if dep in nodes:
                    expected_inputs[nodes[dep]["source"]] = sources[dep]
                    expected_inputs.update(outputs[dep])
            require(receipt["source_and_imports_before"] == receipt["source_and_imports_after"] == expected_inputs,
                    "Recursive direct-input binding differs: " + name)
            command = receipt["command"]
            require(type(receipt["warningAsError"]) is bool, "Nonboolean warning policy: " + name)
            require(command[:2] == [logical_lean, "-j1"] and re.fullmatch(r"-M[1-9][0-9]*", command[2]),
                    "Unexpected compiler invocation: " + name)
            wanted = command[:3] + (["-DwarningAsError=true"] if receipt["warningAsError"] else [])
            wanted += ["-o", node["output"], "-i", node["output"].removesuffix(".olean") + ".ilean", node["source"]]
            require(command == wanted and receipt["cwd"] == logical_repo and receipt["packageOptions"] == []
                    and receipt["packageConfiguration"] == {}, "Project recipe/options differ: " + name)
        policy = read("transitive-source-replay-policy.json")
        require(policy["baseline_immutable_source"] == BASELINE, "Changed-source baseline differs")
        before_tree, proof_tree = project_tree(args.repo, BASELINE), project_tree(args.repo, proof)
        changed = {path.removesuffix(".lean").replace("/", ".") for path, blob in proof_tree.items()
                   if before_tree.get(path) != blob}
        require(set(policy["changed_project_sources"]) == changed
                and len(policy["changed_project_sources"]) == len(changed)
                and policy["seeds"] == sorted(changed | set(targets)),
                "Changed-source seeds differ from immutable baseline/proof git trees")
        seeds, affected, memo, active = set(policy["seeds"]), set(), {}, set()
        def needs_replay(name):
            if name not in nodes:
                return False
            if name in memo:
                return memo[name]
            require(name not in active, "Replay import cycle: " + name)
            active.add(name)
            value = name in seeds or any(needs_replay(dep) for dep in nodes[name]["imports"])
            active.remove(name)
            memo[name] = value
            if value:
                affected.add(name)
            return value
        for name in project:
            needs_replay(name)
        affected &= project
        replay = candidate["source_replay_validation"]
        require(replay["policy_sha256"] == sha("transitive-source-replay-policy.json")
                and replay["affected_count"] == len(affected)
                and {row["module"] for row in replay["validated"]} == affected
                and len(replay["validated"]) == len(affected), "Changed-source replay coverage differs")
        certificates = {}
        for name in affected | set(targets):
            row = receipts[name]["sourceReplay"]
            cert = source_certificate(name, nodes, sources, configs, snapshot, logical_repo)
            require(row["kind"] == "fresh-compiler" and row["before"] == row["after"] == cert,
                    "Reconstructed source-DAG digest differs: " + name)
            certificates[name] = cert
        for row in replay["validated"]:
            require(row["receipt_sha256"] == sha("receipts/" + row["module"] + ".json")
                    and row["certificate"] == certificates[row["module"]], "Replay collector row differs")
        target_rows = []
        require(set(candidate["target_receipts"]) == set(targets), "Candidate receipt inventory differs")
        for name in targets:
            receipt = receipts[name]
            require(receipt["warningAsError"] is True and receipt["command"][2] == "-M10000"
                    and receipt["sourceReplay"]["strictInvocation"] is True
                    and receipt["ciExecution"]["GITHUB_RUN_ID"] == str(run["id"])
                    and receipt["ciExecution"]["GITHUB_RUN_ATTEMPT"] == str(run["run_attempt"])
                    and receipt["ciExecution"]["GITHUB_SHA"] == candidate["workflow_commit"]
                    and receipt["ciExecution"]["CONSERVATION_CI_WORKFLOW_SHA"] == candidate["workflow_commit"],
                    "Owned root was not fresh strict in this run: " + name)
            require(candidate["target_receipts"][name] == sha("receipts/" + name + ".json"),
                    "Candidate receipt binding differs: " + name)
            parts = {}
            for path, digest in receipt["artifacts"].items():
                relative = str(PurePosixPath(path).relative_to(logical_repo + "/.lake/build/lib/lean"))
                member = "target-artifacts/" + relative
                require(sha(member) == digest, "Fresh exported artifact differs: " + member)
                parts[relative] = {"sha256": digest, "bytes": manifest["files"][member]["bytes"]}
            target_rows.append({"module": name, "source": relative_sources[name], "source_sha256": sources[name],
                "strict": True, "exit_code": 0, "inputs_unchanged": True, "command": receipt["command"],
                "receipt_sha256": sha("receipts/" + name + ".json"), "log_sha256": receipt["log_sha256"],
                "direct_imports": nodes[name]["imports"], "full_source_dag": certificates[name],
                "six_part_artifacts": parts, "seconds": receipt["seconds"]})
        parser_path = args.bundle / ".github/scripts/continuation-universal/audit_evidence.py"
        loader = importlib.util.spec_from_file_location("exact_producer_audit_parser", parser_path)
        parser = importlib.util.module_from_spec(loader)
        loader.loader.exec_module(parser)
        require(len(spec["audits"]) == 1, "Expected one exhaustive audit")
        audit_spec = spec["audits"][0]
        audit_module = audit_spec["audit_module"]
        audit_text = archive.read("logs/" + audit_module + ".log").decode()
        audit = parser.validate_log(audit_text, audit_spec)
        audit["audit_module"] = audit_module
        require(audit["required_public"] == 42 and len(audit["origins"]) == 8
                and audit["required_theorems"] == 34 and audit["required_definitions"] == 8,
                "Eight-origin/42-head audit or declaration kinds differ")
        require(read("audit-summary.json") == candidate["actual_origin_audit"] == [audit]
                and candidate["audit_summary_sha256"] == sha("audit-summary.json"), "Audit summary differs")
        marker = audit_spec["audit_record_prefix"] + " "
        audit_rows = [unique_json(line.split(marker, 1)[1]) for line in audit_text.splitlines() if marker in line]
        audit_summary = {"origins": len(audit["origins"]), "required_public": audit["required_public"],
                         "declarations": audit["declarations"], "private": audit["private"],
                         "distinct_axioms": sorted({axiom for row in audit_rows for axiom in row["axioms"]})}
        provenance = read("ci-bootstrap/provenance.json")
        require(provenance["status"] == "ready" and provenance["sources_and_configurations_unchanged"] is True
                and provenance["all_six_external_parts"] is True
                and provenance["external_artifact_inventory_sha256"] == sha("ci-bootstrap/external-artifacts.json")
                and provenance["compiler"]["lean_sha256"] == COMPILER and provenance["repository"]["head"] == proof
                and provenance["closure_sha256"] == sha("current-closure.json")
                and provenance["closure_count"] == len(nodes) and provenance["external_module_count"] == len(external)
                and provenance["artifact_part_count"] == 6 * len(external)
                and provenance["builder_sha256"] == sha("helpers/lean_build.py"), "External provenance differs")
        for command in provenance["commands"]:
            require(command["exit_code"] == 0
                    and command["log_sha256"] == sha("ci-bootstrap/" + command["log"]),
                    "External bootstrap command/log binding differs: " + command["name"])
        classes = collections.Counter((str(row["ciExecution"]["GITHUB_RUN_ID"]), row["warningAsError"])
                                      for name, row in receipts.items() if name not in targets)
        report = {"schema": "native-continuation-universal-independent-hosted-build/v2",
            "status": "independently-reviewed-nine-root-strict-success", "proof_source_commit": proof,
            "provider": {"repository": REPOSITORY, "run_id": run["id"], "run_attempt": run["run_attempt"],
                "run_conclusion": run["conclusion"], "helper_commit": run["head_sha"],
                "workflow_event_commit": candidate["workflow_commit"], "artifact_id": artifact["id"],
                "artifact_name": artifact["name"], "archive_bytes": artifact["size_in_bytes"],
                "archive_sha256": artifact["digest"].removeprefix("sha256:"),
                "artifact_expires_at": artifact["expires_at"], "manifest_sha256": sha_bytes(archive.read("manifest.json")),
                "manifest_members_verified": len(manifest["files"])},
            "independent_review": {"run_id": os.environ.get("GITHUB_RUN_ID"),
                "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
                "reviewer_sha256": sha_file(Path(__file__)), "reviewer_head": git_head(Path(__file__).resolve().parents[3]),
                "scope": "A separate hosted read-only job downloaded the completed producer artifact and independently checked its bytes, sources, recursive receipts and audit."},
            "compiler": {"release": "v4.36.0", "sha256": COMPILER,
                         "official_archive_sha256": prepare["toolchain_archive_sha256"]},
            "configuration_files": spec["configuration_files"],
            "package_pins": read("proof-source/lake-manifest.json")["packages"],
            "reviewed_helper_sha256": helper_hashes, "targets": target_rows,
            "axiom_audit": {"summary": audit_summary, "origins": audit["origins"],
                "required_heads": audit_spec["required_heads"], "all_originating_declarations": audit_rows,
                "log_sha256": sha("logs/" + audit_module + ".log"),
                "scope": "Compiled exact-origin enumeration includes all private/generated declarations; the pinned Lean audit checks kinds and visibility of all 42 required exported heads."},
            "foundation": {"project_modules": len(project), "external_modules": len(external),
                "recursively_bound_project_receipts": len(receipts),
                "project_sources_checked_against_immutable_git_tree": len(project),
                "source_replay_certificates_independently_recomputed": len(certificates),
                "changed_project_source_seeds_checked_against_git_trees": len(changed),
                "changed_source_baseline_commit": BASELINE,
                "inherited_and_dependency_receipt_classes": [
                    {"producer_run_id": run_id, "warningAsError": strict, "modules": count}
                    for (run_id, strict), count in sorted(classes.items())],
                "checkpoint_transport": read("checkpoint-adoption.json"),
                "external_inventory_sha256": sha("ci-bootstrap/external-artifacts.json"),
                "exact_import_inventory_sha256": sha("exact-import-closure.json"),
                "source_configuration_before_sha256": sha("ci-bootstrap/source-config-before.json"),
                "source_configuration_after_sha256": sha("ci-bootstrap/source-config-after.json"),
                "scope": "Every project receipt is recursively bound to exact current source/configuration, compiler recipe, child outputs and compiler log. All nine owned roots are fresh warnings-as-errors invocations with all six exported artifacts independently hashed. Official pinned external caches remain inherited: their inventory and source/configuration provenance are checked, but their proof kernels were not independently replayed by this reviewer."}}
        preserve(archive, manifest, report, project, nodes, sources, outputs, args.output)
        print("CONTINUATION_EVIDENCE_REVIEW_SUCCESS " + json.dumps(
            {"source_commit": proof, "producer_run_id": run["id"], "targets": len(target_rows),
             "audit": audit_summary}, sort_keys=True), flush=True)

def preserve(archive, manifest, report, project, nodes, sources, outputs, destination):
    """Write durable small evidence only after every independent check succeeded."""
    require(not destination.exists(), "Refusing an existing output directory")
    destination.mkdir(parents=True)
    prefix = "blueprint/evidence/native-continuation-universal"
    files = {}
    def put(relative, raw):
        path = destination / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        require(not path.exists(), "Duplicate durable output: " + relative)
        path.write_bytes(raw)
        files[relative] = {"bytes": len(raw), "sha256": sha_bytes(raw)}
    def pretty(value):
        return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    for row in report["targets"]:
        for folder, suffix in (("receipts", ".json"), ("logs", ".log")):
            name = folder + "/" + row["module"] + suffix
            relative = prefix + "/" + name
            put(relative, archive.read(name))
            row["receipt_repository_path" if folder == "receipts" else "log_repository_path"] = relative
    for name in ("audit-summary.json", "ci-prepare.json", "checkpoint-adoption.json"):
        put(prefix + "/" + name, archive.read(name))
    put(prefix + "/provider.json", pretty(report["provider"]))
    record_paths = sorted({folder + "/" + name + suffix for name in project
                           for folder, suffix in (("receipts", ".json"), ("logs", ".log"))})
    external_boundary = sorted({dep for name in project for dep in nodes[name]["imports"]
                                if dep in nodes and dep not in project})
    foundation = {"schema": "continuation-universal-project-receipts-and-logs/v1",
        "proof_source_commit": report["proof_source_commit"], "producer": report["provider"],
        "project_modules": sorted(project),
        "sources_and_imports": {name: {"source": nodes[name]["source"], "source_sha256": sources[name],
                                      "imports": nodes[name]["imports"]} for name in sorted(project)},
        "external_boundary": {name: {"source": nodes[name]["source"], "source_sha256": sources[name],
                                    "artifacts": outputs[name]} for name in external_boundary},
        "files": {name: {"sha256": manifest["files"][name]["sha256"], "bytes": manifest["files"][name]["bytes"],
                         "text": archive.read(name).decode()} for name in record_paths},
        "scope": "Exact current-closure project receipts and logs, with direct source/import and external boundary bindings. No compiled artifacts or dependency-cache binaries are duplicated. External proof kernels remain an inherited foundation."}
    raw = canonical(foundation)
    packed = gzip.compress(raw, compresslevel=9, mtime=0)
    foundation_path = prefix + "/project-receipts-and-logs.json.gz"
    put(foundation_path, packed)
    report["foundation"]["durable_project_receipts"] = {
        "path": foundation_path, "bytes": len(packed), "sha256": sha_bytes(packed),
        "uncompressed_bytes": len(raw), "uncompressed_sha256": sha_bytes(raw),
        "modules": len(project), "receipt_and_log_files": len(record_paths)}
    durable_manifest = {"schema": "continuation-universal-durable-evidence/v1",
                        "proof_source_commit": report["proof_source_commit"], "files": dict(files)}
    durable_path = prefix + "/manifest.json"
    durable_raw = pretty(durable_manifest)
    put(durable_path, durable_raw)
    report["full_evidence"] = {"authenticated_artifact": report["provider"],
        "durable_repository_manifest": durable_path, "durable_manifest_sha256": sha_bytes(durable_raw),
        "scope": "The repository-ready bundle retains all nine readable receipts/logs, exhaustive audit summary and rows, provider/preparation records, and exact recursive project receipts/logs in compressed form. The larger hosted artifact contains additional external/source inventories and follows the recorded provider expiration. No compiled dependency cache is copied."}
    report_path = "blueprint/evidence/native-continuation-universal-build.json"
    put(report_path, pretty(report))
    (destination / "paths.json").write_text(json.dumps(sorted(files), indent=2) + "\n")
    (destination / "context.json").write_text(json.dumps({
        "schema": "continuation-universal-reviewed-output-context/v1",
        "proof_source_commit": report["proof_source_commit"],
        "producer_run_id": report["provider"]["run_id"],
        "review_run_id": os.environ.get("GITHUB_RUN_ID"),
        "reviewer_head": report["independent_review"]["reviewer_head"],
        "status": report["status"]}, sort_keys=True) + "\n")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pin", type=Path, required=True)
    parser.add_argument("--provider", type=Path, required=True)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    main(parser.parse_args())
