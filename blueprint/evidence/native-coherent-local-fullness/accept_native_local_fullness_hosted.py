#!/usr/bin/env python3
"""Reconstructed independent acceptance checker after the executor lost /tmp.

This is a new, explicitly reviewed implementation, not recovery of predecessor
134e544c... byte-for-byte. It never invokes Lean or a build driver. Only pure
parsing, recipe and bounded-retry functions are extracted from authenticated CI
source. Non-exported inherited binaries remain an explicitly named foundation.
"""
import argparse
import ast
import base64
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import zipfile

# The exact repository import DAG is deeper than Python's small default limit.
sys.setrecursionlimit(30000)

BASE = Path("/workspace/scratch/33b22a72589c")
REPO = BASE / "unit-vector-flows-lean"
BUILD = BASE / "build"
LEAN = Path("/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux/bin/lean")
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
ARCHIVE = "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb"
BASELINE = "1cabafaff1e8a0c9833e419511dd08a774218a27"
PREDECESSOR = "134e544c4ff4d5fa3e2c1aaa7dd24e36555319bed97b8817127e55e59c2678df"
INVENTORY = "224067c088a5f20fa4fd3256f03f6be37e2674ddbfd3ab58dc73fdc23b2eecaf"
PARTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig")
CONFIG_NAMES = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
PACKAGE_CONFIGS = ("lakefile.lean", "lakefile.toml", "lean-toolchain", "lake-manifest.json")
HELPER_HASHES = {
    "audit_evidence.py": "c458080adf6858d286cc61f516cc4cf7e9b3c5aa25ce18290a2950324d1f8e1e",
    "bootstrap_external.py": "148bbb9226e3b7efd0c2e3b6a6aaf60162f349fac415b72ece5e7635bdecfbdb",
    "ci_common.py": "b70a361315b07bc3290aa5c1d99aca1ecf5399e7f12689cdc49353e4a7f46906",
    "lean_build.py": "22e705ceb4e4b00ad3b2291f72f5894a2d0d47e15849ecdb2a66d0a0ed9eac18",
    "package_evidence.py": "9ab4fbe038989b014d922ce4d6dc5222adfcaa4926f1cf396d6fd0c42cfdefd9",
    "prepare_ci.py": "80e195f526482221a9a2ec3c1e6f438b85e705df5717ca8b123a0c23f49f73ce",
    "run_validation.py": "c90dbafcfc42d1a7a944be3df5a56f24a5ba3680d3690a9d0c6992d0321129c6",
    "source_policy.py": "f26a300e75a16f7a9141268428e7ba72451467003d34744c83bc8bf11a383cef",
    "stamp_cache.py": "812421a57551912db38708dabe194e5158b8014ec6a5929109425c54e6693802",
    "targets.txt": "21426aa06234acc0c9bcd79a0fcd092d4e67178fa58cd5bb0d9f4c0681448227",
    "workflow.yml": "a6dd8c0bee8db88917ff552cb260ead877e61918663a073f193dc349b2a6018a",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def unique_json(raw):
    def pairs(items):
        value = {}
        for key, item in items:
            require(key not in value, "Duplicate JSON key: " + key)
            value[key] = item
        return value
    def invalid(value):
        raise ValueError("Non-finite JSON value: " + value)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=invalid)


def hash_string(value):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None


def read_regular(path):
    path = Path(path)
    require(path.is_file() and not path.is_symlink(), "Not a regular file: " + str(path))
    before = path.stat()
    value = path.read_bytes()
    after = path.stat()
    signature = lambda s: (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
    require(signature(before) == signature(after), "File changed during read: " + str(path))
    return value


class GitTree:
    def __init__(self, repo, commit):
        self.repo = Path(repo).resolve()
        self.commit = commit
        require(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "Immutable Git commit required")
        require(self.git("rev-parse", commit + "^{commit}").decode().strip() == commit,
                "Git commit did not resolve exactly")
        self.tree_sha = self.git("rev-parse", commit + "^{tree}").decode().strip()
        self.files = {}
        for row in self.git("ls-tree", "-rz", "--full-tree", commit).split(b"\0"):
            if not row:
                continue
            header, raw_path = row.split(b"\t", 1)
            mode, kind, oid = header.split()
            if kind == b"blob":
                self.files[raw_path.decode()] = (mode.decode(), oid.decode())
        self.process = subprocess.Popen(
            ["git", "-C", str(self.repo), "cat-file", "--batch"],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.cache = {}

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.repo), *args])

    def blob(self, path):
        require(path in self.files and self.files[path][0] == "100644",
                "Missing/nonregular immutable source: " + path)
        oid = self.files[path][1]
        if oid not in self.cache:
            self.process.stdin.write((oid + "\n").encode())
            self.process.stdin.flush()
            header = self.process.stdout.readline().decode().strip().split()
            require(len(header) == 3 and header[:2] == [oid, "blob"],
                    "Git blob response identity differs")
            value = self.process.stdout.read(int(header[2]))
            require(self.process.stdout.read(1) == b"\n", "Truncated Git blob response")
            require(hashlib.sha1(b"blob " + str(len(value)).encode() + b"\0" + value).hexdigest() == oid,
                    "Git blob hash differs")
            self.cache[oid] = value
        return self.cache[oid]

    def close(self):
        self.process.stdin.close()
        self.process.stdout.close()
        require(self.process.wait() == 0, "Git batch reader failed")


def pure_builder(source, owned):
    names = {
        "module_memory_mib", "package_options", "retry_require", "retry_json",
        "compiler_command", "retry_ci_times", "validate_memory_failure",
        "retry_embedded_failure", "receipt_memory_mib", "strip_comments", "imports", "outputs",
    }
    constants = {
        "MEMORY_RETRY_SCHEMA", "MEMORY_RETRY_MIB", "MEMORY_RETRY_AVAILABLE_MIB",
        "MEMORY_FAILURE_LOG", "MAX_RETRY_RECEIPT_BYTES", "MAX_RETRY_LOG_BYTES",
    }
    tree = ast.parse(source)
    selected = []
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name in names:
            selected.append(node)
        elif isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            if node.targets[0].id in constants:
                selected.append(node)
    require({n.name for n in selected if isinstance(n, ast.FunctionDef)} == names,
            "Pure builder function inventory differs")
    env = dict(base64=base64, hashlib=hashlib, json=json, math=math, re=re,
               pathlib=__import__("pathlib"), REPO=REPO, LEAN=LEAN,
               RECEIPTS=BUILD / "receipts", COMPILER_SHA=COMPILER,
               OWNED_STRICT_MODULES=set(owned), package_configuration=lambda node: {})
    exec(compile(ast.Module(body=selected, type_ignores=[]), "<authenticated-pure-builder>", "exec"), env)
    return env


class SourceText:
    def __init__(self, data):
        self.data = data
    def read_text(self):
        return self.data.decode()


def validate_contents(args, archive, provider):
    read = archive.read
    jread = lambda name: unique_json(read(name))
    manifest = jread("manifest.json")
    candidate = jread("native-local-fullness-acceptance-candidate.json")
    runtime = provider["workflowMergeSha"]
    run_id = str(args.expected_run_id)
    attempt = str(provider["runAttempt"])
    helper_tree = GitTree(args.proof_repo, args.expected_helper_commit)
    helper_root = Path(args.helper_root)
    helper_hashes = {}
    helper_bytes = {}
    for name in sorted(set(HELPER_HASHES) | {"expected-sources.json"}):
        relative = (".github/workflows/native-local-fullness-validation.yml" if name == "workflow.yml"
                    else ".github/scripts/native-local-fullness/" + name)
        value = helper_tree.blob(relative)
        require(read_regular(helper_root / relative) == value == read("helpers/" + name),
                "Frozen/Git/exported helper bytes differ: " + relative)
        if name in HELPER_HASHES:
            require(digest(value) == HELPER_HASHES[name], "Previously reviewed helper changed: " + name)
        helper_hashes[relative] = digest(value)
        helper_bytes[name] = value
    helper_tree.close()
    require({n for n in archive.namelist() if n.startswith("helpers/")} ==
            {"helpers/" + n for n in helper_bytes}, "Exported helper set differs")
    spec = unique_json(helper_bytes["expected-sources.json"])
    inventory = {key: spec[key] for key in ("targets", "audit_module", "required_heads")}
    require(digest(canonical(inventory)) == INVENTORY, "Exact ten-root/28-head inventory differs")
    targets = spec["targets"]
    require(len(targets) == 10 and len(set(targets)) == 10 and len(spec["required_heads"]) == 9,
            "Unexpected target/origin count")
    require(helper_bytes["targets.txt"] == ("\n".join(targets) + "\n").encode(),
            "Target text inventory differs")
    proof = spec["source_commit"]
    tree = GitTree(args.proof_repo, proof)
    current_head = tree.git("rev-parse", "HEAD").decode().strip()
    current = GitTree(args.proof_repo, current_head)
    baseline = GitTree(args.baseline_repo or args.proof_repo, BASELINE)
    require(manifest["source_commit"] == proof and manifest["compiler_sha256"] == COMPILER and
            str(manifest["run_id"]) == run_id and str(manifest["run_attempt"]) == attempt and
            manifest["candidate_complete"] is True, "Manifest execution/source boundary differs")
    require(candidate["schema"] == "native-local-fullness-hosted-candidate/v1" and
            candidate["status"] == "strict-checks-complete-independent-review-required" and
            candidate["proof_source_commit"] == proof and candidate["workflow_commit"] == runtime and
            candidate["workflow_sha"] == runtime and candidate["compiler_sha256"] == COMPILER and
            str(candidate["run_id"]) == run_id and str(candidate["run_attempt"]) == attempt and
            candidate["targets"] == targets, "Candidate execution/source boundary differs")
    start, finish = candidate["started_unix"], candidate["finished_unix"]
    require(all(type(t) in (int, float) and math.isfinite(t) for t in (start, finish)) and
            0 < start <= finish, "Invalid candidate interval")
    root_configs = {p: digest(tree.blob(p)) for p in CONFIG_NAMES}
    require(root_configs == spec["configuration_files"], "Immutable root configuration differs")
    owned_sources = {m.replace(".", "/") + ".lean": digest(tree.blob(m.replace(".", "/") + ".lean"))
                     for m in targets}
    require(owned_sources == spec["files"] == candidate["owned_source_sha256"],
            "Owned source inventory differs")
    for path, sha in {**owned_sources, **root_configs}.items():
        require(digest(read("proof-source/" + path)) == sha and
                digest(current.blob(path)) == sha and digest(read_regular(current.repo / path)) == sha,
                "Immutable/exported/current source bytes differ: " + path)
    require({n for n in archive.namelist() if n.startswith("proof-source/")} ==
            {"proof-source/" + p for p in {**owned_sources, **root_configs}},
            "Exported owned source/configuration set differs")
    prepared = jread("ci-prepare.json")
    require(prepared["schema"] == "base-conservation-ci-preparation/v1" and
            prepared["proof_source_commit"] == proof and prepared["workflow_commit"] == runtime and
            prepared["workflow_sha"] == runtime and prepared["files"] == owned_sources and
            prepared["compiler_sha256"] == COMPILER and prepared["toolchain_archive_sha256"] == ARCHIVE and
            prepared["logical_base"] == str(BASE) and prepared["logical_repo"] == str(REPO) and
            prepared["logical_lean"] == str(LEAN), "Prepared compiler/source identity differs")
    require(jread("ci-cache-pin.json") == spec["restore_marker"], "Exact restored checkpoint marker differs")
    require(spec["restore_marker"]["compiler_sha256"] == COMPILER and
            spec["restore_marker"]["original_baseline_source"] == BASELINE, "Checkpoint foundation differs")
    nodes_raw = jread("current-closure.json")
    require(set(targets) <= set(nodes_raw), "Closure omits owned targets")
    bootstrap = jread("ci-bootstrap/provenance.json")
    pins_ast = ast.parse(helper_bytes["bootstrap_external.py"])
    pins = next(ast.literal_eval(n.value) for n in pins_ast.body
                if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)
                and n.targets[0].id == "PINS")
    packages = unique_json(tree.blob("lake-manifest.json"))["packages"]
    require(len(packages) == 10 and {p["name"] for p in packages} == set(pins), "Pinned package set differs")
    for package in packages:
        name = package["name"]
        require(package["type"] == "git" and package.get("subDir") is None and
                package["rev"] == pins[name][1] and
                package["url"].rstrip("/").removesuffix(".git") == "https://github.com/" + pins[name][0],
                "Package revision or repository differs: " + name)
        identity = bootstrap["packages"][name]
        require(identity["revision"] == identity["head"] == pins[name][1] and
                identity["url"] == package["url"] and re.fullmatch(r"[0-9a-f]{40}", identity["tree"]),
                "Bootstrap package identity differs: " + name)
    require(set(bootstrap["packages"]) == set(pins) and bootstrap["status"] == "ready" and
            bootstrap["schema"] == "gexahedron.base-conservation-ci-external-bootstrap/v1" and
            bootstrap["repository"] == {"head": proof, "tree": tree.tree_sha} and
            bootstrap["root_configs"] == root_configs and
            bootstrap["compiler"]["lean_sha256"] == COMPILER and
            bootstrap["compiler"]["toolchain"] == "leanprover/lean4:v4.36.0" and
            bootstrap["all_six_external_parts"] is True and
            bootstrap["sources_and_configurations_unchanged"] is True and
            bootstrap["external_proof_build_fallback"] is False,
            "Pinned external bootstrap identity/completion differs")
    require(bootstrap["helper_sha256"] == HELPER_HASHES["bootstrap_external.py"] and
            bootstrap["builder_sha256"] == HELPER_HASHES["lean_build.py"] and
            bootstrap["target_inventory_sha256"] == digest(helper_bytes["targets.txt"]) and
            bootstrap["targets"] == sorted(targets), "Bootstrap helper or target identity differs")
    ci = bootstrap["ci"]
    require(ci["GITHUB_REPOSITORY"] == "gexahedron/unit-vector-flows-lean" and
            ci["GITHUB_RUN_ID"] == run_id and ci["GITHUB_RUN_ATTEMPT"] == attempt and
            ci["GITHUB_SHA"] == ci["GITHUB_WORKFLOW_SHA"] == runtime and
            ci["GITHUB_JOB"] == "native-local-fullness" and
            ci["GITHUB_WORKFLOW_REF"] ==
            "gexahedron/unit-vector-flows-lean/.github/workflows/native-local-fullness-validation.yml@refs/pull/31/merge",
            "Bootstrap execution producer differs")
    for command in bootstrap["commands"]:
        require(command["exit_code"] == 0 and not command.get("interrupted_or_timed_out") and
                digest(read("ci-bootstrap/" + command["log"])) == command["log_sha256"],
                "Bootstrap command failed or log differs")
    require(jread("ci-bootstrap/missing-external-parts.json") == [], "External proof cache incomplete")
    require(digest(read("ci-bootstrap/lake-config.toml")) == bootstrap["lake_config_sha256"],
            "TauCeti cache configuration differs")
    before = jread("ci-bootstrap/source-config-before.json")
    require(before == jread("ci-bootstrap/source-config-after.json") and
            all(hash_string(v) for v in before.values()), "Bootstrap source/configuration changed")
    closure_hash = digest(read("current-closure.json"))
    require(bootstrap["closure_count"] == len(nodes_raw) and bootstrap["closure_sha256"] == closure_hash and
            before[str(BUILD / "closure.json")] == before[str(BUILD / "current-closure.json")] == closure_hash and
            before[str(BUILD / "lean_build.py")] == HELPER_HASHES["lean_build.py"] and
            before[str(BUILD / "new-targets.txt")] == digest(helper_bytes["targets.txt"]),
            "Planning source/graph/helper fingerprints differ")
    allowed_roots = {REPO} | {REPO / ".lake/packages" / name for name in pins}
    nodes = {}
    for m, n in nodes_raw.items():
        require(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.]*", m), "Invalid closure module name")
        root = Path(n["root"])
        rel = Path(*m.split("."))
        require(root in allowed_roots and set(n) == {"source", "output", "root", "imports"} and
                Path(n["source"]) == root / rel.with_suffix(".lean") and
                Path(n["output"]) == root / ".lake/build/lib/lean" / rel.with_suffix(".olean") and
                isinstance(n["imports"], list) and all(isinstance(d, str) for d in n["imports"]),
                "Unexpected closure module path or shape: " + m)
        nodes[m] = {**n, "root": root, "source": Path(n["source"]), "output": Path(n["output"])}
    pure = pure_builder(helper_bytes["lean_build.py"], targets)
    project = {m for m, n in nodes.items() if n["root"] == REPO}
    external = set(nodes) - project
    source_hash = {}
    project_sources = {}
    for m, n in nodes.items():
        if m in project:
            path = str(n["source"].relative_to(REPO))
            value = tree.blob(path)
            require(pure["imports"](SourceText(value)) == n["imports"],
                    "Actual immutable project import header differs: " + m)
            sha = digest(value)
            require(digest(current.blob(path)) == sha and digest(read_regular(current.repo / path)) == sha,
                    "Current project source differs: " + m)
            project_sources[path] = sha
        else:
            sha = before[str(n["source"])]
        require(before[str(n["source"])] == sha and hash_string(sha),
                "Bootstrap/immutable source hash differs: " + m)
        source_hash[m] = sha
    logical_configs = {str(REPO / p): sha for p, sha in root_configs.items()}
    require(all(before[p] == sha for p, sha in logical_configs.items()), "Bootstrap root configuration differs")
    package_configs = {}
    for root in allowed_roots:
        package_configs[str(root)] = ({} if root == REPO else
            {str(root / name): before[str(root / name)] for name in PACKAGE_CONFIGS
             if str(root / name) in before})
    expected_snapshot_paths = {str(n["source"]) for n in nodes.values()} | set(logical_configs)
    expected_snapshot_paths |= {p for values in package_configs.values() for p in values}
    expected_snapshot_paths |= {str(BUILD / name) for name in
                               ("lean_build.py", "new-targets.txt", "closure.json", "current-closure.json")}
    require(set(before) == expected_snapshot_paths, "Bootstrap fingerprint key set differs")
    reachable = set()
    visiting = set()
    def visit(m):
        if m not in nodes:
            require(m.split(".")[0] in {"Init", "Lean", "Lake", "Std"}, "Unresolved nonbuiltin import: " + m)
            return
        require(m not in visiting, "Import cycle: " + m)
        if m in reachable:
            return
        visiting.add(m)
        for d in nodes[m]["imports"]:
            visit(d)
        visiting.remove(m)
        reachable.add(m)
    for m in targets:
        visit(m)
    require(reachable == set(nodes), "Closure contains unrelated nodes or misses an import")
    external_inventory = jread("ci-bootstrap/external-artifacts.json")
    require(set(external_inventory) == external and
            bootstrap["external_artifact_inventory_sha256"] == digest(read("ci-bootstrap/external-artifacts.json")) and
            bootstrap["external_module_count"] == len(external) and bootstrap["artifact_part_count"] == 6 * len(external),
            "External pinned inventory set/hash/count differs")
    output_hashes = {}
    for m in external:
        n = nodes[m]
        row = external_inventory[m]
        require(row["source_sha256"] == source_hash[m] and set(row["artifacts"]) == set(PARTS),
                "External source/part inventory differs: " + m)
        parts = pure["outputs"](n["output"])
        output_hashes[m] = {}
        for suffix, path in zip(PARTS, parts):
            part = row["artifacts"][suffix]
            require(part["path"] == str(path) and hash_string(part["sha256"]) and
                    type(part["bytes"]) is int and part["bytes"] >= 0, "External part identity differs")
            output_hashes[m][str(path)] = part["sha256"]
    policy_raw = read("transitive-source-replay-policy.json")
    policy = unique_json(policy_raw)
    changed = {p[:-5].replace("/", ".") for p, (_, oid) in tree.files.items()
               if p.startswith("JainFirst/") and p.endswith(".lean") and
               (p not in baseline.files or baseline.files[p][1] != oid)}
    require(policy["schema"] == "forced-transitive-source-replay-v1" and
            policy["baseline_immutable_source"] == BASELINE and
            set(policy["changed_project_sources"]) == changed and
            len(policy["changed_project_sources"]) == len(changed) and
            policy["seeds"] == sorted(changed | set(targets)), "Whole changed-source replay policy differs")
    affected_memo = {}
    def affected(m):
        if m not in nodes:
            return False
        if m not in affected_memo:
            affected_memo[m] = m in changed or m in targets or any(affected(d) for d in nodes[m]["imports"])
        return affected_memo[m]
    required_replay = {m for m in nodes if affected(m)}
    require(required_replay <= project, "Changed source unexpectedly affects external foundation")
    certificate_hash = {}
    certificate_reachable = {}
    # Encode the same finite source-node sets without retaining quadratic Python sets.
    certificate_positions = {m: i for i, m in enumerate(sorted(nodes))}
    def cert_digest(m):
        if m in certificate_hash:
            return certificate_hash[m]
        if m not in nodes:
            payload = {"builtin": m, "compiler": COMPILER}
            sources = 0
        else:
            n = nodes[m]
            pairs = [[d, cert_digest(d)] for d in n["imports"]]
            sources = 1 << certificate_positions[m]
            for d in n["imports"]:
                sources |= certificate_reachable[d]
            payload = {"module": m, "source": str(n["source"]), "source_sha256": source_hash[m],
                       "configuration": logical_configs, "packageConfiguration": package_configs[str(n["root"])],
                       "packageOptions": pure["package_options"](m, n), "compiler": COMPILER, "imports": pairs}
        certificate_reachable[m] = sources
        certificate_hash[m] = digest(canonical(payload))
        return certificate_hash[m]
    def certificate(m):
        sha = cert_digest(m)
        return {"schema": "recursive-source-dag-sha256-v1", "module": m, "sha256": sha,
                "source_modules": certificate_reachable[m].bit_count()}
    receipts = {m: jread("receipts/" + m + ".json") for m in project}
    for m, q in receipts.items():
        expected_paths = {str(p) for p in pure["outputs"](nodes[m]["output"])}
        require(q["module"] == m and type(q["exit_code"]) is int and q["exit_code"] == 0 and
                q["stable"] is True and q["all_six_artifacts"] is True and
                set(q["artifacts"]) == expected_paths and all(hash_string(h) for h in q["artifacts"].values()) and
                not q.get("verificationKind"), "Incomplete/failed/indirect project receipt: " + m)
        output_hashes[m] = q["artifacts"]
    strict_checks = []
    fresh_dependencies = 0
    retry_count = 0
    owned_part_set = set()
    for m in sorted(project):
        n, q = nodes[m], receipts[m]
        direct = {str(n["source"]): source_hash[m], **logical_configs}
        for d in n["imports"]:
            if d in nodes:
                direct[str(nodes[d]["source"])] = source_hash[d]
                direct.update(output_hashes[d])
        require(q["source_and_imports_before"] == q["source_and_imports_after"] == direct,
                "Exact source/config/direct-import artifact fingerprint differs: " + m)
        require(q["compilerDistribution"] == {"release": "v4.36.0", "lean_binary_sha256": COMPILER} and
                q["cwd"] == str(REPO) and q["packageOptions"] == [] and q["packageConfiguration"] == {} and
                type(q["warningAsError"]) is bool, "Project compiler/configuration recipe differs: " + m)
        memory = pure["receipt_memory_mib"](m, n, q)
        require(q["command"] == pure["compiler_command"](m, n, q["warningAsError"], memory),
                "Exact project compiler command differs: " + m)
        log_path = "logs/" + m + ".log"
        receipt_path = "receipts/" + m + ".json"
        require(digest(read(log_path)) == q["log_sha256"], "Compiler log differs: " + m)
        qstart, qfinish = pure["retry_ci_times"](q)
        same_run = q["ciExecution"]["GITHUB_RUN_ID"] == run_id
        if same_run:
            require(q["ciExecution"]["GITHUB_RUN_ATTEMPT"] == attempt and
                    q["ciExecution"]["GITHUB_SHA"] == q["ciExecution"]["CONSERVATION_CI_WORKFLOW_SHA"] == runtime and
                    start <= qstart <= qfinish <= finish and hash_string(q.get("environment_sha256")),
                    "Fresh invocation producer/time/environment differs: " + m)
            if m not in targets:
                fresh_dependencies += 1
        if m in required_replay:
            replay = q["sourceReplay"]
            require(replay["kind"] == "fresh-compiler" and
                    type(replay["strictInvocation"]) is bool and
                    replay["strictInvocation"] == q["warningAsError"] and
                    replay["before"] == replay["after"] == certificate(m) and
                    replay["started_unix_time"] == qstart and
                    type(replay["finished_unix_time"]) in (int, float) and
                    math.isfinite(replay["finished_unix_time"]) and
                    qfinish <= replay["finished_unix_time"],
                    "Recursive complete-source replay certificate differs: " + m)
            if same_run:
                require(replay["finished_unix_time"] <= finish,
                        "Fresh source replay finished outside the candidate interval: " + m)
        if "memoryRetry" in q:
            retry_count += 1
            first, raw, failed_log = pure["retry_embedded_failure"](m, n, q["memoryRetry"])
            for kind, data in (("receipt", raw), ("log", failed_log)):
                entry = q["memoryRetry"]["history"][kind]
                history_path = str(Path(entry["path"]).relative_to(BUILD))
                require(read(history_path) == data and digest(data) == entry["sha256"],
                        "Retained bounded memory failure history differs: " + m)
        if m in targets:
            require(same_run and q["warningAsError"] is True and m in required_replay and
                    "memoryRetry" not in q and q["sourceReplay"]["strictInvocation"] is True,
                    "Owned target was not freshly strict in this run: " + m)
            require(candidate["target_receipts"][m] == digest(read(receipt_path)),
                    "Candidate owned receipt digest differs: " + m)
            for path, sha in q["artifacts"].items():
                relative = str(Path(path).relative_to(REPO / ".lake/build/lib/lean"))
                exported = "target-artifacts/" + relative
                require(digest(read(exported)) == sha, "Owned compiled artifact differs: " + exported)
                owned_part_set.add(exported)
            strict_checks.append({"module": m, "sourceSha256": source_hash[m], "exitCode": 0,
                                  "seconds": q["seconds"], "receipt": receipt_path,
                                  "receiptSha256": digest(read(receipt_path)), "log": log_path,
                                  "logSha256": q["log_sha256"], "warningAsError": True, "sameRun": True})
    require(set(candidate["target_receipts"]) == set(targets) and len(owned_part_set) == 60 and
            {n for n in archive.namelist() if n.startswith("target-artifacts/")} == owned_part_set,
            "Owned target receipt/60-part export inventory differs")
    replay_result = candidate["source_replay_validation"]
    replay_rows = replay_result["validated"]
    require(replay_result["schema"] == "recursive-source-dag-sha256-v1" and
            replay_result["policy_sha256"] == digest(policy_raw) and
            replay_result["affected_count"] == len(required_replay) and
            len(replay_rows) == len(required_replay) and {r["module"] for r in replay_rows} == required_replay,
            "Whole affected-closure replay coverage differs")
    for row in replay_rows:
        m = row["module"]
        require(row == {"module": m, "receipt": str(BUILD / "receipts" / (m + ".json")),
                        "receipt_sha256": digest(read("receipts/" + m + ".json")),
                        "certificate": certificate(m)}, "Collector recursive replay row differs")
    status = jread("replay-status.json")
    require(status["failed"] is False and status["pending"] == 0 and status["running"] == [] and
            status["done"] == status["total"] == len(nodes) and
            status["targets"] == targets and status["strict_roots_done"] == sorted(targets) and
            status["source_replay_required"] == status["source_replay_done"] == sorted(required_replay),
            "Strict queue did not complete its exact closure")
    require(status.get("memory_retry_pending", []) == [] and status.get("memory_retry_active", []) == [],
            "Memory retry remains pending")
    for m, row in status.get("memory_retries", {}).items():
        require(row["status"] == "succeeded" and m in receipts and "memoryRetry" in receipts[m] and
                row["receipt_sha256"] == digest(read("receipts/" + m + ".json")) and
                row["log_sha256"] == receipts[m]["log_sha256"], "Memory retry ledger did not finish")
    audit_env = {"__name__": "authenticated_audit_evidence"}
    exec(compile(helper_bytes["audit_evidence.py"], "<authenticated-pure-audit>", "exec"), audit_env)
    audit_module = spec["audit_module"]
    audit_log = "logs/" + audit_module + ".log"
    audit = audit_env["validate_log"](read(audit_log).decode(), spec)
    require(audit == jread("audit-summary.json") == candidate["actual_origin_audit"] and
            digest(read("audit-summary.json")) == candidate["audit_summary_sha256"] and
            audit["required_public"] == 28 and audit["required_theorems"] == 25 and
            audit["required_definitions"] == 3 and audit["required_inductives"] == 0 and
            len(audit["origins"]) == 9, "Actual-origin recursive axiom/public-head audit differs")
    required_heads = {name: {"module": module, "kind": kind}
                      for module, heads in spec["required_heads"].items() for name, kind in heads.items()}
    counts = {
        "ownedStrictFresh": 10, "ownedArtifactPartsRehashed": 60, "auditOrigins": 9,
        "auditedRequiredPublicHeads": 28, "auditedRequiredTheorems": 25, "auditedRequiredDefinitions": 3,
        "auditedOriginatingDeclarations": audit["declarations"], "auditedPrivateDeclarations": audit["private"],
        "projectClosureModules": len(project), "projectReceiptsValidated": len(project),
        "projectSourceHeadersVerified": len(project), "recursiveReplayCertificates": len(required_replay),
        "changedReachableProjectSources": len(changed & project),
        "freshProjectDependencies": fresh_dependencies,
        "reusedProjectDependencies": len(project) - len(targets) - fresh_dependencies,
        "externalPinnedFoundationModules": len(external), "externalPinnedFoundationArtifactParts": 6 * len(external),
        "manifestFiles": len(manifest["files"]), "boundedMemoryRetriesValidated": retry_count,
    }
    for path, sha in {**project_sources, **root_configs}.items():
        require(digest(read_regular(current.repo / path)) == sha, "Current source changed during review: " + path)
    require(tree.git("rev-parse", "HEAD").decode().strip() == current_head, "Current Git HEAD changed during review")
    for reader in (tree, current, baseline):
        reader.close()
    result = {
        "schema": "jain-first.native-local-fullness-hosted-independent-acceptance.v1",
        "status": "PASS", "proofSourceCommit": proof, "reviewedCurrentHead": current_head,
        "sourceHashes": owned_sources, "projectSourceSha256": project_sources, "rootConfigSha256": root_configs,
        "strictChecks": strict_checks,
        "audit": {"summary": audit, "requiredPublicHeads": required_heads,
                  "log": audit_log, "logSha256": digest(read(audit_log))},
        "validationCounts": counts, "helperHashes": helper_hashes,
        "sourceReplayBaseline": BASELINE, "sourceReplayModules": sorted(required_replay),
        "candidateSha256": digest(read("native-local-fullness-acceptance-candidate.json")),
        "manifestSha256": digest(read("manifest.json")),
        "validationScope": {
            "owned": "All ten owned targets compiled freshly and strictly in this provider-authenticated run; all sixty exported output parts rehashed.",
            "projectDependencies": "Every reachable project source/header rechecked against immutable Git and current bytes; every inherited receipt/log/configuration/compiler recipe/direct-import artifact fingerprint recursively reconciled; all changed-source descendants require exact full-source DAG certificates.",
            "inheritedBinaryLimit": "Non-owned project binaries are not exported or independently rehashed locally. Their recorded artifact hashes are reconciled throughout the dependency DAG; their original compilation remains an inherited proof foundation.",
            "externalFoundation": "Official exact-revision Mathlib/TauCeti dependency caches, authenticated bootstrap inventory and source/configuration hashes. External proof kernels are not independently replayed by this checker.",
            "axioms": "Every actual-origin declaration, including private/generated declarations, checked recursively for only Classical.choice, Quot.sound, and propext.",
        },
        "recovery": {"predecessorAcceptorSha256": PREDECESSOR,
                     "predecessorBytesRecovered": False,
                     "reason": "Executor restart erased /tmp; this explicitly reconstructed implementation requires fresh independent source review.",
                     "authenticatedHelpersRecoveredFromGit": args.expected_helper_commit},
    }
    return result, owned_part_set | {"helpers/" + n for n in helper_bytes} | {
        "proof-source/" + p for p in {**owned_sources, **root_configs}} | {
        "manifest.json", "native-local-fullness-acceptance-candidate.json", "audit-summary.json",
        "ci-prepare.json", "ci-cache-pin.json", "transitive-source-replay-policy.json", "replay-status.json"
    } | {"logs/" + m + ".log" for m in targets} | {"receipts/" + m + ".json" for m in targets}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("artifact-zip", "artifact-metadata", "run-metadata", "workflow-commit-metadata",
                 "expected-helper-commit", "expected-run-id", "expected-artifact-id", "helper-root",
                 "proof-repo", "artifact-directory", "output", "expected-acceptor-sha256",
                 "expected-provider-helper-sha256"):
        parser.add_argument("--" + name, required=True)
    parser.add_argument("--baseline-repo")
    parser.add_argument("--pull-request", type=int, default=31)
    args = parser.parse_args()
    require(args.pull_request == 31, "Only the reviewed validation PR is allowed")
    output = Path(args.output)
    destination = Path(args.artifact_directory)
    require(not output.exists() and not output.is_symlink() and
            not destination.exists() and not destination.is_symlink(), "Refuse existing acceptance output")
    self_path = Path(__file__).resolve()
    self_bytes = read_regular(self_path)
    provider_helper = self_path.with_name("recovery_provider_archive.py")
    provider_bytes = read_regular(provider_helper)
    require(digest(self_bytes) == args.expected_acceptor_sha256 and
            digest(provider_bytes) == args.expected_provider_helper_sha256,
            "Verifier bytes differ from explicitly reviewed hashes")
    # Execute the checked source bytes directly; an old .pyc cannot substitute.
    helper_spec = importlib.util.spec_from_file_location("reviewed_recovery_provider", provider_helper)
    helper_module = importlib.util.module_from_spec(helper_spec)
    sys.modules[helper_spec.name] = helper_module
    exec(compile(provider_bytes, str(provider_helper), "exec"), helper_module.__dict__)
    provider = helper_module.authenticate(args)
    with zipfile.ZipFile(args.artifact_zip) as archive:
        helper_module.assert_open_archive_identity(archive, provider)
        result, selected = validate_contents(args, archive, provider)
        helper_module.assert_archive_unchanged(args, provider)
        helper_module.assert_open_archive_identity(archive, provider)
        require(read_regular(self_path) == self_bytes and read_regular(provider_helper) == provider_bytes,
                "Reviewed verifier source changed during validation")
        result.update(provider)
        result["acceptorSha256"] = digest(self_bytes)
        result["providerArchiveHelperSha256"] = digest(provider_bytes)
        result["recovery"]["newAcceptorSha256"] = result["acceptorSha256"]
        result["recovery"]["newProviderHelperSha256"] = result["providerArchiveHelperSha256"]
        destination.mkdir(parents=True)
        for name in sorted(selected):
            path = destination / name
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as stream:
                stream.write(archive.read(name))
        output.parent.mkdir(parents=True, exist_ok=True)
        with output.open("x") as stream:
            json.dump(result, stream, indent=2, sort_keys=True)
            stream.write("\n")
    print(json.dumps({"status": result["status"], "proofSourceCommit": result["proofSourceCommit"],
                      "runId": result["runId"], "validationCounts": result["validationCounts"],
                      "report": str(output), "acceptorSha256": result["acceptorSha256"]}, indent=2))


if __name__ == "__main__":
    main()
