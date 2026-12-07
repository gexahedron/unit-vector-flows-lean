#!/usr/bin/env python3
"""Independent, read-only archive validation. Never executes a builder entrypoint.

Selected reviewed pure header, recipe and audit functions are extracted by AST.
Their enclosing modules are never imported and no compiler entrypoint is run.
The pin file is separately reviewable. An incomplete or failed run cannot pass.
Only successful complete validation writes acceptance reports. Downloaded evidence
and extraction remain unaccepted inputs. Official external binary caches are an
explicit inherited foundation, not a claim of independent kernel replay.
"""
import argparse, ast, base64, datetime, functools, hashlib, io, json, math, os
import pathlib, re, stat, subprocess, sys, urllib.error, urllib.parse, urllib.request, zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
REPOSITORY_ID = 1477884363
BASELINE = "1cabafaff1e8a0c9833e419511dd08a774218a27"
BINARY_SHA = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
ARCHIVE_SHA = "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb"
LOGICAL_BASE = pathlib.Path("/workspace/scratch/33b22a72589c")
LOGICAL_REPO = LOGICAL_BASE / "unit-vector-flows-lean"
LOGICAL_TOOLCHAIN = pathlib.Path("/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux")
CONFIG_NAMES = ("lean-toolchain", "lake-manifest.json", "lakefile.toml", "lakefile.lean")
PARTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig")
HEX64 = re.compile(r"[0-9a-f]{64}")
MODULE = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*")
PINS = {
    "TauCeti": ("TauCetiProject/TauCeti", "aa3cfad1274c06cff25f2b58848498b3c3f68d0f"),
    "mathlib": ("leanprover-community/mathlib4", "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"),
    "plausible": ("leanprover-community/plausible", "054b228ce0ac61d767c6e71ba73a24728f191b72"),
    "LeanSearchClient": ("leanprover-community/LeanSearchClient", "4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9"),
    "importGraph": ("leanprover-community/import-graph", "8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0"),
    "proofwidgets": ("leanprover-community/ProofWidgets4", "2f0f3520daeac2d9310ff25b7a877a0e5cdaa203"),
    "aesop": ("leanprover-community/aesop", "66ff77cf0c4c898799e4b94d14db55f7a02d0c5a"),
    "Qq": ("leanprover-community/quote4", "ff055a2fcc835935e0ae607339b455a5f5896b4b"),
    "batteries": ("leanprover-community/batteries", "b4b25a3886a16daacaf6615c2eea7170a6e8f458"),
    "Cli": ("leanprover/lean4-cli", "50810f72af7618bee62fe9800dc26e806c188703"),
}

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
        raise ValueError("Nonfinite JSON value: " + value)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=invalid)

def read_json(path):
    return unique_json(pathlib.Path(path).read_bytes())

def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()

def sha_file(path):
    path = pathlib.Path(path)
    require(path.is_file() and not path.is_symlink(), "Expected regular file: " + str(path))
    before = path.stat()
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    after = path.stat()
    require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns) ==
            (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns),
            "File changed while hashing: " + str(path))
    return h.hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

def finite_time(value):
    return type(value) in (int, float) and math.isfinite(value)

def iso_time(value):
    return datetime.datetime.fromisoformat(value.replace("Z", "+00:00")).timestamp()

def canonical_relative(name):
    require(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
            "Unsafe archive path")
    path = pathlib.PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts and str(path) == name,
            "Noncanonical or escaping path: " + name)
    return path

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

class Provider:
    def __init__(self, token):
        require(isinstance(token, str) and bool(token), "Read-only provider token is required")
        self.token = token
        self.records = {}
    def request(self, suffix):
        require(suffix.startswith("/") and "?" not in suffix.split("?")[0],
                "Invalid provider suffix")
        url = "https://api.github.com/repos/" + REPOSITORY + suffix
        request = urllib.request.Request(url, headers={
            "Accept": "application/vnd.github+json",
            "Authorization": "Bearer " + self.token,
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "independent-coherent-collar-review"})
        return urllib.request.build_opener(NoRedirect).open(request, timeout=120)
    def get(self, suffix):
        with self.request(suffix) as response:
            require(response.status == 200, "Provider response status differs")
            raw = response.read()
        result = unique_json(raw)
        self.records[suffix] = result
        return result
    def download(self, suffix, destination, expected_size, expected_digest):
        try:
            response = self.request(suffix)
        except urllib.error.HTTPError as error:
            require(error.code in (301, 302, 303, 307, 308), "Artifact redirect rejected")
            location = error.headers.get("Location", "")
            parsed = urllib.parse.urlparse(location)
            require(parsed.scheme == "https" and parsed.hostname and not parsed.username and
                    not parsed.password and not parsed.fragment, "Unsafe artifact redirect")
            # No Authorization or other API credentials cross the host boundary.
            response = urllib.request.build_opener(NoRedirect).open(
                urllib.request.Request(location, headers={"User-Agent": "independent-coherent-collar-review"}),
                timeout=120)
        require(response.status == 200, "Artifact download status differs")
        h = hashlib.sha256()
        total = 0
        with response, pathlib.Path(destination).open("xb") as output:
            while True:
                block = response.read(1024 * 1024)
                if not block:
                    break
                total += len(block)
                require(total <= expected_size, "Artifact exceeds provider byte count")
                h.update(block)
                output.write(block)
        require(total == expected_size and "sha256:" + h.hexdigest() == expected_digest,
                "Artifact transport size/digest mismatch")
        return h.hexdigest()

def git_command(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], stderr=subprocess.PIPE)

def git_inventory(root, revision):
    require(re.fullmatch(r"[0-9a-f]{40}", revision), "Unpinned Git revision")
    commit = git_command(root, "cat-file", "commit", revision)
    require(hashlib.sha1(b"commit " + str(len(commit)).encode() + b"\0" + commit).hexdigest() == revision,
            "Git commit object differs from its immutable identity")
    rows = git_command(root, "ls-tree", "-rz", "--full-tree", revision)
    result = {}
    for raw in rows.split(b"\0"):
        if not raw:
            continue
        header, path = raw.split(b"\t", 1)
        mode, kind, oid = header.decode().split()
        name = path.decode("utf-8")
        canonical_relative(name)
        require(name not in result, "Duplicate Git tree path")
        if kind == "blob":
            result[name] = {"mode": mode, "blob": oid}
    return result

def authenticate_file(root, inventory, relative):
    canonical_relative(relative)
    row = inventory.get(relative)
    require(row is not None and row["mode"] in ("100644", "100755"),
            "Source is missing or not a regular Git blob: " + relative)
    path = root / relative
    require(path.is_file() and not path.is_symlink(), "Source is not a regular local file")
    data = path.read_bytes()
    require(git_blob(data) == row["blob"], "Source bytes differ from pinned Git blob: " + relative)
    return {"github_blob_sha": row["blob"], "sha256": sha_bytes(data), "bytes": len(data)}

def extract_archive(archive, destination):
    require(not destination.exists(), "Extraction directory must be new")
    with zipfile.ZipFile(archive) as z:
        seen = set()
        total = 0
        for item in z.infolist():
            name = item.filename
            canonical_relative(name.rstrip("/") if item.is_dir() else name)
            require(name not in seen and not item.flag_bits & 1, "Duplicate or encrypted ZIP entry")
            seen.add(name)
            mode = (item.external_attr >> 16) & 0xFFFF
            require(not stat.S_ISLNK(mode) and
                    (stat.S_IFMT(mode) in (0, stat.S_IFREG, stat.S_IFDIR)),
                    "Unsafe ZIP member type")
            total += item.file_size
            require(total <= 8_000_000_000 and len(seen) <= 100_000, "Archive extraction bound exceeded")
        destination.mkdir(parents=True)
        for item in z.infolist():
            out = destination / item.filename
            if item.is_dir():
                out.mkdir(parents=True, exist_ok=True)
            else:
                out.parent.mkdir(parents=True, exist_ok=True)
                with z.open(item) as source, out.open("xb") as output:
                    while True:
                        block = source.read(1024 * 1024)
                        if not block:
                            break
                        output.write(block)

def pure_functions(source, names, environment):
    tree = ast.parse(source)
    chosen = [node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name in names]
    require({node.name for node in chosen} == set(names) and len(chosen) == len(names),
            "Expected reviewed pure functions are missing or duplicated")
    for node in chosen:
        require(not node.decorator_list, "Unexpected pure-function decorator")
        require(not any(isinstance(n, (ast.Import, ast.ImportFrom, ast.Global, ast.Nonlocal))
                        for n in ast.walk(node)), "Unexpected pure-function side effect")
    exec(compile(ast.Module(body=chosen, type_ignores=[]), "<reviewed-pure-functions>", "exec"),
         environment)
    return environment

def validate_pin(pin):
    require(pin["schema"] == "coherent-broken-collar-independent-review-pin/v2", "Pin schema differs")
    for key in ("source_commit", "helper_commit"):
        require(re.fullmatch(r"[0-9a-f]{40}", pin[key]), "Full immutable pin required")
    require(pin["pr_number"] == 42 and
            pin["head_branch"] == "codex/coherent-broken-collar-verification-20261206-6f8b",
            "Wrong owned verification PR")
    for key, count in (("expected_roots", 8), ("expected_origins", 7), ("expected_public", 52),
                       ("expected_theorems", 38), ("expected_definitions", 10), ("expected_inductives", 4)):
        require(pin[key] == count, "Changed audited contract count: " + key)
    require(len(pin["helper_blobs"]) == 13 and HEX64.fullmatch(pin["spec_sha256"]),
            "Incomplete helper or source specification pin")

def validate_provider(provider, pin):
    run_id = pin["run_id"]
    run = provider.get("/actions/runs/" + str(run_id))
    require(run["id"] == run_id and run["run_attempt"] == pin["run_attempt"] and
            run["repository"]["id"] == REPOSITORY_ID and run["repository"]["full_name"] == REPOSITORY and
            run["head_repository"]["id"] == REPOSITORY_ID and
            run["head_sha"] == pin["helper_commit"] and run["head_branch"] == pin["head_branch"] and
            run["event"] == "pull_request" and
            run["path"] == ".github/workflows/coherent-broken-collar-validation.yml",
            "Provider run identity differs")
    prs = [p for p in run["pull_requests"] if p["number"] == pin["pr_number"]]
    # PR summaries follow the current PR head; immutable heads are bound by
    # run.head_sha, job.head_sha, artifact identity and the executed workflow.
    require(len(prs) == 1 and prs[0]["head"]["ref"] == pin["head_branch"] and
            prs[0]["base"]["ref"] == "main" and
            prs[0]["head"]["repo"]["id"] == REPOSITORY_ID and
            prs[0]["base"]["repo"]["id"] == REPOSITORY_ID,
            "Provider PR binding differs")
    require(run["status"] == "completed" and run["conclusion"] == "success",
            "No acceptance: provider run is not successful and complete")
    jobs = provider.get("/actions/runs/" + str(run_id) + "/attempts/" + str(pin["run_attempt"]) + "/jobs?per_page=100")
    require(jobs["total_count"] == len(jobs["jobs"]), "Truncated provider job list")
    matches = [j for j in jobs["jobs"] if j["id"] == pin["job_id"]]
    require(len(matches) == 1, "Exact provider job is absent")
    job = matches[0]
    require(job["run_id"] == run_id and job["run_attempt"] == pin["run_attempt"] and
            job["head_sha"] == pin["helper_commit"] and job["status"] == "completed" and
            job["conclusion"] == "success", "Provider job/run/attempt/completion differs")
    strict = [s for s in job["steps"] if s["name"] == "Check every exact owned target freshly and strictly"]
    require(len(strict) == 1 and strict[0]["status"] == "completed" and
            strict[0]["conclusion"] == "success", "Strict step did not complete successfully")
    for name in ("Preserve exact compiler evidence and candidate artifacts",
                 "Upload this job's independent review candidate"):
        matches = [s for s in job["steps"] if s["name"] == name]
        require(len(matches) == 1 and matches[0]["conclusion"] == "success", "Evidence step failed")
    artifacts = provider.get("/actions/runs/" + str(run_id) + "/artifacts?per_page=100")
    require(artifacts["total_count"] == len(artifacts["artifacts"]), "Truncated artifact list")
    name = "coherent-broken-collar-evidence-" + str(run_id) + "-" + str(pin["run_attempt"])
    selected = [a for a in artifacts["artifacts"] if a["name"] == name]
    require(len(selected) == 1, "Exact evidence artifact missing or duplicated")
    artifact = selected[0]
    arun = artifact["workflow_run"]
    require(not artifact["expired"] and arun["id"] == run_id and
            arun["repository_id"] == REPOSITORY_ID and arun["head_repository_id"] == REPOSITORY_ID and
            arun["head_sha"] == pin["helper_commit"] and arun["head_branch"] == pin["head_branch"] and
            re.fullmatch(r"sha256:[0-9a-f]{64}", artifact["digest"]) and
            0 < artifact["size_in_bytes"] <= 2_000_000_000,
            "Artifact provider identity, expiration or digest differs")
    require(iso_time(job["started_at"]) <= iso_time(artifact["created_at"]) <= iso_time(job["completed_at"]) + 2,
            "Artifact was not published during the selected job")
    return run, job, strict[0], artifact

def validate_evidence(provider, pin, run, job, strict, artifact, root, project, packages, toolchain, provider_log):
    manifest_path = root / "manifest.json"
    manifest = read_json(manifest_path)
    require(manifest["schema"] == "coherent-broken-collar-evidence/v1" and
            manifest["source_commit"] == pin["source_commit"] and manifest["compiler_sha256"] == BINARY_SHA and
            manifest["run_id"] == str(pin["run_id"]) and manifest["run_attempt"] == str(pin["run_attempt"]) and
            manifest["candidate_complete"] is True, "Evidence manifest is not a complete exact candidate")
    actual = {str(p.relative_to(root)) for p in root.rglob("*") if p.is_file()}
    require(actual == set(manifest["files"]) | {"manifest.json"}, "ZIP inventory is not exact")
    for name, row in manifest["files"].items():
        canonical_relative(name)
        p = root / name
        require(set(row) == {"bytes", "sha256"} and p.stat().st_size == row["bytes"] and
                sha_file(p) == row["sha256"], "Manifest member mismatch: " + name)
    require({n for n in actual if n.startswith("helpers/")} == set(pin["helper_blobs"]),
            "Unexpected or missing helper bytes")
    for name, expected_blob in pin["helper_blobs"].items():
        require(git_blob((root / name).read_bytes()) == expected_blob,
                "Archive helper differs from reviewed exact blob: " + name)
    spec_path = root / "helpers/expected-sources.json"
    require(sha_file(spec_path) == pin["spec_sha256"], "Specification digest differs")
    spec = read_json(spec_path)
    targets = spec["targets"]
    require(spec["source_commit"] == pin["source_commit"] and
            len(targets) == len(set(targets)) == pin["expected_roots"] and
            len(spec["required_heads"]) == pin["expected_origins"] and
            set(spec["files"]) == {m.replace(".", "/") + ".lean" for m in targets} and
            (root / "helpers/targets.txt").read_text().split() == targets,
            "Target/source inventory differs")
    required_kinds = [kind for heads in spec["required_heads"].values() for kind in heads.values()]
    require(len(required_kinds) == pin["expected_public"] and
            required_kinds.count("theorem") == pin["expected_theorems"] and
            required_kinds.count("definition") == pin["expected_definitions"] and
            required_kinds.count("inductive") == pin["expected_inductives"],
            "Public-head kind inventory differs")
    require(set(spec["configuration_files"]) == set(CONFIG_NAMES[:3]), "Root config inventory differs")
    require(spec["audit_module"] == "JainFirst.Pairwise.NativeCoherentBrokenCollarAudit" and
            spec["audit_module"] in targets, "Wrong exhaustive audit root")
    require(spec["restore_mode"] == "cache" and
            read_json(root / "ci-cache-pin.json") == spec["restore_marker"],
            "Exact owned checkpoint marker differs")
    marker = spec["restore_marker"]
    require(marker["schema"] == "coherent-broken-collar-exact-source-cache/v1" and
            marker["original_baseline_source"] == BASELINE and marker["compiler_sha256"] == BINARY_SHA and
            spec["restore_cache_key"] ==
            "coherent-broken-collar-v1-linux-x64-6f8b-run-" + marker["run_id"] + "-attempt-" + marker["run_attempt"],
            "Restored checkpoint marker/key identity differs")

    # Authenticate all project source bytes, not only the eight exported roots.
    require(git_command(project, "rev-parse", "HEAD").decode().strip() == pin["source_commit"],
            "Proof input checkout is not the immutable pin")
    project_tree = git_inventory(project, pin["source_commit"])
    baseline_tree = git_inventory(project, BASELINE)
    logical_roots = [LOGICAL_REPO]
    physical_roots = {LOGICAL_REPO: project}
    trees = {LOGICAL_REPO: project_tree}
    package_identity = {}
    manifest_config = read_json(project / "lake-manifest.json")
    entries = manifest_config["packages"]
    require(len(entries) == 10 and {e["name"] for e in entries} == set(PINS), "Dependency pin inventory differs")
    for entry in entries:
        name = entry["name"]
        repo_name, revision = PINS[name]
        require(entry["type"] == "git" and entry.get("subDir") is None and entry["rev"] == revision and
                entry["url"].rstrip("/").removesuffix(".git") == "https://github.com/" + repo_name,
                "Unreviewed dependency revision or source")
        physical = packages / name
        logical = LOGICAL_REPO / ".lake/packages" / name
        require(git_command(physical, "rev-parse", "HEAD").decode().strip() == revision,
                "External source checkout does not have exact pinned HEAD")
        identity = git_command(physical, "rev-parse", "HEAD^{tree}").decode().strip()
        package_identity[name] = {"head": revision, "tree": identity}
        logical_roots.append(logical)
        physical_roots[logical] = physical
        trees[logical] = git_inventory(physical, revision)
    require(sha_file(toolchain / "bin/lean") == BINARY_SHA, "Builtin foundation compiler differs")
    require((toolchain / "src/lean").is_dir() and (toolchain / "lib/lean").is_dir(),
            "Exact official compiler source and binary foundation are required")

    authenticated = {}
    configs = {}
    package_configs = {}
    def authenticate(logical_root, relative):
        key = str(logical_root / relative)
        if key not in authenticated:
            authenticated[key] = authenticate_file(physical_roots[logical_root], trees[logical_root], relative)
        return authenticated[key]
    for logical in logical_roots:
        values = {}
        for name in CONFIG_NAMES:
            if name in trees[logical]:
                row = authenticate(logical, name)
                values[str(logical / name)] = row["sha256"]
        package_configs[str(logical)] = {} if logical == LOGICAL_REPO else values
        if logical == LOGICAL_REPO:
            require(set(values) == {str(logical / n) for n in CONFIG_NAMES[:3]}, "Root configs changed")
            configs = values
    for name, digest in {**spec["files"], **spec["configuration_files"]}.items():
        require(sha_file(root / "proof-source" / name) == digest and
                authenticate(LOGICAL_REPO, name)["sha256"] == digest and
                (root / "proof-source" / name).read_bytes() == (project / name).read_bytes(),
                "Exported source/config does not match pinned checkout: " + name)

    builder_text = (root / "helpers/lean_build.py").read_text()
    env = {"__builtins__": __builtins__, "pathlib": pathlib, "hashlib": hashlib, "json": json,
           "re": re, "math": math, "base64": base64, "REPO": LOGICAL_REPO,
           "LEAN": LOGICAL_TOOLCHAIN / "bin/lean", "RECEIPTS": LOGICAL_BASE / "build/receipts",
           "COMPILER_SHA": BINARY_SHA, "OWNED_STRICT_MODULES": set(targets)}
    static_names = {"MEMORY_RETRY_SCHEMA", "MEMORY_RETRY_MIB", "MEMORY_RETRY_AVAILABLE_MIB",
                    "MEMORY_FAILURE_LOG", "MAX_RETRY_RECEIPT_BYTES", "MAX_RETRY_LOG_BYTES"}
    for assignment in ast.parse(builder_text).body:
        if isinstance(assignment, ast.Assign) and len(assignment.targets) == 1 and isinstance(assignment.targets[0], ast.Name):
            name = assignment.targets[0].id
            if name in static_names:
                if name == "MAX_RETRY_RECEIPT_BYTES":
                    expected_expression = ast.parse("4*1024*1024", mode="eval").body
                    require(ast.dump(assignment.value) == ast.dump(expected_expression),
                            "Changed maximum retry-receipt bound expression")
                    env[name] = 4 * 1024 * 1024
                else:
                    env[name] = ast.literal_eval(assignment.value)
            if name == "INHERITED_PR31_STRICT_MODULES":
                require(isinstance(assignment.value, ast.Call) and
                        isinstance(assignment.value.func, ast.Name) and assignment.value.func.id == "frozenset" and
                        len(assignment.value.args) == 1, "Changed inherited memory recipe assignment")
                env[name] = frozenset(ast.literal_eval(assignment.value.args[0]))
    require(static_names <= set(env) and len(env["INHERITED_PR31_STRICT_MODULES"]) == 10,
            "Incomplete bounded-memory recipe")
    env["package_configuration"] = lambda node: package_configs[str(node["root"])]
    pure_functions(builder_text, {"module_memory_mib", "package_options", "retry_require", "retry_json",
        "compiler_command", "retry_ci_times", "validate_memory_failure", "retry_embedded_failure",
        "receipt_memory_mib", "strip_comments", "imports"}, env)

    closure = read_json(root / "current-closure.json")
    require(isinstance(closure, dict) and closure and all(MODULE.fullmatch(m) for m in closure),
            "Malformed source graph")
    nodes = {}
    actual_paths = {}
    visiting = set()
    builtins = set()
    def locate(module):
        require(MODULE.fullmatch(module), "Malformed module import")
        relative = module.replace(".", "/") + ".lean"
        for logical in logical_roots:
            if relative in trees[logical]:
                return logical, relative
        output = toolchain / "lib/lean" / (module.replace(".", "/") + ".olean")
        require(output.is_file() and not output.is_symlink(),
                "Unresolved import is not in the exact builtin foundation: " + module)
        builtins.add(module)
        return None, None
    def visit(module):
        if module in nodes:
            return
        require(module not in visiting, "Source graph cycle")
        logical, relative = locate(module)
        if logical is None:
            return
        visiting.add(module)
        actual = physical_roots[logical] / relative
        auth = authenticate(logical, relative)
        dependencies = env["imports"](actual)
        node = {"source": str(logical / relative),
                "output": str(logical / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")),
                "root": str(logical), "imports": dependencies}
        require(closure.get(module) == node, "Compiler source graph/header differs: " + module)
        nodes[module] = node
        actual_paths[module] = actual
        for child in dependencies:
            require(child not in visiting, "Source import cycle")
            visit(child)
        visiting.remove(module)
    for module in targets:
        visit(module)
    require(set(nodes) == set(closure), "Recorded graph has extraneous or missing modules")
    project_modules = {m for m, n in nodes.items() if n["root"] == str(LOGICAL_REPO)}
    external_modules = set(nodes) - project_modules
    require(len(project_modules) == pin["expected_project_sources"] and
            len(external_modules) == pin["expected_external_sources"],
            "Complete source-closure count differs from independently reviewed pin")
    require(all(m.startswith("JainFirst.") or m == "JainFirst" for m in project_modules),
            "Unexpected project namespace")
    changed = sorted(name[:-5].replace("/", ".") for name, row in project_tree.items()
                     if name.startswith("JainFirst/") and name.endswith(".lean") and
                     baseline_tree.get(name, {}).get("blob") != row["blob"])
    policy_path = root / "transitive-source-replay-policy.json"
    policy = read_json(policy_path)
    require(policy["schema"] == "forced-transitive-source-replay-v1" and
            policy["baseline_immutable_source"] == BASELINE and
            len(policy["changed_project_sources"]) == len(changed) and
            set(policy["changed_project_sources"]) == set(changed) and
            policy["seeds"] == sorted(set(changed) | set(targets)),
            "Changed-source replay policy differs from full immutable Git trees")
    seeds = set(policy["seeds"])
    @functools.lru_cache(None)
    def affected(module):
        return module in nodes and (module in seeds or any(affected(d) for d in nodes[module]["imports"]))
    affected_modules = {m for m in nodes if affected(m)}
    require(affected_modules <= project_modules, "Changed project source unexpectedly affects external foundation")

    preparation = read_json(root / "ci-prepare.json")
    candidate = read_json(root / "coherent-broken-collar-acceptance-candidate.json")
    require(candidate["schema"] == "coherent-broken-collar-hosted-candidate/v1" and
            candidate["status"] == "strict-checks-complete-independent-review-required" and
            candidate["proof_source_commit"] == pin["source_commit"] and candidate["compiler_sha256"] == BINARY_SHA and
            candidate["run_id"] == str(pin["run_id"]) and candidate["run_attempt"] == str(pin["run_attempt"]) and
            candidate["targets"] == targets and candidate["owned_source_sha256"] == spec["files"],
            "Acceptance candidate identity differs")
    require(preparation["schema"] == "base-conservation-ci-preparation/v1" and
            preparation["proof_source_commit"] == pin["source_commit"] and preparation["files"] == spec["files"] and
            preparation["toolchain_archive_sha256"] == ARCHIVE_SHA and preparation["compiler_sha256"] == BINARY_SHA and
            preparation["logical_base"] == str(LOGICAL_BASE) and preparation["logical_repo"] == str(LOGICAL_REPO) and
            preparation["logical_lean"] == str(LOGICAL_TOOLCHAIN / "bin/lean"),
            "Preparation source/compiler/logical identity differs")
    workflow_commit = candidate["workflow_commit"]
    require(re.fullmatch(r"[0-9a-f]{40}", workflow_commit) and
            preparation["workflow_commit"] == workflow_commit and
            preparation["workflow_sha"] == workflow_commit and candidate["workflow_sha"] in (None, workflow_commit),
            "Runtime workflow identities disagree")
    merge = provider.get("/git/commits/" + workflow_commit)
    require(merge["sha"] == workflow_commit and
            (workflow_commit == pin["helper_commit"] or
             len(merge["parents"]) == 2 and merge["parents"][1]["sha"] == pin["helper_commit"]),
            "Runtime workflow commit is not the provider-authenticated validation head or PR merge")
    observed_workflows = set(re.findall(r"\bCONSERVATION_CI_WORKFLOW_SHA:\s*([0-9a-f]{40})", provider_log.decode("utf-8")))
    require(observed_workflows == {workflow_commit}, "Authenticated provider job log does not bind runtime workflow SHA")
    require(provider_blob_at(provider, merge["tree"]["sha"], ".github/workflows/coherent-broken-collar-validation.yml") ==
            pin["helper_blobs"]["helpers/workflow.yml"], "Executed merge workflow differs from reviewed workflow")
    start, finish = candidate["started_unix"], candidate["finished_unix"]
    strict_start, strict_finish = iso_time(strict["started_at"]), iso_time(strict["completed_at"])
    require(finite_time(start) and finite_time(finish) and
            strict_start - 2 <= start <= finish <= strict_finish + 2,
            "Candidate time window differs from provider strict step")

    # Official external binaries remain a declared foundation. Their recorded
    # source identities and six-part inventories are checked independently.
    bootstrap = read_json(root / "ci-bootstrap/provenance.json")
    external_path = root / "ci-bootstrap/external-artifacts.json"
    external = read_json(external_path)
    before = read_json(root / "ci-bootstrap/source-config-before.json")
    after = read_json(root / "ci-bootstrap/source-config-after.json")
    require(bootstrap["schema"] == "gexahedron.base-conservation-ci-external-bootstrap/v1" and
            bootstrap["status"] == "ready" and bootstrap["external_proof_build_fallback"] is False and
            bootstrap["all_six_external_parts"] is True and bootstrap["sources_and_configurations_unchanged"] is True and
            bootstrap["external_module_count"] == len(external_modules) and
            bootstrap["artifact_part_count"] == 6 * len(external_modules) and
            bootstrap["external_artifact_inventory_sha256"] == sha_file(external_path),
            "External foundation bootstrap is incomplete or differs")
    require(bootstrap["repository"] == {
                "head": pin["source_commit"],
                "tree": git_command(project, "rev-parse", pin["source_commit"] + "^{tree}").decode().strip()} and
            bootstrap["compiler"]["toolchain"] == "leanprover/lean4:v4.36.0" and
            bootstrap["compiler"]["lean_sha256"] == BINARY_SHA and
            bootstrap["compiler"]["lake_sha256"] == sha_file(toolchain / "bin/lake") and
            bootstrap["root_configs"] == spec["configuration_files"],
            "External source/compiler root identity differs")
    ci = bootstrap["ci"]
    require(ci["GITHUB_REPOSITORY"] == REPOSITORY and ci["GITHUB_SHA"] == workflow_commit and
            ci["GITHUB_RUN_ID"] == str(pin["run_id"]) and ci["GITHUB_RUN_ATTEMPT"] == str(pin["run_attempt"]),
            "External bootstrap producer differs")
    require(ci.get("GITHUB_WORKFLOW_SHA") in (None, workflow_commit),
            "External bootstrap workflow SHA differs")
    require(bootstrap["helper_sha256"] == sha_file(root / "helpers/bootstrap_external.py") and
            bootstrap["builder_sha256"] == sha_file(root / "helpers/lean_build.py") and
            bootstrap["target_inventory_sha256"] == sha_file(root / "helpers/targets.txt") and
            bootstrap["targets"] == sorted(targets) and bootstrap["closure_count"] == len(nodes) and
            bootstrap["closure_sha256"] == sha_file(root / "current-closure.json"),
            "Bootstrap helper or graph identity differs")
    require(set(bootstrap["packages"]) == set(PINS), "Bootstrap package inventory differs")
    for name, row in bootstrap["packages"].items():
        repo_name, revision = PINS[name]
        require(row["head"] == row["revision"] == revision and row["tree"] == package_identity[name]["tree"] and
                row["url"].rstrip("/").removesuffix(".git") == "https://github.com/" + repo_name,
                "Bootstrap package identity differs: " + name)
    expected_snapshot = {n["source"]: authenticated[n["source"]]["sha256"] for n in nodes.values()}
    for logical in logical_roots:
        for name in CONFIG_NAMES:
            if name in trees[logical]:
                expected_snapshot[str(logical / name)] = authenticate(logical, name)["sha256"]
    expected_snapshot.update({
        str(LOGICAL_BASE / "build/lean_build.py"): sha_file(root / "helpers/lean_build.py"),
        str(LOGICAL_BASE / "build/new-targets.txt"): sha_file(root / "helpers/targets.txt"),
        str(LOGICAL_BASE / "build/closure.json"): sha_file(root / "current-closure.json"),
        str(LOGICAL_BASE / "build/current-closure.json"): sha_file(root / "current-closure.json")})
    require(before == after == expected_snapshot, "Bootstrap before/after source/config fingerprints differ")
    for command in bootstrap["commands"]:
        relative = command["log"]
        canonical_relative(relative)
        require(sha_file(root / "ci-bootstrap" / relative) == command["log_sha256"],
                "Bootstrap command log hash differs")
    require(set(external) == external_modules, "External binary inventory is not exact")
    output_hashes = {}
    for module in external_modules:
        n = nodes[module]
        row = external[module]
        require(row["source_sha256"] == authenticated[n["source"]]["sha256"] and
                set(row["artifacts"]) == set(PARTS), "External source or part inventory differs")
        stem = n["output"][:-6]
        output_hashes[module] = {}
        for suffix in PARTS:
            part = row["artifacts"][suffix]
            require(set(part) == {"path", "bytes", "sha256"} and part["path"] == stem + suffix and
                    type(part["bytes"]) is int and part["bytes"] >= 0 and
                    isinstance(part["sha256"], str) and HEX64.fullmatch(part["sha256"]),
                    "External six-part record differs")
            output_hashes[module][part["path"]] = part["sha256"]

    receipts = {}
    receipt_paths = {}
    log_paths = {}
    for module in project_modules:
        rp = root / "receipts" / (module + ".json")
        lp = root / "logs" / (module + ".log")
        q = read_json(rp)
        n = {key: pathlib.Path(value) if key in ("root", "source", "output") else value
             for key, value in nodes[module].items()}
        require(q["module"] == module and type(q["exit_code"]) is int and q["exit_code"] == 0 and
                q["stable"] is True and q["all_six_artifacts"] is True and
                "verificationKind" not in q and q["source_and_imports_before"] == q["source_and_imports_after"] and
                q["compilerDistribution"] == {"release": "v4.36.0", "lean_binary_sha256": BINARY_SHA} and
                q["cwd"] == str(LOGICAL_REPO) and q["packageOptions"] == [] and q["packageConfiguration"] == {} and
                type(q["warningAsError"]) is bool and sha_file(lp) == q["log_sha256"],
                "Project compiler receipt or log failed: " + module)
        memory = env["receipt_memory_mib"](module, n, q)
        require(q["command"] == env["compiler_command"](module, n, q["warningAsError"], memory),
                "Exact project compiler recipe differs: " + module)
        stem = nodes[module]["output"][:-6]
        require(set(q["artifacts"]) == {stem + suffix for suffix in PARTS} and
                all(isinstance(h, str) and HEX64.fullmatch(h) for h in q["artifacts"].values()),
                "Project six-part output inventory differs: " + module)
        if "environment_sha256" in q:
            require(HEX64.fullmatch(q["environment_sha256"]), "Invalid environment identity")
        if "memoryRetry" in q:
            _, first_raw, first_log = env["retry_embedded_failure"](module, n, q["memoryRetry"])
            for kind, raw in (("receipt", first_raw), ("log", first_log)):
                history = q["memoryRetry"]["history"][kind]
                logical_history = pathlib.PurePosixPath(history["path"])
                relative = logical_history.relative_to(pathlib.PurePosixPath(str(LOGICAL_BASE / "build")))
                hp = root / str(relative)
                require(hp.read_bytes() == raw and sha_file(hp) == history["sha256"],
                        "Preserved bounded memory-failure history differs")
        receipts[module] = q
        receipt_paths[module] = rp
        log_paths[module] = lp
        output_hashes[module] = q["artifacts"]

    for module, q in receipts.items():
        n = nodes[module]
        wanted = {n["source"]: authenticated[n["source"]]["sha256"], **configs}
        for child in n["imports"]:
            if child not in nodes:
                require(child in builtins, "Unbound direct import")
                continue
            c = nodes[child]
            wanted[c["source"]] = authenticated[c["source"]]["sha256"]
            wanted.update(output_hashes[child])
        require(q["source_and_imports_after"] == wanted,
                "Direct source/config/import/output hash linkage differs: " + module)

    # Recompute the recursive certificate from independently authenticated bytes.
    ids = {m: index for index, m in enumerate(nodes)}
    @functools.lru_cache(None)
    def digest(module):
        if module not in nodes:
            require(module in builtins, "Unbound builtin certificate leaf")
            payload = {"builtin": module, "compiler": BINARY_SHA}
            bits = 0
        else:
            n = nodes[module]
            imported = [digest(child) for child in n["imports"]]
            bits = 1 << ids[module]
            for _, child_bits in imported:
                bits |= child_bits
            logical_node = {key: pathlib.Path(value) if key in ("root", "source", "output") else value
                            for key, value in n.items()}
            payload = {
                "module": module, "source": n["source"],
                "source_sha256": authenticated[n["source"]]["sha256"],
                "configuration": configs, "packageConfiguration": package_configs[n["root"]],
                "packageOptions": env["package_options"](module, logical_node), "compiler": BINARY_SHA,
                "imports": [[child, result[0]] for child, result in zip(n["imports"], imported)]}
        value = hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        return value, bits
    def certificate(module):
        value, bits = digest(module)
        return {"schema": "recursive-source-dag-sha256-v1", "module": module,
                "sha256": value, "source_modules": bits.bit_count()}
    fresh_parts = {}
    for module, q in receipts.items():
        replay = q.get("sourceReplay")
        require(module not in affected_modules or replay is not None, "Affected source lacks replay certificate")
        if replay is not None:
            require(replay["kind"] == "fresh-compiler" and type(replay["strictInvocation"]) is bool and
                    replay["before"] == replay["after"] == certificate(module) and
                    replay["strictInvocation"] == q["warningAsError"] and
                    finite_time(replay["started_unix_time"]) and finite_time(replay["finished_unix_time"]) and
                    replay["started_unix_time"] <= replay["finished_unix_time"],
                    "Recursive source replay differs: " + module)
        if module in targets:
            ci = q["ciExecution"]
            require("memoryRetry" not in q and q["warningAsError"] is True and
                    q["command"][2] == "-M10000" and
                    ci["GITHUB_RUN_ID"] == str(pin["run_id"]) and ci["GITHUB_RUN_ATTEMPT"] == str(pin["run_attempt"]) and
                    ci["GITHUB_SHA"] == workflow_commit and ci["CONSERVATION_CI_WORKFLOW_SHA"] == workflow_commit and
                    replay["strictInvocation"] is True and
                    finite_time(ci["started_unix_time"]) and finite_time(ci["finished_unix_time"]) and
                    start <= ci["started_unix_time"] <= ci["finished_unix_time"] <= finish and
                    replay["started_unix_time"] == ci["started_unix_time"] and
                    ci["finished_unix_time"] <= replay["finished_unix_time"] <= finish and
                    isinstance(q.get("environment_sha256"), str) and HEX64.fullmatch(q["environment_sha256"]),
                    "Owned root was not freshly checked strictly in the exact current job: " + module)
            for path, digest_value in q["artifacts"].items():
                relative = pathlib.PurePosixPath(path).relative_to(
                    pathlib.PurePosixPath(str(LOGICAL_REPO / ".lake/build/lib/lean")))
                member = "target-artifacts/" + str(relative)
                require(sha_file(root / member) == digest_value, "Actual owned output bytes differ")
                fresh_parts[member] = digest_value
    require(len(fresh_parts) == 48 and
            {name for name in manifest["files"] if name.startswith("target-artifacts/")} == set(fresh_parts),
            "Eight complete fresh six-part outputs were not exported exactly")
    require(candidate["target_receipts"] == {m: sha_file(receipt_paths[m]) for m in targets},
            "Candidate target receipt hashes differ")

    expected_replay_rows = []
    visited = set()
    def replay_visit(module):
        if module not in affected_modules or module in visited:
            return
        for child in nodes[module]["imports"]:
            replay_visit(child)
        expected_replay_rows.append({
            "module": module, "receipt": str(LOGICAL_BASE / "build/receipts" / (module + ".json")),
            "receipt_sha256": sha_file(receipt_paths[module]), "certificate": certificate(module)})
        visited.add(module)
    for module in sorted(affected_modules):
        replay_visit(module)
    expected_replay = {"schema": "recursive-source-dag-sha256-v1", "policy_sha256": sha_file(policy_path),
                       "affected_count": len(affected_modules), "validated": expected_replay_rows}
    require(candidate["source_replay_validation"] == expected_replay, "Collector replay export differs")
    queue = read_json(root / "replay-status.json")
    require(queue["targets"] == targets and queue["total"] == queue["done"] == len(nodes) and
            queue["pending"] == 0 and queue["running"] == [] and queue["pending_by_namespace"] == {} and
            queue["failed"] is False and queue["strict_roots_done"] == sorted(targets) and
            queue["source_replay_required"] == queue["source_replay_done"] == sorted(affected_modules) and
            queue["memory_retry_pending"] == [] and queue["memory_retry_active"] == [],
            "Compiler queue did not finish the exact complete closure")
    retry_modules = {m for m, q in receipts.items() if "memoryRetry" in q and
                     q["ciExecution"]["GITHUB_RUN_ID"] == str(pin["run_id"]) and
                     q["ciExecution"]["GITHUB_RUN_ATTEMPT"] == str(pin["run_attempt"])}
    require(set(queue["memory_retry_attempted"]) == set(queue["memory_retries"]) == retry_modules,
            "Current bounded-memory retry ledger differs")
    for module, row in queue["memory_retries"].items():
        q = receipts[module]
        envelope = q["memoryRetry"]
        require(row["status"] == "succeeded" and
                row["receipt_sha256"] == sha_file(receipt_paths[module]) and
                row["log_sha256"] == sha_file(log_paths[module]) and
                row["failed_receipt_sha256"] == envelope["failed_receipt_sha256"] and
                row["failed_log_sha256"] == envelope["failed_log_sha256"] and row["history"] == envelope["history"],
                "Memory-retry completion ledger differs")
    console = (root / "ci-console.log").read_text()
    require("[" + str(len(nodes)) + "/" + str(len(nodes)) + "]" in console,
            "Final compiler progress row is absent")

    audit_env = {"__builtins__": __builtins__, "json": json,
                 "ALLOWED_AXIOMS": {"propext", "Classical.choice", "Quot.sound"}}
    pure_functions((root / "helpers/audit_evidence.py").read_text(),
                   {"require", "unique_json", "validate_log"}, audit_env)
    audit = audit_env["validate_log"]((root / "logs" / (spec["audit_module"] + ".log")).read_text(), spec)
    require(audit == read_json(root / "audit-summary.json") == candidate["actual_origin_audit"] and
            candidate["audit_summary_sha256"] == sha_file(root / "audit-summary.json") and
            len(audit["origins"]) == 7 and audit["required_public"] == 52 and
            audit["required_theorems"] == 38 and audit["required_definitions"] == 10 and
            audit["required_inductives"] == 4 and
            audit["allowed_recursive_axioms"] == sorted(["propext", "Classical.choice", "Quot.sound"]),
            "Exhaustive actual-origin audit differs")
    project_files = {
        str(pathlib.PurePosixPath(n["source"]).relative_to(pathlib.PurePosixPath(str(LOGICAL_REPO)))):
            authenticated[n["source"]]
        for module, n in nodes.items() if module in project_modules}
    for name in CONFIG_NAMES[:3]:
        project_files[name] = authenticate(LOGICAL_REPO, name)
    require(len(project_files) == len(project_modules) + 3, "Full consumed project/config inventory differs")
    full_inventory = {
        "schema": "full-source-authentication/v1", "source_commit": pin["source_commit"],
        "provider_tree_sha": bootstrap["repository"]["tree"],
        "provider_inventory_sha256": sha_bytes(json_bytes(project_tree)),
        "checked_files": len(project_files), "matching_files": len(project_files),
        "mismatches": [], "files": project_files}
    report = {
        "schema": "coherent-broken-collar-independent-acceptance/v2",
        "status": "accepted-exact-scoped-artifact", "source_commit": pin["source_commit"],
        "helper_commit": pin["helper_commit"], "workflow_commit": workflow_commit,
        "run_id": pin["run_id"], "run_attempt": pin["run_attempt"], "job_id": pin["job_id"],
        "artifact_id": artifact["id"], "artifact_name": artifact["name"],
        "provider_zip_sha256": artifact["digest"].removeprefix("sha256:"),
        "artifact_bytes": artifact["size_in_bytes"], "evidence_manifest_sha256": sha_file(manifest_path),
        "strict_targets": targets, "fresh_target_count": len(targets), "fresh_output_parts": len(fresh_parts),
        "project_receipts": len(project_modules), "external_sources": len(external_modules),
        "complete_source_modules": len(nodes), "source_replay_count": len(affected_modules),
        "actual_origin_audit": audit, "source_replay_validation": expected_replay,
        "project_source_inventory_name": "authenticated-project-closure.json",
        "project_source_inventory_sha256": sha_bytes(json_bytes(full_inventory)),
        "trust_boundary": {
            "external_binary_foundation": "Official exact pinned caches; no independent replay of their kernels.",
            "inherited_project_binary_foundation": "Exact successful receipt/output hashes, authenticated source DAG and recursively checked child-input linkage; archived binary bytes are physically checked for the eight owned roots only.",
            "mathematical_scope": "Exact scoped contribution only; no automatic blueprint promotion or claim that the Jain conjecture is unconditional."}}
    return report, full_inventory

def provider_bytes(provider, suffix, maximum):
    try:
        response = provider.request(suffix)
    except urllib.error.HTTPError as error:
        require(error.code in (301, 302, 303, 307, 308), "Provider log redirect rejected")
        parsed = urllib.parse.urlparse(error.headers.get("Location", ""))
        require(parsed.scheme == "https" and parsed.hostname and not parsed.username and
                not parsed.password and not parsed.fragment, "Unsafe provider log redirect")
        response = urllib.request.build_opener(NoRedirect).open(
            urllib.request.Request(parsed.geturl(), headers={"User-Agent": "independent-coherent-collar-review"}),
            timeout=120)
    with response:
        require(response.status == 200, "Provider byte response failed")
        raw = response.read(maximum + 1)
    require(len(raw) <= maximum, "Provider byte response exceeded reviewed bound")
    return raw

def provider_blob_at(provider, tree_sha, path):
    parts = canonical_relative(path).parts
    for index, name in enumerate(parts):
        key = "/git/trees/" + tree_sha
        tree = provider.records.get(key)
        if tree is None:
            tree = provider.get(key)
        require(tree["sha"] == tree_sha and tree.get("truncated") is False,
                "Provider Git tree was truncated")
        matches = [row for row in tree["tree"] if row["path"] == name]
        require(len(matches) == 1, "Provider Git tree path is missing or duplicated")
        item = matches[0]
        if index + 1 == len(parts):
            require(item["type"] == "blob" and item["mode"] in ("100644", "100755"),
                    "Provider path is not a regular Git blob")
            return item["sha"]
        require(item["type"] == "tree", "Provider parent path is not a tree")
        tree_sha = item["sha"]
    raise ValueError("Empty provider path")

def validate_checkpoint(provider, pin, spec):
    marker = spec["restore_marker"]
    expected = pin["checkpoint"]
    require(marker["run_id"] == str(expected["run_id"]) and marker["run_attempt"] == str(expected["run_attempt"]) and
            marker["source_commit"] == expected["source_commit"], "Checkpoint differs from independently reviewed producer")
    run = provider.get("/actions/runs/" + str(expected["run_id"]))
    require(run["id"] == expected["run_id"] and run["run_attempt"] == expected["run_attempt"] and
            run["repository"]["id"] == REPOSITORY_ID and run["head_repository"]["id"] == REPOSITORY_ID and
            run["head_sha"] == expected["helper_commit"] and run["head_branch"] == pin["head_branch"] and
            run["status"] == "completed" and run["event"] == "pull_request",
            "Checkpoint provider run identity differs")
    prs = [p for p in run["pull_requests"] if p["number"] == pin["pr_number"]]
    # The historical run and job retain their original head, while this PR
    # summary can name a newer head of the same verification branch.
    require(len(prs) == 1 and prs[0]["head"]["ref"] == pin["head_branch"] and
            prs[0]["base"]["ref"] == "main" and
            prs[0]["head"]["repo"]["id"] == REPOSITORY_ID and
            prs[0]["base"]["repo"]["id"] == REPOSITORY_ID,
            "Checkpoint is not scoped to this same owned verification PR")
    jobs = provider.get("/actions/runs/" + str(expected["run_id"]) + "/attempts/" +
                        str(expected["run_attempt"]) + "/jobs?per_page=100")
    require(jobs["total_count"] == len(jobs["jobs"]), "Checkpoint jobs list truncated")
    selected = [j for j in jobs["jobs"] if j["id"] == expected["job_id"]]
    require(len(selected) == 1, "Checkpoint exact provider job missing")
    job = selected[0]
    require(job["run_id"] == expected["run_id"] and job["run_attempt"] == expected["run_attempt"] and
            job["head_sha"] == expected["helper_commit"] and job["status"] == "completed",
            "Checkpoint job/run/attempt differs")
    stamps = [s for s in job["steps"] if s["name"] == "Mark only this validation PR's new checkpoint"]
    saves = [s for s in job["steps"] if s["name"] == "Save progress under this validation PR's own cache key"]
    require(len(stamps) == len(saves) == 1 and stamps[0]["conclusion"] == saves[0]["conclusion"] == "success" and
            iso_time(stamps[0]["completed_at"]) <= iso_time(saves[0]["started_at"]),
            "Checkpoint stamp and subsequent exact-key save were not successful")
    source_commit = provider.get("/git/commits/" + expected["helper_commit"])
    tree = source_commit["tree"]["sha"]
    require(provider_blob_at(provider, tree, ".github/scripts/coherent-broken-collar/stamp_cache.py") ==
            pin["helper_blobs"]["helpers/stamp_cache.py"],
            "Checkpoint producer used a different unreviewed stamp implementation")
    producer_spec_blob = provider_blob_at(provider, tree, ".github/scripts/coherent-broken-collar/expected-sources.json")
    blob = provider.get("/git/blobs/" + producer_spec_blob)
    require(blob["sha"] == producer_spec_blob and blob["encoding"] == "base64", "Producer spec blob response differs")
    raw = base64.b64decode(blob["content"].replace("\n", ""), validate=True)
    require(git_blob(raw) == producer_spec_blob and unique_json(raw)["source_commit"] == expected["source_commit"],
            "Checkpoint producer source pin differs")
    log = provider_bytes(provider, "/actions/jobs/" + str(expected["job_id"]) + "/logs", 40_000_000)
    text = log.decode("utf-8")
    require("Cache saved with key: " + spec["restore_cache_key"] in text,
            "Authenticated producer log does not record the exact selected cache save")
    observed_workflows = set(re.findall(r"\bCONSERVATION_CI_WORKFLOW_SHA:\s*([0-9a-f]{40})", text))
    require(len(observed_workflows) == 1, "Checkpoint job log does not bind one runtime workflow SHA")
    workflow_commit = next(iter(observed_workflows))
    merge = provider.get("/git/commits/" + workflow_commit)
    require(merge["sha"] == workflow_commit and
            (workflow_commit == expected["helper_commit"] or
             len(merge["parents"]) == 2 and merge["parents"][1]["sha"] == expected["helper_commit"]),
            "Checkpoint runtime workflow is not its immutable validation head or PR merge")
    require(provider_blob_at(provider, merge["tree"]["sha"], ".github/workflows/coherent-broken-collar-validation.yml") ==
            pin["helper_blobs"]["helpers/workflow.yml"],
            "Checkpoint executed merge workflow differs from reviewed workflow")
    return {"run_id": expected["run_id"], "run_attempt": expected["run_attempt"], "job_id": expected["job_id"],
            "helper_commit": expected["helper_commit"], "source_commit": expected["source_commit"],
            "workflow_commit": workflow_commit,
            "cache_key": spec["restore_cache_key"], "job_log_sha256": sha_bytes(log),
            "producer_run_conclusion": run["conclusion"],
            "scope": "Transport only. A failed producer remains failed; every consumed receipt and recursive replay is checked again."}, log

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pin", required=True, type=pathlib.Path)
    parser.add_argument("--project", required=True, type=pathlib.Path)
    parser.add_argument("--packages", required=True, type=pathlib.Path)
    parser.add_argument("--toolchain", required=True, type=pathlib.Path)
    parser.add_argument("--evidence-dir", required=True, type=pathlib.Path)
    parser.add_argument("--report-dir", required=True, type=pathlib.Path)
    parser.add_argument("--token-env", default="COLLAR_REVIEW_READ_TOKEN")
    args = parser.parse_args()
    pin = read_json(args.pin)
    validate_pin(pin)
    for name in ("run_id", "run_attempt", "job_id"):
        require(type(pin[name]) is int and pin[name] > 0, "Positive exact provider identifiers are required")
    project, packages, toolchain = (p.resolve(strict=True) for p in (args.project, args.packages, args.toolchain))
    evidence_dir, report_dir = args.evidence_dir.absolute(), args.report_dir.absolute()
    require(not evidence_dir.exists() and not report_dir.exists() and evidence_dir != report_dir,
            "Evidence and report paths must be distinct and new")
    for destination in (evidence_dir, report_dir):
        for protected in (project, packages, toolchain):
            require(destination != protected and protected not in destination.resolve().parents,
                    "Review outputs must be outside all source/toolchain roots")
    require(evidence_dir not in report_dir.parents and report_dir not in evidence_dir.parents,
            "Evidence and reports must be separate sibling work areas")
    provider = Provider(os.environ.get(args.token_env))
    run, job, strict, artifact = validate_provider(provider, pin)
    helper = provider.get("/git/commits/" + pin["helper_commit"])
    require(helper["sha"] == pin["helper_commit"], "Helper commit provider binding differs")
    for archive_name, blob in pin["helper_blobs"].items():
        name = archive_name.removeprefix("helpers/")
        path = (".github/workflows/coherent-broken-collar-validation.yml" if name == "workflow.yml" else
                ".github/scripts/coherent-broken-collar/" + name)
        require(provider_blob_at(provider, helper["tree"]["sha"], path) == blob,
                "Reviewed helper blob is not in provider-authenticated helper commit")
    evidence_dir.mkdir(parents=True)
    archive_path = evidence_dir / "evidence.zip"
    zip_digest = provider.download("/actions/artifacts/" + str(artifact["id"]) + "/zip", archive_path,
                                   artifact["size_in_bytes"], artifact["digest"])
    root = evidence_dir / "extracted"
    extract_archive(archive_path, root)
    provider_log = provider_bytes(provider, "/actions/jobs/" + str(pin["job_id"]) + "/logs", 40_000_000)
    spec = read_json(root / "helpers/expected-sources.json")
    # Validate the archive specification digest before trusting checkpoint fields.
    require(sha_file(root / "helpers/expected-sources.json") == pin["spec_sha256"], "Pinned spec differs")
    checkpoint, checkpoint_log = validate_checkpoint(provider, pin, spec)
    sys.setrecursionlimit(30_000)
    report, inventory = validate_evidence(provider, pin, run, job, strict, artifact, root,
                                         project, packages, toolchain, provider_log)
    require(zip_digest == artifact["digest"].removeprefix("sha256:") and
            sha_file(archive_path) == zip_digest, "Artifact changed during review")
    report.update(checker_sha256=sha_file(pathlib.Path(__file__)), pin_sha256=sha_file(args.pin),
                  provider_records_sha256=sha_bytes(json_bytes(provider.records)),
                  provider_job_log_sha256=sha_bytes(provider_log), checkpoint=checkpoint)
    # No acceptance or review report exists before every gate above succeeds.
    report_dir.mkdir(parents=True)
    (report_dir / "authenticated-project-closure.json").write_bytes(json_bytes(inventory))
    (report_dir / "provider-records.json").write_bytes(json_bytes(provider.records))
    (report_dir / "provider-job.log").write_bytes(provider_log)
    (report_dir / "checkpoint-provider-job.log").write_bytes(checkpoint_log)
    (report_dir / "acceptance-result.json").write_bytes(json_bytes(report))
    print(json.dumps({"status": report["status"], "source_commit": report["source_commit"],
                      "run_id": report["run_id"], "roots": 8, "origins": 7, "required_public": 52,
                      "fresh_output_parts": 48, "project_source_files": len(inventory["files"]),
                      "acceptance_result_sha256": sha_file(report_dir / "acceptance-result.json")},
                     sort_keys=True))

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print("INDEPENDENT_REVIEW_REJECTED: " + str(error), file=sys.stderr)
        raise
