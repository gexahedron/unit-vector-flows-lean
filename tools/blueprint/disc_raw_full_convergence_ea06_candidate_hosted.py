#!/usr/bin/env python3
"""Dormant admitted candidate renderer and fixed detached-blob exporter; no proof acceptance."""
import argparse
import base64
import gzip
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import urllib.parse
import urllib.request

sys.dont_write_bytecode = True

REPOSITORY = "gexahedron/unit-vector-flows-lean"
API = "https://api.github.com/repos/" + REPOSITORY
BRANCH = "refs/heads/codex/ea06-disc-candidate-render"
BASELINE = "80916e15e17f9cc73a478479c25a09e7954d1329"
BASELINE_TREE = "749769cb01c78b0105df7bb2187b9e62a8307d70"
RENDER_BASELINE = "80916e15e17f9cc73a478479c25a09e7954d1329"
RENDER_BASELINE_TREE = "749769cb01c78b0105df7bb2187b9e62a8307d70"
PROOF = "cf54ead3f85dcc25709e95a5079e4182fee5bf8a"
HELPER = "tools/blueprint/disc_raw_full_convergence_ea06_candidate_hosted.py"
WORKFLOW = ".github/workflows/disc-raw-full-convergence-ea06-candidate-render.yml"
REQUEST = "docs/validation/disc-raw-full-convergence-ea06/research/hosted-candidate/sealed-request.json"
SEALED_REQUEST_SHA256 = "fd91bbe7aa2ce6206ad30dd72df9f5f35ee7c94279d85db87bca6457ee4cd3df"
EVIDENCE = "docs/validation/disc-raw-full-convergence-ea06/"
ACTION = "collar-coverage--disc-raw-full-convergence"
META = ("blueprint/milestones.json", "blueprint/atomic/catalogue.json",
        "blueprint/evidence/complete-source-audit.json", "blueprint/index.html",
        "blueprint/dependency_graph.svg", "README.md", "blueprint/README.md", "leftover_plan.md",
        "blueprint/layout-audit.json")
REPORT = EVIDENCE + "full-packet-verification-report.json.gz"
ARCHIVE = "blueprint/archived.html"
ARCHIVE_SHA = "2560fa8842fcf92956fb9cc8d51d1c3025059bad0c0bb6d0100b94afc7ed6a2f"
ROOT_NAMES = ("Assembly", "Audit", "Configuration", "ContractAudit", "EnergyClass",
              "Faces", "NativeRecovery", "Paper", "PhysicalDiscJets", "SameMap")
OWNED = tuple("JainFirst/Unconditional/DiscRawFullConvergence/" + n + ".lean" for n in ROOT_NAMES)
CONTRIBUTION = "ci/lean/contributions/disc-raw-full-convergence-ea06.json"
CONTROLLERS = (
    ".github/workflows/disc-raw-full-convergence-ea06.yml",
    "tools/lean/disc_raw_full_convergence_ea06_hosted.py",
    "tools/lean/disc_raw_full_convergence_ea06_staged.py",
    "tools/lean/disc_raw_full_convergence_ea06_native_retry.json",
    "tools/lean/disc_raw_full_convergence_ea06_prerequisite_cache.py",
)
RECORD_KEYS = {"original_contract_acceptance", "full_packet_report", "full_packet_invocation",
               "finite_ledger_report", "archive_preservation_review"}
MAX_BLOB = 16 * 1024**2
MAX_SOURCE = 64 * 1024**2
MAX_TOTAL = 1024**3
FIXED = {
    "preparer.py": ("a9e09533f387484dab20ad3fcb8d5245fc4cbfc5",
                    "0943694433e5cf3b08b2b9439e640033a821f2e7264cebd4978f1d59aa316967", 43960),
    "blob_primitive.py": ("aeabefff843cfd875ddc77cdf984a1b90e8a038f",
                          "6670b17032ef09585df9544265dee5b0713edca1dd70dd2aa9121ffddab6e044", 27798),
    "baseline-inputs.json": ("f177918e97555e4394504bf3fb6f433fdf0279ad",
                             "c6e53f90ce63293f7c4f7f8b9464b5a159d26817fc2a36c91954396d8a48ebef", 1525857),
    "baseline-report.json": ("197e9255e1576b5049e3b751dfe0232011b6ed21",
                             "d972431645e50fdce9368ed414e8e26d2e6e423bc9b61d5701a354697b1face7", 12799),
    "baseline-index.html": ("d6125d7ab93cffb946c1c97dcff5944c304672a1",
                            "db41d9b96c52d6204effcab2a27b3a551d1d07dee15365c1f93d3cb7e1515c74", 5113644),
    "baseline-archive.html": ("cc30c66714ee0ed3e5c847ef3960a66941596cac", ARCHIVE_SHA, 520255),
    "proposal.json": ("fbc80122d4a78e59f5de4798b771c92572c18830",
                       "01f90cd21470249dd0cc6aa202b99d1611755d21833a80457feee6b739ff7f4f", 10290),
}
COUNT_DOCS = {
    "README.md": ("ca3ea1d42d0a7bf43790428d58c60e0a7c1fe901",
                  "b9ddbbe63372501dc50a85eb7f7f6f5bbc307adc1cbd211d38f8bcad195182ff", 98184),
    "blueprint/README.md": ("8a47ec60607f72a19e513ebc83cdae4e284dd136",
                            "4781ce8084c90c7cd5fed664b3a557848fc8005abd121f1fa7f38b0ee3d6cfef", 77402),
    "leftover_plan.md": ("ad43945fca7f169f8ce38133cb730c096ddb3db6",
                          "b532a7dfeef6d866b3eada0aa60352ad178ed9306304a4b3301928fe07631efb", 29122),
}
RECEIPTS = ("admitted-inputs.json", "builder-invocation.json", "builder.log", "candidate-render-review.json")


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def oid(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def file_sha(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def pairs(items):
    result = {}
    for key, value in items:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def parse(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=pairs,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError("Nonfinite JSON")))


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()


def canonical(name):
    require(isinstance(name, str) and name and "\\" not in name, "Invalid relative path")
    p = PurePosixPath(name)
    require(not p.is_absolute() and str(p) == name and ".." not in p.parts
            and p.parts[0] != ".git", "Unsafe relative path")
    return name


def bounded(path, cap=MAX_BLOB):
    require(path.is_file() and not path.is_symlink() and path.stat().st_size <= cap,
            "Missing or oversized regular file: " + path.name)
    with path.open("rb") as stream:
        data = stream.read(cap + 1)
    require(len(data) <= cap, "File grew beyond bound")
    return data


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not path.exists() and not path.is_symlink(), "Refusing existing output")
    with path.open("xb") as output:
        output.write(data)


def write_json(path, value):
    write(path, encoded(value))


def identity(path, relative):
    data = bounded(path, MAX_SOURCE)
    return {"path": relative, "bytes": len(data), "sha256": sha(data), "git_blob": oid(data),
            "mode": "100755" if stat.S_IMODE(path.stat().st_mode) & 0o111 else "100644"}


def environment():
    env = dict(os.environ)
    for key in list(env):
        if key.startswith("GIT_") or key in {
            "GH_TOKEN", "GITHUB_TOKEN", "ACTIONS_RUNTIME_TOKEN",
            "ACTIONS_ID_TOKEN_REQUEST_TOKEN", "ACTIONS_ID_TOKEN_REQUEST_URL",
            "PYTHONPATH", "PYTHONHOME"}:
            env.pop(key, None)
    env.update(GIT_TERMINAL_PROMPT="0", GIT_NO_REPLACE_OBJECTS="1",
               GIT_OPTIONAL_LOCKS="0", GIT_CONFIG_NOSYSTEM="1",
               GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_COUNT="0",
               PYTHONNOUSERSITE="1", PYTHONDONTWRITEBYTECODE="1")
    return env


def git(repo, *args, data=None, network=False):
    env = environment()
    if not network:
        env["GIT_NO_LAZY_FETCH"] = "1"
    result = subprocess.run(["git", "-c", "protocol.version=2", "--no-optional-locks",
                             "-C", str(repo), *args], input=data, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, env=env, check=False)
    require(result.returncode == 0, "Git source preparation failed: " + args[0])
    require(len(result.stdout) <= 16 * 1024**2, "Git output exceeds bound")
    return result.stdout


def binding(control):
    require(os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_EVENT_NAME") == "push"
            and os.environ.get("GITHUB_REF") == BRANCH, "Wrong workflow boundary")
    head = git(control, "rev-parse", "HEAD").decode().strip()
    require(re.fullmatch(r"[0-9a-f]{40}", head) and head == os.environ.get("GITHUB_SHA"),
            "Controller checkout differs")
    urls = git(control, "remote", "get-url", "--all", "origin").decode().splitlines()
    require(len(urls) == 1 and urls[0] in {
        "https://github.com/" + REPOSITORY, "https://github.com/" + REPOSITORY + ".git"},
        "Wrong controller repository")
    files = {}
    for name in (HELPER, WORKFLOW, REQUEST):
        data = bounded(control / name, 128 * 1024)
        expected = ("100644 blob " + oid(data) + "\t" + name + "\0").encode()
        require(git(control, "ls-tree", "-z", "HEAD", "--", name) == expected,
                "Controller file is not its immutable Git object")
        files[name] = {"bytes": len(data), "sha256": sha(data), "git_blob": oid(data)}
    require(Path(__file__).resolve() == (control / HELPER).resolve(), "Wrong running helper")
    return {"commit": head, "files": files, "repository": REPOSITORY, "branch": BRANCH,
            "run": os.environ.get("GITHUB_RUN_ID"), "attempt": os.environ.get("GITHUB_RUN_ATTEMPT")}


class NoFollow(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, response, code, message, headers, new_url):
        return None


def get_blob(opener, token, row):
    require(set(row) == {"git_blob", "sha256", "bytes"}
            and re.fullmatch(r"[0-9a-f]{40}", row["git_blob"])
            and re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
            and type(row["bytes"]) is int and 0 < row["bytes"] <= MAX_BLOB,
            "Unsealed or oversized Git input")
    url = API + "/git/blobs/" + row["git_blob"]
    request = urllib.request.Request(url, headers={
        "Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "ea06-candidate-render"})
    cap = row["bytes"] * 2 + 16384
    with opener.open(request, timeout=90) as response:
        require(response.status == 200, "Git input GET failed")
        body = response.read(cap + 1)
    require(len(body) <= cap, "Git API response exceeds bound")
    result = parse(body)
    require(result.get("encoding") == "base64", "Unexpected blob encoding")
    data = base64.b64decode("".join(result["content"].split()), validate=True)
    require(len(data) == row["bytes"] == result["size"] and sha(data) == row["sha256"]
            and oid(data) == row["git_blob"] == result["sha"], "Git input bytes differ")
    return data


def sealed_request(control):
    require(re.fullmatch(r"[0-9a-f]{64}", SEALED_REQUEST_SHA256), "UNSEALED: candidate is dormant")
    raw = bounded(control / REQUEST, 256 * 1024)
    require(sha(raw) == SEALED_REQUEST_SHA256, "Candidate request is not independently sealed")
    request = parse(raw)
    require(set(request) == {"schema", "enabled", "repository", "baseline_commit", "proof_commit",
                            "producer", "admission", "sealed_preparer_sha256", "evidence_files"},
            "Unexpected request fields")
    require(request["schema"] == "ea06-disc-raw-hosted-candidate-request/v1"
            and request["enabled"] is True and request["repository"] == REPOSITORY
            and request["baseline_commit"] == BASELINE and request["proof_commit"] == PROOF,
            "Wrong admitted candidate scope")
    producer = request["producer"]
    require(set(producer) == {"controller_commit", "run_id", "attempt"}
            and re.fullmatch(r"[0-9a-f]{40}", producer["controller_commit"])
            and type(producer["run_id"]) is int and producer["run_id"] > 0
            and type(producer["attempt"]) is int and producer["attempt"] > 0
            and re.fullmatch(r"[0-9a-f]{64}", request["sealed_preparer_sha256"]),
            "Successful producer has not been sealed")
    return raw, request


def acquire_inputs(work, request, token):
    opener = urllib.request.build_opener(NoFollow())
    fixed = work / "inputs"
    for name, (git_blob, digest, size) in FIXED.items():
        write(fixed / name, get_blob(opener, token,
              {"git_blob": git_blob, "sha256": digest, "bytes": size}))
    admission_raw = get_blob(opener, token, request["admission"])
    admission = parse(admission_raw)
    require(admission["schema"] == "ea06-disc-raw-final-metadata-admission/v1"
            and admission["repository"] == REPOSITORY and admission["action"] == ACTION
            and admission["baseline_commit"] == BASELINE and admission["baseline_tree"] == BASELINE_TREE
            and set(admission["records"]) == RECORD_KEYS, "Admitted evidence scope differs")
    write(fixed / "admission.json", admission_raw)
    expected = {EVIDENCE + "README.md"}
    for key, row in admission["records"].items():
        fields = {"path", "sha256", "uncompressed_sha256", "uncompressed_bytes"} if key == "full_packet_report" else {"path", "sha256"}
        require(set(row) == fields and canonical(row["path"]).startswith(EVIDENCE),
                "Unexpected admission record")
        require(re.fullmatch(r"[0-9a-f]{64}", row["sha256"]), "Unsealed evidence hash")
        expected.add(row["path"])
    require(admission["records"]["full_packet_report"]["path"] == REPORT
            and len(expected) == len(RECORD_KEYS) + 1, "Admission path alias or wrong report path")
    files = request["evidence_files"]
    require(isinstance(files, list) and len(files) == len(expected), "Wrong evidence count")
    data_map = {}
    for row in files:
        require(set(row) == {"path", "mode", "git_blob", "sha256", "bytes"}
                and row["path"] in expected and row["path"] not in data_map
                and row["mode"] == "100644", "Unexpected evidence path or mode")
        data = get_blob(opener, token, {k: row[k] for k in ("git_blob", "sha256", "bytes")})
        data_map[row["path"]] = data
        write(work / "accepted-evidence" / row["path"], data)
    require(set(data_map) == expected, "Incomplete admitted evidence")
    for row in admission["records"].values():
        require(sha(data_map[row["path"]]) == row["sha256"], "Admission/evidence bytes differ")
    accepted = parse(data_map[admission["records"]["original_contract_acceptance"]["path"]])
    producer = request["producer"]
    require(accepted["schema"] == "ea06-disc-raw-original-contract-acceptance/v1"
            and accepted["result"] == "accepted" and accepted["repository"] == REPOSITORY
            and accepted["action"] == ACTION and accepted["proof_commit"] == PROOF
            and accepted["controller_commit"] == producer["controller_commit"]
            and accepted["run_id"] == producer["run_id"]
            and accepted["run_attempt"] == producer["attempt"],
            "No actual accepted contract for the sealed producer")
    original = bounded(fixed / "preparer.py", 128 * 1024)
    old = b'ADMISSION_SHA256 = "UNSEALED"'
    require(original.count(old) == 1, "Preparer admission occurrence differs")
    derived = original.replace(old, ('ADMISSION_SHA256 = "' + sha(admission_raw) + '"').encode())
    require(sha(derived) == request["sealed_preparer_sha256"],
            "Sealed preparer is not the reviewed one-literal derivative")
    write(fixed / "sealed-preparer.py", derived)
    # Syntax checks execute no source code and do not grant proof acceptance.
    compile(derived.decode("utf-8"), "sealed-preparer.py", "exec")
    return admission, data_map


def tree(repo, commit):
    require(re.fullmatch(r"[0-9a-f]{40}", commit), "Invalid immutable commit")
    result = {}
    for raw in git(repo, "ls-tree", "-r", "-z", commit).split(b"\0"):
        if not raw:
            continue
        header, name = raw.split(b"\t", 1)
        mode, kind, git_blob = header.decode("ascii").split()
        name = name.decode("utf-8")
        require(name not in result, "Duplicate Git tree path")
        result[name] = {"mode": mode, "type": kind, "git_blob": git_blob}
    return result


def materialize(work, request, evidence):
    inputs = parse(bounded(work / "inputs" / "baseline-inputs.json"))
    require(inputs["schema"] == "raw-disc-baseline-inputs-v1"
            and inputs["baseline_commit"] == RENDER_BASELINE
            and inputs["baseline_tree"] == RENDER_BASELINE_TREE
            and inputs["file_count"] == len(inputs["rows"]) == 5430, "Wrong baseline inventory")
    store = work / "source.git"
    result = subprocess.run(["git", "init", "--bare", str(store)], env=environment(),
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    require(result.returncode == 0, "Cannot initialize private source store")
    git(store, "remote", "add", "origin", "https://github.com/" + REPOSITORY + ".git")
    git(store, "config", "gc.auto", "0")
    git(store, "config", "remote.origin.promisor", "true")
    git(store, "config", "remote.origin.partialclonefilter", "blob:none")
    git(store, "fetch", "--no-tags", "--depth=1", "--filter=blob:none", "--no-write-fetch-head",
        "origin", BASELINE, PROOF, request["producer"]["controller_commit"], network=True)
    baseline = tree(store, BASELINE)
    require(git(store, "rev-parse", BASELINE + "^{tree}").decode().strip() == BASELINE_TREE,
            "Baseline Git tree differs")
    proof = tree(store, PROOF)
    producer = tree(store, request["producer"]["controller_commit"])
    selected = {}

    def add(name, origin, expected=None):
        canonical(name)
        require(name in origin, "Pinned tree omits required path")
        item = origin[name]
        require(item["type"] == "blob" and item["mode"] in ("100644", "100755")
                and re.fullmatch(r"[0-9a-f]{40}", item["git_blob"]), "Unsafe source tree entry")
        row = {"path": name, "mode": item["mode"], "git_blob": item["git_blob"]}
        if expected is not None:
            require(set(expected) == {"path", "mode", "git_blob", "sha256", "bytes"}
                    and all(row[k] == expected[k] for k in row), "Baseline source identity differs")
            row = dict(expected)
        if name in selected:
            require(selected[name] == row, "Conflicting materialization path")
        else:
            selected[name] = row

    for row in inputs["rows"]:
        add(row["path"], baseline, row)
    require(len(selected) == 5430, "Duplicate baseline input")
    for name, (git_blob, digest, size) in COUNT_DOCS.items():
        add(name, baseline, {"path": name, "mode": "100644", "git_blob": git_blob,
                            "sha256": digest, "bytes": size})
    for name in OWNED + (CONTRIBUTION,):
        add(name, proof)
    for name in CONTROLLERS:
        add(name, producer)
    admission_raw = bounded(work / "inputs" / "admission.json")
    require(sha(admission_raw) == request["admission"]["sha256"], "Admission changed before source selection")
    admission = parse(admission_raw)
    report_identity = admission["records"]["full_packet_report"]
    require(report_identity["path"] == REPORT
            and sha(evidence[REPORT]) == report_identity["sha256"], "Admitted report bytes differ")
    with gzip.GzipFile(fileobj=io.BytesIO(evidence[REPORT]), mode="rb") as compressed:
        report_raw = compressed.read(MAX_BLOB + 1)
        require(len(report_raw) <= MAX_BLOB and compressed.read(1) == b"", "Admitted report exceeds bound")
    require(len(report_raw) == report_identity["uncompressed_bytes"]
            and sha(report_raw) == report_identity["uncompressed_sha256"], "Admitted full report differs")
    report = parse(report_raw)
    require(report["proof_commit"] == PROOF
            and report["controller_commit"] == request["producer"]["controller_commit"]
            and report["hosted_run"] == request["producer"]["run_id"]
            and report["attempt"] == request["producer"]["attempt"], "Proof source report authority differs")
    pins = report["pinned_git_sources"]
    controls = {"AGENTS.md", CONTRIBUTION, "lake-manifest.json", "lakefile.toml", "lean-toolchain",
                "tools/lean/ci.py", "tools/lean/lean_gate.py", "tools/lean/local_ci.py"}
    require(isinstance(pins, dict) and len(pins) == 2953 and controls <= set(pins),
            "Wrong complete pinned proof inventory")
    additional = []
    for name, pin in sorted(pins.items()):
        canonical(name)
        fields = {"git_blob", "sha256"} if name in controls else {"git_blob", "sha256", "literal_imports"}
        require(isinstance(pin, dict) and set(pin) == fields
                and re.fullmatch(r"[0-9a-f]{40}", pin["git_blob"])
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]), "Invalid pinned proof source")
        if name not in controls:
            require(name.startswith("JainFirst/") and name.endswith(".lean")
                    and isinstance(pin["literal_imports"], list)
                    and all(isinstance(item, str) for item in pin["literal_imports"]),
                    "Invalid original literal-import metadata")
        require(name in proof and proof[name]["type"] == "blob"
                and proof[name]["mode"] in ("100644", "100755")
                and proof[name]["git_blob"] == pin["git_blob"], "Proof tree/source pin differs")
        if name not in selected:
            require(name.startswith("JainFirst/") and name.endswith(".lean")
                    and name in baseline and baseline[name]["type"] == "blob"
                    and baseline[name]["git_blob"] == pin["git_blob"]
                    and baseline[name]["mode"] == proof[name]["mode"], "Missing proof input changed on current main")
            add(name, baseline)
            additional.append(name)
        require(selected[name]["mode"] == proof[name]["mode"], "Current/proof source mode differs")
        if name == "AGENTS.md":
            # Current baseline bytes stay exact; the unchanged sealed preparer
            # checks the already reviewed three-bullet reconstruction.
            require(selected[name]["git_blob"] == baseline[name]["git_blob"], "Current AGENTS tree differs")
        else:
            require(selected[name]["git_blob"] == pin["git_blob"], "Selected proof source identity differs")
    require(len(additional) == 1634
            and sha(("\n".join(additional) + "\n").encode())
            == "481c742d1f1778b7500550a4e24d595a5c60ea622969681952a866b1dbb43a85",
            "Wrong exact missing proof-source extension")
    require(len(selected) == 7083 and not set(selected) & set(evidence),
            "Source/evidence collision or materialization scope overflow")
    ids = sorted({row["git_blob"] for row in selected.values()})
    # This exact blob fetch intentionally has no --depth option.
    git(store, "fetch", "--no-tags", "--no-write-fetch-head", "--filter=blob:none", "--stdin",
        "origin", data=("\n".join(ids) + "\n").encode(), network=True)
    checks = git(store, "cat-file", "--batch-check", data=("\n".join(ids) + "\n").encode()).decode().splitlines()
    require(len(checks) == len(ids), "Missing prefetched object")
    sizes = {}
    for expected, line in zip(ids, checks):
        fields = line.split()
        require(len(fields) == 3 and fields[0] == expected and fields[1] == "blob"
                and fields[2].isdigit(), "Wrong prefetched Git object")
        size = int(fields[2])
        require(0 <= size <= MAX_SOURCE, "Oversized source object")
        sizes[expected] = size
    require(sum(sizes[row["git_blob"]] for row in selected.values())
            + sum(map(len, evidence.values())) <= MAX_TOTAL, "Candidate byte bound exceeded")
    candidate = work / "candidate"
    candidate.mkdir(exist_ok=False)
    env = environment()
    env["GIT_NO_LAZY_FETCH"] = "1"
    rows = []
    with (work / "cat-file.log").open("xb") as err:
        process = subprocess.Popen(["git", "--no-optional-locks", "-C", str(store), "cat-file", "--batch"],
                                   env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err)
        try:
            for name, expected in sorted(selected.items()):
                git_blob = expected["git_blob"]
                process.stdin.write((git_blob + "\n").encode())
                process.stdin.flush()
                header = process.stdout.readline(256).decode("ascii").split()
                require(header == [git_blob, "blob", str(sizes[git_blob])], "Git object header differs")
                size = sizes[git_blob]
                path = candidate / name
                path.parent.mkdir(parents=True, exist_ok=True)
                digest, git_digest = hashlib.sha256(), hashlib.sha1(b"blob " + str(size).encode() + b"\0")
                remaining = size
                with path.open("xb") as target:
                    while remaining:
                        chunk = process.stdout.read(min(1024 * 1024, remaining))
                        require(chunk, "Short Git source body")
                        remaining -= len(chunk)
                        digest.update(chunk)
                        git_digest.update(chunk)
                        target.write(chunk)
                require(process.stdout.read(1) == b"\n" and git_digest.hexdigest() == git_blob,
                        "Git body identity differs")
                path.chmod(0o755 if expected["mode"] == "100755" else 0o644)
                row = {"path": name, "mode": expected["mode"], "git_blob": git_blob,
                       "bytes": size, "sha256": digest.hexdigest()}
                if "sha256" in expected:
                    require(row == expected, "Authenticated baseline bytes or mode differ")
                if name in pins and name != "AGENTS.md":
                    require(row["sha256"] == pins[name]["sha256"]
                            and row["git_blob"] == pins[name]["git_blob"], "Materialized proof body differs")
                rows.append(row)
            process.stdin.close()
            require(process.stdout.read(1) == b"" and process.wait(timeout=30) == 0,
                    "Git object reader did not finish exactly")
        finally:
            if process.poll() is None:
                process.kill()
                process.wait()
            process.stdout.close()
            if not process.stdin.closed:
                process.stdin.close()
    for name, data in sorted(evidence.items()):
        write(candidate / name, data)
        (candidate / name).chmod(0o644)
        rows.append(identity(candidate / name, name))
    require(len(rows) == len({r["path"] for r in rows}) == 7089, "Wrong exact private candidate path inventory")
    write_json(work / "materialized-files.json", {
        "schema": "ea06-disc-raw-candidate-materialization/v1", "acceptance": "none",
        "baseline_commit": BASELINE, "proof_commit": PROOF,
        "producer_commit": request["producer"]["controller_commit"],
        "baseline_input_count": 5430, "pinned_proof_input_count": len(pins),
        "additional_pinned_lean_count": len(additional), "source_input_count": len(selected),
        "evidence_file_count": len(evidence), "file_count": len(rows), "files": rows,
        "scope": "exact renderer/proof source union and admitted evidence bytes only; mathematical admission is enforced by the unchanged sealed preparer"})
    return candidate


def private_inputs(work):
    result = {}
    for directory in ("inputs", "accepted-evidence", "controller"):
        root = work / directory
        require(root.is_dir() and not root.is_symlink(), "Missing private input directory")
        for path in root.rglob("*"):
            require(not path.is_symlink(), "Symlink in private inputs")
            if path.is_file():
                relative = path.relative_to(work).as_posix()
                result[relative] = file_sha(path)
    for name in ("sealed-request.json", "materialized-files.json"):
        result[name] = file_sha(work / name)
    return result


def candidate_state(work):
    root = work / "candidate"
    require(root.is_dir() and not root.is_symlink(), "Missing private candidate")
    rows = {}
    total = 0
    for directory, directories, files in os.walk(root, followlinks=False):
        for name in directories:
            require(not (Path(directory) / name).is_symlink(), "Symlink candidate directory")
        for name in files:
            path = Path(directory) / name
            relative = canonical(path.relative_to(root).as_posix())
            row = identity(path, relative)
            rows[relative] = row
            total += row["bytes"]
            require(len(rows) <= 20000 and total <= MAX_TOTAL, "Candidate exceeds bound")
    return rows


def verify_result(work, request):
    output = work / "render"
    result = parse(bounded(output / "candidate-render-review.json"))
    require(result["schema"] == "ea06-disc-raw-candidate-metadata-and-render/v1"
            and result["result"] == "exact-reviewed-candidate-prepared"
            and result["baseline_commit"] == BASELINE and result["baseline_tree"] == BASELINE_TREE
            and result["render_baseline_commit"] == RENDER_BASELINE
            and result["render_baseline_tree"] == RENDER_BASELINE_TREE
            and result["proof_commit"] == PROOF
            and result["controller_commit"] == request["producer"]["controller_commit"]
            and result["admission_sha256"] == request["admission"]["sha256"]
            and result["producer_sha256"] == request["sealed_preparer_sha256"],
            "No exact completed admitted candidate")
    for key in ("five_needs_unchanged", "original_statement_and_assumptions_unchanged",
                "same_full_class_input_explicit", "non_target_records_and_all_other_files_unchanged",
                "peer_retirements_and_current_frozen_geometry_preserved",
                "all_5430_renderer_inputs_equal_checked_baseline", "archive_preserved_unchanged",
                "no_lean_network_git_or_ref_operations"):
        require(result[key] is True, "Candidate result omits preservation: " + key)
    require(result["source_audit_count_before"] == 3342 and result["source_audit_count_after"] == 3352,
            "Wrong candidate source audit counts")
    comparison = result["complete_render_comparison"]
    require(comparison["nodes"] == 688 and comparison["edges"] == 1696
            and comparison["status_counts"] == {"proved": 606, "open": 77, "conditional": 5},
            "Wrong candidate graph")
    for key in ("complete_payload_exact", "complete_html_and_header_exact",
                "complete_svg_exact_except_target_style", "archive_exact_preserved_baseline_output",
                "complete_layout_audit_exact_except_bound_milestones_and_svg_hashes"):
        require(comparison[key] is True, "Incomplete whole-render comparison")
    invocation = parse(bounded(output / "builder-invocation.json"))
    require(type(invocation["exit_code"]) is int and invocation["exit_code"] == 0
            and invocation["lean_executed"] is False and invocation["network_or_git_writes"] is False,
            "Builder invocation differs")
    require(file_sha(output / "builder-invocation.json") == result["builder_invocation_sha256"]
            and file_sha(output / "builder.log") == result["builder_log_sha256"],
            "Builder observation bytes differ")
    before_rows = parse(bounded(work / "materialized-files.json"))["files"]
    before = {row["path"]: row for row in before_rows}
    current = candidate_state(work)
    require(len(before) == len(before_rows) and set(current) == set(before),
            "Private candidate file inventory changed")
    require({path for path in current if current[path] != before[path]} == set(META),
            "Private candidate differs outside the exact nine metadata files")
    require(len(result["files"]) == len(result["files_before"]) == 9
            and {row["path"] for row in result["files"]} == set(META)
            and {row["path"] for row in result["files_before"]} == set(META),
            "Wrong exact candidate output receipt")
    for row in result["files"]:
        require(current[row["path"]] == row, "Candidate output differs from complete comparison")
    for row in result["files_before"]:
        require(before[row["path"]] == row, "Candidate preimage differs")
    require(current[ARCHIVE] == before[ARCHIVE] and current[ARCHIVE]["sha256"] == ARCHIVE_SHA,
            "Peer archive is not preserved")
    require(result["proof_control_compatibility"] == {"AGENTS.md": {
        "checked_proof_sha256": "403ef4f2862ac2d094e7c4c25f04362bfad9e77d5cf5fd17ffbbfd17b814defc",
        "checked_proof_git_blob": "e3eea0585ed8d7980872d63438d6e1a58bc98fac",
        "current_sha256": "3829664d8c6d430daa7bfb51b8d180152a37ced087015c3418fd5bd50b3f0951",
        "current_git_blob": "a8036760936e5fe6947bde3efeb742a02bde4b90",
        "exact_three_layout_bullet_reconstruction": True, "current_file_preserved": True},
        "all_other_pinned_source_and_controller_bytes_identical": True}
        and current["AGENTS.md"] == before["AGENTS.md"]
        and current["AGENTS.md"]["sha256"] == result["proof_control_compatibility"]["AGENTS.md"]["current_sha256"]
        and current["AGENTS.md"]["git_blob"] == result["proof_control_compatibility"]["AGENTS.md"]["current_git_blob"],
        "Exact reviewed AGENTS compatibility record or current file differs")
    return result, current


def build(work, control, bound, request_raw, request, token):
    require(not work.exists(), "Build work directory must be new")
    work.mkdir(parents=True, exist_ok=False)
    write(work / "sealed-request.json", request_raw)
    for name, target in ((HELPER, "helper.py"), (WORKFLOW, "workflow.yml")):
        write(work / "controller" / target, bounded(control / name, 128 * 1024))
    write_json(work / "controller" / "binding.json", bound)
    admission, evidence = acquire_inputs(work, request, token)
    candidate = materialize(work, request, evidence)
    before = private_inputs(work)
    fixed = work / "inputs"
    command = [
        sys.executable, "-B", str(fixed / "sealed-preparer.py"),
        "--repository", str(candidate), "--admission", str(fixed / "admission.json"),
        "--proposal", str(fixed / "proposal.json"),
        "--baseline-inputs", str(fixed / "baseline-inputs.json"),
        "--baseline-report", str(fixed / "baseline-report.json"),
        "--baseline-generated-index", str(fixed / "baseline-index.html"),
        "--baseline-generated-archive", str(fixed / "baseline-archive.html"),
        "--output", str(work / "render")]
    print("EA06_CANDIDATE_RENDER_START", PROOF, BASELINE, flush=True)
    with (work / "preparer.log").open("xb") as log:
        process = subprocess.run(command, cwd=work, env=environment(),
                                 stdout=log, stderr=subprocess.STDOUT, check=False)
    print("EA06_CANDIDATE_RENDER_EXIT", process.returncode, flush=True)
    require(process.returncode == 0, "Admitted candidate preparer failed")
    result, current = verify_result(work, request)
    require(private_inputs(work) == before and binding(control) == bound,
            "Private input or controller boundary changed")
    summary = {
        "schema": "ea06-disc-raw-hosted-candidate-build/v1",
        "result": "exact-admitted-candidate-prepared", "acceptance": "none; final independent integration review required",
        "controller": bound, "request_sha256": SEALED_REQUEST_SHA256,
        "baseline_commit": BASELINE, "proof_commit": PROOF, "producer": request["producer"],
        "admission_sha256": request["admission"]["sha256"],
        "sealed_preparer_sha256": request["sealed_preparer_sha256"],
        "input_files_sha256": before, "input_files_sha256_after": private_inputs(work),
        "candidate_review_sha256": file_sha(work / "render" / "candidate-render-review.json"),
        "preparer_log_sha256": file_sha(work / "preparer.log"), "preparer_exit_code": process.returncode,
        "metadata_paths": list(META), "all_other_candidate_files_unchanged": True,
        "remote_mutations": "none in build phase", "lean_invoked": False}
    write_json(work / "build-result.json", summary)
    print("EA06_CANDIDATE_BUILD_RESULT", file_sha(work / "build-result.json"), flush=True)


def export(work, control, bound, request, token):
    saved = parse(bounded(work / "build-result.json"))
    require(saved["schema"] == "ea06-disc-raw-hosted-candidate-build/v1"
            and saved["result"] == "exact-admitted-candidate-prepared"
            and saved["controller"] == bound and saved["request_sha256"] == SEALED_REQUEST_SHA256
            and saved["producer"] == request["producer"] and saved["proof_commit"] == PROOF
            and saved["baseline_commit"] == BASELINE and saved["preparer_exit_code"] == 0,
            "No completed build for this exact isolated controller")
    require(saved["input_files_sha256"] == saved["input_files_sha256_after"] == private_inputs(work),
            "Private verification inputs changed after build")
    require(file_sha(work / "render" / "candidate-render-review.json") == saved["candidate_review_sha256"]
            and file_sha(work / "preparer.log") == saved["preparer_log_sha256"],
            "Build result observations changed")
    result, current = verify_result(work, request)
    require(file_sha(work / "inputs" / "blob_primitive.py") == FIXED["blob_primitive.py"][1],
            "Reviewed publication primitive changed")
    spec = importlib.util.spec_from_file_location("ea06_candidate_blob_primitive", work / "inputs" / "blob_primitive.py")
    require(spec is not None and spec.loader is not None, "Cannot load pinned publication primitive")
    primitive = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(primitive)
    prefix = EVIDENCE + "candidate-" + bound["run"] + "-" + bound["attempt"] + "/"
    require(re.fullmatch(r"[0-9]+", bound["run"]) and re.fullmatch(r"[0-9]+", bound["attempt"]),
            "Invalid actual maintenance run identity")
    selected = {REPORT: work / "candidate" / REPORT}
    selected.update({name: work / "candidate" / name for name in META})
    selected[ARCHIVE] = work / "candidate" / ARCHIVE
    selected.update({prefix + name: work / "render" / name for name in RECEIPTS})
    for name in ("build-result.json", "materialized-files.json", "preparer.log"):
        selected[prefix + name] = work / name
    payloads = {}
    for name, path in selected.items():
        canonical(name)
        payloads[name] = bounded(path)
    require(len(payloads) == 18 and sum(map(len, payloads.values())) <= 64 * 1024**2,
            "Fixed candidate export bound differs")
    require(binding(control) == bound, "Controller changed before detached publication")
    opener = urllib.request.build_opener(primitive.NoRedirect())
    rows = []
    for name, data in payloads.items():
        git_blob = primitive.create_blob(opener, token, data)
        require(git_blob == oid(data), "Returned detached blob identity differs")
        rows.append({"path": name, "mode": "100644", "git_blob": git_blob,
                     "bytes": len(data), "sha256": sha(data)})
    require(binding(control) == bound and private_inputs(work) == saved["input_files_sha256"]
            and candidate_state(work) == current, "Complete publication boundary changed")
    for name, path in selected.items():
        require(bounded(path) == payloads[name], "Exported file changed during publication")
    index = {
        "schema": "ea06-disc-raw-hosted-candidate-export/v1", "repository": REPOSITORY,
        "baseline_commit": BASELINE, "proof_commit": PROOF, "producer": request["producer"],
        "maintenance_controller": bound, "request_sha256": SEALED_REQUEST_SHA256,
        "admission_sha256": request["admission"]["sha256"],
        "sealed_preparer_sha256": request["sealed_preparer_sha256"],
        "candidate_review_sha256": saved["candidate_review_sha256"], "files": rows,
        "metadata_changed_paths": list(META), "archive_preserved": True,
        "remote_mutations": "fixed repository POST /git/blobs only; no trees, commits, refs, push, status or PR operations",
        "acceptance": "none; exact candidate bytes only, final independent integration review required"}
    data = encoded(index)
    write(work / "export-index.json", data)
    git_blob = primitive.create_blob(opener, token, data)
    require(git_blob == oid(data), "Export index Git identity differs")
    print("EA06_CANDIDATE_EXPORT_INDEX", git_blob, flush=True)
    print(json.dumps({"index_sha256": sha(data), "files": len(rows), "acceptance": "none"}), flush=True)


def sanitized(error, token):
    message = str(error).replace(token, "<redacted>") if token else str(error)
    message = re.sub(r"https?://[^\s'\"<>]+", "<redacted-url>", message)
    return type(error).__name__ + ": " + message[:2000]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase", required=True, choices=("build", "export"))
    parser.add_argument("--control-dir", required=True, type=Path)
    parser.add_argument("--workdir", required=True, type=Path)
    args = parser.parse_args()
    require(not args.workdir.is_symlink(), "Symlink work directory")
    control, work = args.control_dir.resolve(), args.workdir.resolve()
    require(control != work and control not in work.parents and work not in control.parents,
            "Work directory must be disjoint from controller checkout")
    request_raw, request = sealed_request(control)
    bound = binding(control)
    token = os.environ.get("GH_TOKEN", "")
    require(token, "Missing scoped token")
    try:
        if args.phase == "build":
            build(work, control, bound, request_raw, request, token)
        else:
            require(work.is_dir(), "Missing completed candidate workspace")
            export(work, control, bound, request, token)
        return 0
    except Exception as error:
        if work.is_dir():
            try:
                write_json(work / ("failure-" + args.phase + ".json"), {
                    "phase": args.phase, "error": sanitized(error, token),
                    "baseline_commit": BASELINE, "proof_commit": PROOF, "acceptance": "none"})
            except Exception:
                pass
        print(sanitized(error, token), file=sys.stderr, flush=True)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
