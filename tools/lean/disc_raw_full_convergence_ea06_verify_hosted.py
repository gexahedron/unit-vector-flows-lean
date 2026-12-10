#!/usr/bin/env python3
"""Dormant exact-packet REST verifier and detached-blob exporter; no mathematical acceptance."""
import argparse
import base64
import datetime
import gzip
import hashlib
import importlib.util
import io
import json
import os
import pathlib
import re
import stat
import subprocess
import sys
import tarfile
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
API = "https://api.github.com/repos/" + REPOSITORY
BRANCH = "refs/heads/codex/ea06-disc-packet-verifier"
PROOF = "cf54ead3f85dcc25709e95a5079e4182fee5bf8a"
DONOR = "8dff0128950400292d98f16e584be93e058ac31e"
PRODUCER = "54980114c20a427bb8938b4cfd0ff940f9c6811e"
RUN = 48629908147
ATTEMPT = 1
HELPER = "tools/lean/disc_raw_full_convergence_ea06_verify_hosted.py"
WORKFLOW = ".github/workflows/disc-raw-full-convergence-ea06-packet-verifier.yml"
REQUEST = "docs/validation/disc-raw-full-convergence-ea06/research/hosted-verifier/sealed-request.json"
SEALED_REQUEST_SHA256 = "90d54b038de4e9d3b694c6672a411e71603734f9a171ec401b89fc95a3184b81"
PREFIX = "docs/validation/disc-raw-full-convergence-ea06/hosted-48629908147-attempt-1"
REPORT_PATH = "docs/validation/disc-raw-full-convergence-ea06/full-packet-verification-report.json.gz"
REST_CHECKER = "verify_disc_raw_packet_paper_repaired_rest.py"
REST_DRIVER = "run_paper_packet_verification_rest_once.py"
CHECKER_SHA = "d55210cc64a1ad04a3462eb3c5b66d09bb1b78621f50fb98220d096818f842e4"
DRIVER_SHA = "19f6bdaa7a596e8e1628e5fa08a23a6314224090a5532b5932bd7516a41d1280"
ORIGINAL_CHECKER_SHA = "2d797355024a2fb00686849de44aeea450eed803788782306b2315b3ec48a6c2"
CHECKER_PARTS = (
    "verify_disc_raw_packet_paper_repaired.py.part-001.txt",
    "verify_disc_raw_packet_paper_repaired.py.part-002.txt",
    "verify_disc_raw_packet_paper_repaired.py.part-003.txt",
)
MAX_MANIFEST = 16 * 1024 * 1024
MAX_ARCHIVE = 2 * 1024**3
MAX_OUTER = MAX_ARCHIVE + 17 * 1024 * 1024
MAX_BLOB = 16 * 1024 * 1024
MAX_EXPORT = 64 * 1024 * 1024
SOURCES = {
    "blob_primitive.py": ("aeabefff843cfd875ddc77cdf984a1b90e8a038f", "6670b17032ef09585df9544265dee5b0713edca1dd70dd2aa9121ffddab6e044", 27798),
    "verify_disc_raw_packet_paper_repaired.py.part-001.txt": ("6077935fefb1535b3270d3ab95567d68b1dd3928", "e1bd82581b54cb92ad2a7010c787d17e62933b712b8125f9e747ca257b8aa495", 29974),
    "verify_disc_raw_packet_paper_repaired.py.part-002.txt": ("237b30c566c62bcb1f15e1e6357a1eb1a0c47017", "26212e446160db28df572b56532822f4d6c6a44652f29a7871fbbd1a69c30e3b", 29964),
    "verify_disc_raw_packet_paper_repaired.py.part-003.txt": ("b2dbc2c44a1dcec35aced4e5d3596898e698841c", "cafc9593a38d7afd519a8942bb304a0e6f2d0d4698f7ba96d56f73ecea33e269", 24727),
    "packet-checker-source.json": ("b5c3f7bb1f299ef98a93c25a1b2c7eb27865c2cd", "7a94408608007c5eb047c1491f2b957e360e36fd791fd6b35c901e92f437241e", 7041),
    "run_paper_packet_verification_once.py": ("ef1c80ccd512abf52bd079dcfc10be219f0045df", "37e88687a82b859f09e5640c416033b8355fd2765548f30e5a82eee8559c2400", 5595),
    REST_DRIVER: ("7851e8d13f93087dacaa70023f2e75debda6c690", DRIVER_SHA, 5605),
    "finite_ledger_reader_paper_repaired.py": ("dae178c10b9fef231d96817a9f1d811b68501d8a", "aabce0beefae74fb7b725299c097bc7a2cc9dad9c670e993553f258f3b43de73", 13195),
    "finite-audit-review-criteria-paper-repaired.json": ("f1b9913e21f12ca1a8ea1afed27c136712b0a713", "d285557afe5271e820ff21f09aea32b70f77fa1b6803ac9f9efe834990e590d1", 22192),
    "rest-derivation.json": ("0b479367f8e49ca57cba88e11a932b364aacab99", "0ca58000f308301e60e139be7657dda1a82d444ded475e4689af7df9584b8eec", 4809),
}
CONTROLS = (
    "AGENTS.md", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
    "tools/lean/ci.py", "tools/lean/lean_gate.py", "tools/lean/local_ci.py",
    "ci/lean/contributions/disc-raw-full-convergence-ea06.json",
)
PUBLIC_INPUTS = {
    "acquisition-authority.json": "packet/acquisition-authority.json",
    "rest-transport.json": "rest-transport.json",
    "independent-run-api.json": "independent/run.json",
    "independent-artifacts-api.json": "independent/artifacts.json",
    "sealed-request.json": "sealed-request.json",
    "manifest.json": "packet/manifest.json",
    "evidence.sha256": "packet/evidence.sha256",
    "verification-invocation.json": "observation/verification-invocation.json",
    "verification-stdout.log": "observation/verification-stdout.log",
    "driver-stdout.log": "driver-stdout.log",
    "finite-ledger-reconciliation.json": "observation/verification-report.json.streamed/finite-ledger-reconciliation.json",
    "streamed-member-index.json": "observation/verification-report.json.streamed/index.json",
    "finite-audit.log": "observation/verification-report.json.streamed/finite-ledger-inputs/audit.log",
    "Audit.lean": "observation/verification-report.json.streamed/finite-ledger-inputs/Audit.lean",
    "ContractAudit.lean": "observation/verification-report.json.streamed/finite-ledger-inputs/ContractAudit.lean",
    "git-source-preparation.json": "git-source-preparation.json",
    "controller-binding.json": "controller-binding.json",
    "verification-observation.json": "verification-observation.json",
    "hosted-verifier.py": "controller/helper.py",
    "hosted-verifier-workflow.yml": "controller/workflow.yml",
}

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

def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def pairs(items):
    result = {}
    for key, value in items:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def bad_constant(value):
    raise ValueError("Nonfinite JSON number")

def parse(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=pairs, parse_constant=bad_constant)

def bounded(path, cap):
    require(path.is_file() and not path.is_symlink(), "Missing regular input: " + path.name)
    require(path.stat().st_size <= cap, "Input exceeds bound: " + path.name)
    with path.open("rb") as stream:
        data = stream.read(cap + 1)
    require(len(data) <= cap, "Input grew beyond bound")
    return data

def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not path.exists() and not path.is_symlink(), "Refusing to replace output")
    with path.open("xb") as stream:
        stream.write(data)

def write_json(path, value):
    write(path, (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode())

def clean_environment():
    env = dict(os.environ)
    for key in list(env):
        if key in {"GH_TOKEN", "GITHUB_TOKEN", "ACTIONS_RUNTIME_TOKEN",
                   "ACTIONS_ID_TOKEN_REQUEST_TOKEN", "ACTIONS_ID_TOKEN_REQUEST_URL"}:
            env.pop(key, None)
    env.update(GIT_TERMINAL_PROMPT="0", GIT_NO_REPLACE_OBJECTS="1",
               GIT_OPTIONAL_LOCKS="0", GIT_CONFIG_NOSYSTEM="1",
               GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_COUNT="0",
               PYTHONNOUSERSITE="1")
    return env

def git(repo, *args, data=None, lazy=False):
    env = clean_environment()
    if lazy:
        env.pop("GIT_NO_LAZY_FETCH", None)
    else:
        env["GIT_NO_LAZY_FETCH"] = "1"
    result = subprocess.run(["git", "--no-optional-locks", "-C", str(repo), *args],
                            input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            env=env, check=False)
    require(result.returncode == 0, "Git preparation failed: " + args[0] + ": "
            + result.stderr.decode("utf-8", errors="replace")[-4000:])
    require(len(result.stdout) <= 16 * 1024 * 1024, "Git output exceeds bound")
    return result.stdout

def binding(control):
    require(os.environ.get("GITHUB_ACTIONS") == "true", "Actions environment required")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong repository")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "Wrong event")
    require(os.environ.get("GITHUB_REF") == BRANCH, "Wrong maintenance branch")
    head = git(control, "rev-parse", "HEAD").decode().strip()
    require(re.fullmatch(r"[0-9a-f]{40}", head) is not None
            and head == os.environ.get("GITHUB_SHA"), "Controller checkout differs")
    urls = git(control, "remote", "get-url", "--all", "origin").decode().splitlines()
    require(len(urls) == 1 and urls[0] in {
        "https://github.com/" + REPOSITORY, "https://github.com/" + REPOSITORY + ".git"},
        "Wrong controller origin")
    files = {}
    for name in (HELPER, WORKFLOW, REQUEST):
        path = control / name
        data = bounded(path, 128 * 1024)
        row = git(control, "ls-tree", "-z", "HEAD", "--", name)
        expected = ("100644 blob " + oid(data) + "\t" + name + "\0").encode()
        require(row == expected, "Controller file differs from its Git blob")
        files[name] = {"bytes": len(data), "sha256": sha(data), "git_blob": oid(data)}
    require(pathlib.Path(__file__).resolve() == (control / HELPER).resolve(),
            "Unexpected running helper")
    return {"controller_commit": head, "repository": REPOSITORY, "branch": BRANCH,
            "run_id": os.environ.get("GITHUB_RUN_ID"),
            "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"), "files": files}

class NoFollow(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, response, code, message, headers, new_url):
        return None

def api_get(opener, token, url, cap):
    require(url.startswith(API + "/git/blobs/"), "Unexpected API read endpoint")
    request = urllib.request.Request(url, headers={
        "Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "ea06-packet-verifier"})
    with opener.open(request, timeout=90) as response:
        require(response.status == 200, "Git blob GET failed")
        body = response.read(cap + 1)
    require(len(body) <= cap, "Git blob API response exceeds bound")
    return parse(body)

def get_blob(opener, token, identity, digest, size):
    require(re.fullmatch(r"[0-9a-f]{40}", identity) is not None
            and re.fullmatch(r"[0-9a-f]{64}", digest) is not None,
            "Unsealed source/snapshot identity")
    require(type(size) is int and 0 < size <= MAX_BLOB, "Invalid source/snapshot size")
    result = api_get(opener, token, API + "/git/blobs/" + identity, 2 * size + 16384)
    require(result.get("encoding") == "base64", "Unexpected Git blob encoding")
    encoded = "".join(result["content"].split())
    data = base64.b64decode(encoded, validate=True)
    require(len(data) == size == result["size"] and sha(data) == digest
            and oid(data) == identity == result["sha"], "Git blob bytes differ")
    return data

def request_snapshots(request, opener, token, work):
    require(set(request) == {"schema", "enabled", "proof_commit", "controller_commit",
                            "run_id", "attempt", "artifact", "independent_api"},
            "Unexpected sealed request fields")
    require(request["schema"] == "ea06-disc-raw-hosted-verifier-request/v1"
            and request["enabled"] is True and request["proof_commit"] == PROOF
            and request["controller_commit"] == PRODUCER
            and request["run_id"] == RUN and request["attempt"] == ATTEMPT,
            "Sealed request producer differs")
    require(set(request["artifact"]) == {"id", "bytes", "sha256"}, "Unexpected artifact fields")
    artifact_pin = request["artifact"]
    require(type(artifact_pin["id"]) is int and artifact_pin["id"] > 0
            and type(artifact_pin["bytes"]) is int
            and 0 < artifact_pin["bytes"] <= MAX_OUTER
            and re.fullmatch(r"[0-9a-f]{64}", artifact_pin["sha256"]) is not None,
            "Final artifact is not sealed")
    urls = {"run": API + "/actions/runs/" + str(RUN) + "/attempts/" + str(ATTEMPT),
            "artifacts": API + "/actions/runs/" + str(RUN) + "/artifacts?per_page=100"}
    require(set(request["independent_api"]) == set(urls), "Missing independent API snapshots")
    snapshots = {}
    for name, url in urls.items():
        entry = request["independent_api"][name]
        require(set(entry) == {"source_url", "method", "git_blob", "sha256", "bytes"}
                and entry["source_url"] == url and entry["method"] == "github_fetch",
                "Independent connector snapshot provenance differs")
        data = get_blob(opener, token, entry["git_blob"], entry["sha256"], entry["bytes"])
        write(work / "independent" / (name + ".json"), data)
        snapshots[name] = parse(data)
    run = snapshots["run"]
    require(run["id"] == RUN and run["run_attempt"] == ATTEMPT
            and run["head_sha"] == PRODUCER and run["status"] == "completed"
            and run["conclusion"] == "success" and run["event"] == "push"
            and run["head_branch"] == "codex/ea06-disc-paper-validation"
            and run["path"] == ".github/workflows/disc-raw-full-convergence-ea06.yml"
            and run["repository"]["full_name"] == REPOSITORY
            and run["head_repository"]["full_name"] == REPOSITORY,
            "Independent producer snapshot is not the successful fixed run")
    listed = snapshots["artifacts"]
    require(type(listed["total_count"]) is int and 0 < listed["total_count"] <= 100
            and listed["total_count"] == len(listed["artifacts"]),
            "Artifact list is incomplete or too large")
    matches = [a for a in listed["artifacts"] if a["id"] == artifact_pin["id"]]
    require(len(matches) == 1, "Missing or duplicate final artifact")
    artifact = matches[0]
    require(artifact["name"] == "disc-raw-full-convergence-ea06-raw-" + str(RUN) + "-" + str(ATTEMPT)
            and artifact["expired"] is False and artifact["workflow_run"]["id"] == RUN
            and artifact["workflow_run"]["head_sha"] == PRODUCER
            and artifact["workflow_run"]["repository_id"] == 1477884363
            and artifact["workflow_run"]["head_repository_id"] == 1477884363
            and artifact["size_in_bytes"] == artifact_pin["bytes"]
            and artifact["digest"] == "sha256:" + artifact_pin["sha256"],
            "Independent final artifact identity differs")
    return run, artifact, urls

def acquire(opener, token, artifact, work):
    url = API + "/actions/artifacts/" + str(artifact["id"]) + "/zip"
    request = urllib.request.Request(url, headers={
        "Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "ea06-packet-verifier"})
    started = utc()
    try:
        response = opener.open(request, timeout=90)
    except urllib.error.HTTPError as error:
        require(error.code == 302, "Artifact API did not return the required redirect")
        location = error.headers.get("Location", "")
        error.close()
    else:
        response.close()
        raise RuntimeError("Artifact API did not return the required redirect")
    parsed = urllib.parse.urlsplit(location)
    require(parsed.scheme == "https" and parsed.hostname and parsed.port in (None, 443)
            and parsed.username is None and parsed.password is None and not parsed.fragment,
            "Unsafe artifact redirect")
    # No Authorization header, cookies, or redirect-following handler is shared.
    unsigned = urllib.request.build_opener(NoFollow())
    output = work / "packet" / "artifact.zip"
    output.parent.mkdir(parents=True, exist_ok=True)
    digest = hashlib.sha256()
    count = 0
    request = urllib.request.Request(location, headers={"User-Agent": "ea06-packet-verifier"})
    with unsigned.open(request, timeout=180) as response, output.open("xb") as target:
        require(response.status == 200, "Unsigned artifact download failed")
        if response.headers.get("Content-Length") is not None:
            require(int(response.headers["Content-Length"]) == artifact["size_in_bytes"],
                    "Artifact Content-Length differs")
        while chunk := response.read(1024 * 1024):
            count += len(chunk)
            require(count <= artifact["size_in_bytes"] <= MAX_OUTER,
                    "Artifact download exceeds pinned size")
            target.write(chunk)
            digest.update(chunk)
    require(count == artifact["size_in_bytes"]
            and "sha256:" + digest.hexdigest() == artifact["digest"],
            "Actual REST artifact bytes differ")
    return {"schema": "ea06-disc-raw-rest-transport/v1", "api_url": url,
            "method": "github_actions_rest_artifact_download", "artifact_id": artifact["id"],
            "authenticated_api_status": 302, "separate_unsigned_https_status": 200,
            "redirect_url_retained": False, "bytes": count, "sha256": digest.hexdigest(),
            "started_utc": started, "finished_utc": utc(), "acceptance": "none"}

def unpack_zip(work):
    packet = work / "packet"
    limits = {"evidence.tar.gz": MAX_ARCHIVE, "manifest.json": MAX_MANIFEST,
              "evidence.sha256": 1024}
    with zipfile.ZipFile(packet / "artifact.zip") as archive:
        members = archive.infolist()
        require(len(members) == 3 and {i.filename for i in members} == set(limits),
                "Outer ZIP is not the exact three-member packet")
        require(sum(i.file_size for i in members) <= MAX_ARCHIVE + MAX_MANIFEST + 1024,
                "ZIP member sum exceeds bound")
        for member in members:
            require(not member.is_dir() and not member.flag_bits & 1
                    and stat.S_IFMT(member.external_attr >> 16) in (0, stat.S_IFREG)
                    and 0 <= member.file_size <= limits[member.filename],
                    "Unsafe or oversized ZIP member")
            count = 0
            with archive.open(member) as source, (packet / member.filename).open("xb") as target:
                while chunk := source.read(1024 * 1024):
                    count += len(chunk)
                    require(count <= member.file_size, "ZIP member expanded beyond header")
                    target.write(chunk)
            require(count == member.file_size, "Short ZIP member")
    archive_sha = file_sha(packet / "evidence.tar.gz")
    require(bounded(packet / "evidence.sha256", 1024).decode("ascii").split()
            == [archive_sha, "evidence.tar.gz"], "Archive checksum differs")
    return parse(bounded(packet / "manifest.json", MAX_MANIFEST))

def prepare_sources(opener, token, work):
    sources = work / "sources"
    for name, (identity, digest, size) in SOURCES.items():
        write(sources / name, get_blob(opener, token, identity, digest, size))
    original = b"".join(bounded(sources / name, 30000) for name in CHECKER_PARTS)
    require(len(original) == 84665 and sha(original) == ORIGINAL_CHECKER_SHA,
            "Original checker source differs")
    old = b'"github_download_workflow_artifact"'
    new = b'"github_actions_rest_artifact_download"'
    require(original.count(old) == 1, "REST derivation occurrence count differs")
    derived = original.replace(old, new)
    require(len(derived) == 84669 and sha(derived) == CHECKER_SHA,
            "REST checker differs from exact one-literal derivative")
    write(sources / "verify_disc_raw_packet_paper_repaired.py", original)
    write(sources / REST_CHECKER, derived)
    previous = bounded(sources / "run_paper_packet_verification_once.py", 6000)
    require(previous.count(b"verify_disc_raw_packet_paper_repaired.py") == 2
            and previous.count(ORIGINAL_CHECKER_SHA.encode()) == 1,
            "Driver derivation occurrence counts differ")
    driver = previous.replace(b"verify_disc_raw_packet_paper_repaired.py", REST_CHECKER.encode())
    driver = driver.replace(ORIGINAL_CHECKER_SHA.encode(), CHECKER_SHA.encode())
    require(driver == bounded(sources / REST_DRIVER, 6000) and sha(driver) == DRIVER_SHA,
            "REST driver is not the exact filename/hash derivative")
    for name in (REST_CHECKER, REST_DRIVER, "finite_ledger_reader_paper_repaired.py"):
        compile(bounded(sources / name, 128 * 1024).decode("utf-8"), name, "exec")
    return sources

def prefetch_git(work, manifest):
    name = "control/source-graph.json"
    row = manifest["files"][name]
    require(set(row) == {"bytes", "sha256"} and type(row["bytes"]) is int
            and 0 < row["bytes"] <= MAX_MANIFEST, "Invalid bounded graph manifest entry")
    graph_bytes = None
    scanned_bytes, scanned_members = 0, 0
    with tarfile.open(work / "packet" / "evidence.tar.gz", mode="r|gz") as archive:
        for member in archive:
            scanned_members += 1
            scanned_bytes += member.size
            require(scanned_members <= 20000 and 0 <= member.size
                    and scanned_bytes <= 8 * 1024**3 + MAX_MANIFEST,
                    "Graph prefetch exceeds raw packet bounds")
            if member.name == name:
                require(member.isreg() and member.size == row["bytes"], "Graph tar member differs")
                source = archive.extractfile(member)
                require(source is not None, "Graph member has no data")
                graph_bytes = source.read(MAX_MANIFEST + 1)
                break
    require(graph_bytes is not None and len(graph_bytes) == row["bytes"]
            and sha(graph_bytes) == row["sha256"], "Graph bytes differ from actual packet manifest")
    graph = parse(graph_bytes)
    modules = graph["modules"]
    require(graph["proof_commit"] == PROOF and isinstance(modules, dict)
            and len(modules) == 2945, "Prefetch graph scope differs")
    paths = set(CONTROLS)
    for module in modules:
        require(re.fullmatch(r"JainFirst(?:\.[A-Za-z_][A-Za-z_0-9']*)*", module) is not None,
                "Unsafe project module")
        paths.add(module.replace(".", "/") + ".lean")
    require(len(paths) == 2953, "Prefetch source count differs")
    repo = work / "source.git"
    result = subprocess.run(["git", "init", "--bare", str(repo)], env=clean_environment(),
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    require(result.returncode == 0, "Bare Git initialization failed")
    git(repo, "remote", "add", "origin", "https://github.com/" + REPOSITORY + ".git")
    git(repo, "config", "remote.origin.promisor", "true")
    git(repo, "config", "remote.origin.partialclonefilter", "blob:none")
    git(repo, "fetch", "--no-tags", "--depth=1", "--filter=blob:none",
        "--no-write-fetch-head", "origin", PROOF, DONOR, lazy=True)
    tree = git(repo, "ls-tree", "-r", "-z", PROOF)
    found = {}
    for entry in tree.split(b"\0"):
        if not entry:
            continue
        header, raw_path = entry.split(b"\t", 1)
        path = raw_path.decode("utf-8")
        if path in paths:
            mode, kind, identity = header.decode("ascii").split()
            require(mode in ("100644", "100755") and kind == "blob"
                    and re.fullmatch(r"[0-9a-f]{40}", identity) is not None,
                    "Unexpected source Git mode/type")
            found[path] = {"mode": mode, "git_blob": identity}
    require(set(found) == paths, "Pinned proof tree omits source inputs")
    identities = sorted({entry["git_blob"] for entry in found.values()})
    git(repo, "fetch", "--no-tags", "--no-write-fetch-head", "--stdin", "origin",
        data=("\n".join(identities) + "\n").encode(), lazy=True)
    checked = git(repo, "cat-file", "--batch-check",
                  data=("\n".join(identities) + "\n").encode()).decode().splitlines()
    require(len(checked) == len(identities), "Missing prefetched Git object")
    for expected, actual in zip(identities, checked):
        fields = actual.split()
        require(len(fields) == 3 and fields[0] == expected and fields[1] == "blob"
                and int(fields[2]) <= MAX_BLOB, "Prefetched object differs")
    git(repo, "ls-tree", "-r", "-z", DONOR)
    write_json(work / "git-source-preparation.json",
               {"proof_commit": PROOF, "donor_commit": DONOR, "source_count": len(found),
                "source_blobs": found, "graph_sha256": sha(graph_bytes),
                "scope": "source-object preparation only; the complete checker independently validates all identities"})
    return repo

def collect_outputs(work, control, bound, sources, driver_exit):
    output = work / "observation"
    report_path = output / "verification-report.json"
    invocation = parse(bounded(output / "verification-invocation.json", MAX_BLOB))
    report_bytes = bounded(report_path, MAX_EXPORT)
    report = parse(report_bytes)
    require(driver_exit == 0 and invocation["exit_code"] == 0
            and invocation["input_boundary_stable"] is True
            and invocation["report_identity_matches"] is True
            and invocation["verifier_sha256"] == CHECKER_SHA
            and invocation["invocation_driver_sha256"] == DRIVER_SHA
            and invocation["invocation_driver_sha256_after"] == DRIVER_SHA
            and invocation["report_sha256"] == sha(report_bytes),
            "Actual verifier invocation is not successful and stable")
    require(report["proof_commit"] == PROOF and report["controller_commit"] == PRODUCER
            and report["hosted_run"] == RUN and report["attempt"] == ATTEMPT
            and report["review_script_sha256"] == CHECKER_SHA
            and report["input_boundary_stable"] is True,
            "Actual report producer/source binding differs")
    side = output / "verification-report.json.streamed"
    require(file_sha(side / "finite-ledger-reconciliation.json")
            == report["finite_ledger_report_sha256"]
            == invocation["finite_ledger_report_sha256"]
            and file_sha(side / "index.json") == report["streamed_member_index_sha256"]
            == invocation["streamed_member_index_sha256"], "Complete side reports differ")
    require(binding(control) == bound, "Controller bytes changed during verification")
    for path, expected in invocation["input_files_sha256"].items():
        require(file_sha(pathlib.Path(path)) == expected, "Verified input changed before publication")
    require(invocation["input_files_sha256"] == invocation["input_files_sha256_after"]
            == report["immutable_input_files_sha256"], "Complete verified input maps differ")
    compressed = gzip.compress(report_bytes, compresslevel=9, mtime=0)
    require(gzip.decompress(compressed) == report_bytes, "Lossless report compression failed")
    write(work / "public" / "full-packet-verification-report.json.gz", compressed)
    write_json(work / "verification-observation.json", {
        "schema": "ea06-disc-raw-hosted-verification-observation/v1",
        "proof_commit": PROOF, "controller_commit": PRODUCER, "run_id": RUN, "attempt": ATTEMPT,
        "checker_sha256": CHECKER_SHA, "driver_sha256": DRIVER_SHA,
        "driver_exit_code": driver_exit, "report_bytes": len(report_bytes),
        "report_sha256": sha(report_bytes), "report_gzip_bytes": len(compressed),
        "report_gzip_sha256": sha(compressed),
        "finite_ledger_report_sha256": report["finite_ledger_report_sha256"],
        "streamed_member_index_sha256": report["streamed_member_index_sha256"],
        "acceptance": "none; mechanical reconciliation only; independent original-contract review remains mandatory"})
    public = {REPORT_PATH: work / "public" / "full-packet-verification-report.json.gz"}
    for name, relative in PUBLIC_INPUTS.items():
        data = bounded(work / relative, MAX_BLOB)
        target = work / "public" / name
        write(target, data)
        public[PREFIX + "/" + name] = target
    source_names = sorted(set(SOURCES) | {REST_CHECKER, "verify_disc_raw_packet_paper_repaired.py"})
    for name in source_names:
        data = bounded(sources / name, MAX_BLOB)
        target = work / "public" / "sources" / name
        write(target, data)
        public[PREFIX + "/sources/" + name] = target
    return public

def publish_blobs(work, control, bound, public, sources, token):
    primitive_path = sources / "blob_primitive.py"
    require(file_sha(primitive_path) == SOURCES["blob_primitive.py"][1],
            "Reviewed blob primitive changed")
    spec = importlib.util.spec_from_file_location("ea06_reviewed_blob_primitive", primitive_path)
    require(spec is not None and spec.loader is not None, "Cannot load reviewed blob primitive")
    primitive = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(primitive)
    expected = {REPORT_PATH} | {PREFIX + "/" + name for name in PUBLIC_INPUTS}
    expected |= {PREFIX + "/sources/" + name for name in
                 set(SOURCES) | {REST_CHECKER, "verify_disc_raw_packet_paper_repaired.py"}}
    require(set(public) == expected, "Detached export inventory is not the fixed complete set")
    payloads = {}
    for path, source in public.items():
        require(path == REPORT_PATH or path.startswith(PREFIX + "/"), "Export path escaped own prefix")
        payloads[path] = bounded(source, MAX_BLOB)
    require(sum(map(len, payloads.values())) <= MAX_EXPORT, "Complete export exceeds finite bound")
    require(binding(control) == bound, "Controller differs before first blob write")
    opener = urllib.request.build_opener(primitive.NoRedirect())
    records = []
    for path in sorted(payloads):
        data = payloads[path]
        identity = primitive.create_blob(opener, token, data)
        require(identity == oid(data), "Blob primitive returned a different identity")
        records.append({"path": path, "mode": "100644", "git_blob": identity,
                        "bytes": len(data), "sha256": sha(data)})
    require(binding(control) == bound, "Controller changed during detached export")
    for path, source in public.items():
        require(bounded(source, MAX_BLOB) == payloads[path], "Public bytes changed during export")
    index = {"schema": "ea06-disc-raw-hosted-verification-export/v1", "repository": REPOSITORY,
             "proof_commit": PROOF, "controller_commit": PRODUCER, "run_id": RUN,
             "attempt": ATTEMPT, "transport_controller": bound,
             "sealed_request_sha256": SEALED_REQUEST_SHA256, "files": records,
             "acceptance": "none; detached evidence blobs only; root controls independent review and attachment",
             "remote_mutations": "fixed repository POST /git/blobs only; no trees, commits, refs or status changes"}
    data = (json.dumps(index, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()
    write(work / "public" / "export-index.json", data)
    identity = primitive.create_blob(opener, token, data)
    require(identity == oid(data), "Export index Git identity differs")
    print("EA06_PACKET_VERIFICATION_EXPORT_INDEX " + identity, flush=True)
    print(json.dumps({"index_sha256": sha(data), "files": len(records),
                      "acceptance": "none"}, sort_keys=True), flush=True)

def sanitized(error, token):
    message = str(error).replace(token, "<redacted>") if token else str(error)
    message = re.sub(r"https?://[^\s'\"<>]+", "<redacted-url>", message)
    message = re.sub(r"(?i)bearer\s+\S+", "Bearer <redacted>", message)
    return type(error).__name__ + ": " + message[:2000]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--control-dir", required=True, type=pathlib.Path)
    parser.add_argument("--workdir", required=True, type=pathlib.Path)
    args = parser.parse_args()
    control, work = args.control_dir.resolve(), args.workdir.resolve()
    require(work != control and control not in work.parents and work not in control.parents,
            "Work directory must be disjoint from controller checkout")
    require(not work.exists() and not work.is_symlink(), "Work directory already exists")
    require(re.fullmatch(r"[0-9a-f]{64}", SEALED_REQUEST_SHA256) is not None,
            "UNSEALED: no acquisition or export is authorized")
    request_bytes = bounded(control / REQUEST, 128 * 1024)
    require(sha(request_bytes) == SEALED_REQUEST_SHA256, "Sealed request bytes differ")
    request = parse(request_bytes)
    require(request.get("enabled") is True, "Request remains disabled")
    bound = binding(control)
    token = os.environ.get("GH_TOKEN", "")
    require(token, "Missing scoped GitHub token")
    work.mkdir(parents=True, exist_ok=False)
    try:
        write(work / "sealed-request.json", request_bytes)
        write(work / "controller" / "helper.py", bounded(control / HELPER, 128 * 1024))
        write(work / "controller" / "workflow.yml", bounded(control / WORKFLOW, 128 * 1024))
        write_json(work / "controller-binding.json", bound)
        opener = urllib.request.build_opener(NoFollow())
        run, artifact, urls = request_snapshots(request, opener, token, work)
        transport = acquire(opener, token, artifact, work)
        write_json(work / "rest-transport.json", transport)
        authority = {"schema": "jain-disc-raw-ea06-authenticated-github-acquisition/v1",
                     "source_urls": urls, "run": run, "artifact": artifact,
                     "download": {"artifact_id": artifact["id"],
                                  "method": "github_actions_rest_artifact_download"},
                     "independent_api_snapshots": request["independent_api"],
                     "rest_transport_sha256": file_sha(work / "rest-transport.json")}
        write_json(work / "packet" / "acquisition-authority.json", authority)
        manifest = unpack_zip(work)
        sources = prepare_sources(opener, token, work)
        repo = prefetch_git(work, manifest)
        env = clean_environment()
        env["GIT_NO_LAZY_FETCH"] = "1"
        command = [sys.executable, str(sources / REST_DRIVER),
                   "--packet-dir", str(work / "packet"), "--git-repo", str(repo),
                   "--output-dir", str(work / "observation")]
        with (work / "driver-stdout.log").open("xb") as log:
            result = subprocess.run(command, env=env, cwd=work, stdout=log,
                                    stderr=subprocess.STDOUT, check=False)
        require(result.returncode == 0, "Actual complete verifier driver failed")
        public = collect_outputs(work, control, bound, sources, result.returncode)
        publish_blobs(work, control, bound, public, sources, token)
        return 0
    except Exception as error:
        try:
            write_json(work / "failure.json", {"schema": "ea06-disc-raw-hosted-verifier-failure/v1",
                       "finished_utc": utc(), "proof_commit": PROOF,
                       "controller_commit": PRODUCER, "run_id": RUN, "attempt": ATTEMPT,
                       "error": sanitized(error, token), "acceptance": "none"})
        except Exception:
            print("Failure receipt could not be written", file=sys.stderr, flush=True)
        print(sanitized(error, token), file=sys.stderr, flush=True)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
