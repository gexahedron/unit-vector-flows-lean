#!/usr/bin/env python3
"""Read-only, fixed-run receipt verification. No Lean execution or repository writes."""
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import tarfile
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
PROOF = "81d9697f6d02c234f5907fb48046206e0801633a"
CHECKOUT = "693c0d56ffee1eaa3f82c4e4523f1a838dcfa97b"
BASE = "61607d9d81dc6be81a988d753e797a2e6d5eaa59"
RUN_ID, ATTEMPT, JOB_ID = 48523338154, 1, 149071509561
ARTIFACT_ID, ZIP_BYTES = 16393787805, 2553599908
ZIP_SHA = "c8d7123850147b9a7d71499febe33d501ee8d8e00bd3ea661cf300bf70d353a8"
TAR_SHA = "785292d79b1bc6e9d0f78b784448b5f5c8f1c42302452f4f19d86c3fd43e7476"
TAR_BYTES, MEMBER_COUNT = 2553599550, 77525
ABI = "46bc52e7df9951794fac271d46a5013a"
COMPILER_SHA = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
TAG = "1796898028614670363"
PREFIX = "/home/runner/work/unit-vector-flows-lean/unit-vector-flows-lean"
STATE = PREFIX + "/.lean-ci"
FRESH = STATE + "/runs/" + TAG + "/strict/"
ORIGIN = "JainFirst.Unconditional.Gluing.CompactEscape"
AUDIT = ORIGIN + "Audit"
HEAD = "JainFirst.Unconditional.CompactEscape.eventually_not_mem_of_no_convergent_subsequence"
ROOTS = [ORIGIN, AUDIT]
SOURCES = {
    ORIGIN: "03a5c47331dfb03da7dc4849bba69f8b780dda04674853682ce4f7ebea39414f",
    AUDIT: "252d12bb7da4bd6125634fced8f701cf32be9506ba4ece5ddfd757c4670bb13a",
}
CONFIG = {
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
}
BLOBS = {
    "JainFirst/Unconditional/Gluing/CompactEscape.lean": "0517daed2e774baf8b6f9f265f1c778604620747",
    "JainFirst/Unconditional/Gluing/CompactEscapeAudit.lean": "248f1086fb3b5f47d21df476bf249d1a8e57d5e1",
    "ci/lean/contributions/generic-compact-escape-23c584.json": "26ae180269098986ff9bf09a9314c6fbaeeb8f77",
    "tools/lean/ci.py": "e54aab6a61d786c96d0ea94301f92240e4296ae5",
    "tools/lean/lean_gate.py": "6ca3bf0ddf9629f721a4c1c494534d33da641d4b",
    ".github/workflows/lean-ci.yml": "d752b461f36e8ae883fd45f6b03cb2c743ed498a",
    "docs/validation/generic-compact-escape-23c584/original-action.json": "f70ded5557890afad9586cf76ed2c4e6102a3233",
}
EXPECTED_TYPE = "∀ {X : Type u_1} [inst : TopologicalSpace.{u_1} X] [@FirstCountableTopology.{u_1} X inst] (c : NNReal → X), (∀ (t : Nat → NNReal), @Filter.Tendsto.{0, 0} Nat NNReal t (@Filter.atTop.{0} Nat Nat.instPreorder) (@Filter.atTop.{0} NNReal (@PartialOrder.toPreorder.{0} NNReal NNReal.instPartialOrder)) → ∀ (φ : Nat → Nat), @StrictMono.{0, 0} Nat Nat Nat.instPreorder Nat.instPreorder φ → ∀ (x : X), Not (@Filter.Tendsto.{0, u_1} Nat X (fun (n : Nat) => c (t (φ n))) (@Filter.atTop.{0} Nat Nat.instPreorder) (@nhds.{u_1} X inst x))) → ∀ (K : Set.{u_1} X), @IsCompact.{u_1} X inst K → @Filter.Eventually.{0} NNReal (fun (t : NNReal) => c t ∉ K) (@Filter.atTop.{0} NNReal (@PartialOrder.toPreorder.{0} NNReal NNReal.instPartialOrder))"
OUT = Path(os.environ["RUNNER_TEMP"]) / "compact-escape-evidence"
OUT.mkdir(parents=True, exist_ok=False)
TOKEN = os.environ["GH_TOKEN"]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


OPENER = urllib.request.build_opener(NoRedirect())


def api_request(path):
    require(path.startswith("/repos/" + REPO + "/"), "API request escaped fixed repository")
    return urllib.request.Request(
        "https://api.github.com" + path,
        headers={"Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "compact-escape-evidence-23c584"},
    )


def api(path):
    with OPENER.open(api_request(path), timeout=60) as response:
        return json.load(response)


def source(path, ref):
    data = api("/repos/" + REPO + "/contents/" + path + "?ref=" + ref)
    require(data["encoding"] == "base64", "Unexpected source encoding: " + path)
    raw = base64.b64decode(data["content"], validate=False)
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    require(blob == data["sha"], "Git blob content mismatch: " + path)
    return raw, blob


run = api(f"/repos/{REPO}/actions/runs/{RUN_ID}")
job = api(f"/repos/{REPO}/actions/jobs/{JOB_ID}")
artifact = api(f"/repos/{REPO}/actions/artifacts/{ARTIFACT_ID}")
require(run["repository"]["full_name"] == REPO and run["id"] == RUN_ID, "Wrong producer")
require(run["status"] == "completed" and run["conclusion"] == "success", "Producer not successful")
require(run["run_attempt"] == ATTEMPT and run["event"] == "pull_request", "Wrong producer attempt/event")
require(run["head_sha"] == PROOF and run["head_branch"] == "codex/23c584-compact-escape", "Wrong proof head")
require(run["path"] == ".github/workflows/lean-ci.yml" and run["workflow_id"] == 444060126, "Wrong workflow")
require(job["id"] == JOB_ID and job["run_id"] == RUN_ID and job["conclusion"] == "success", "Wrong job")
require(any(s["name"] == "Incremental build and scoped fresh checks" and s["conclusion"] == "success"
            for s in job["steps"]), "Fresh check step did not pass")
require(artifact["id"] == ARTIFACT_ID and artifact["name"] == "lean-checkpoint-1", "Wrong artifact")
require(not artifact["expired"] and artifact["size_in_bytes"] == ZIP_BYTES, "Artifact size/expiry differs")
require(artifact["digest"] == "sha256:" + ZIP_SHA, "Provider ZIP digest differs")
require(artifact["workflow_run"]["id"] == RUN_ID and artifact["workflow_run"]["head_sha"] == PROOF,
        "Artifact producer binding differs")
for name, data in [("run", run), ("job", job), ("artifact", artifact)]:
    write_json(OUT / "metadata" / (name + ".json"), data)

bindings = {}
for path in sorted(set(BLOBS) | set(CONFIG)):
    raw, blob = source(path, CHECKOUT)
    proof_raw, proof_blob = source(path, PROOF)
    require(raw == proof_raw and blob == proof_blob, "PR merge changed owned/configuration source: " + path)
    if path in BLOBS:
        require(blob == BLOBS[path], "Pinned source blob differs: " + path)
    if path in CONFIG:
        require(sha(raw) == CONFIG[path], "Pinned configuration differs: " + path)
    target = OUT / "proof-source" / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(raw)
    bindings[path] = {"git_blob": blob, "sha256": sha(raw), "bytes": len(raw)}
for module, expected in SOURCES.items():
    require(bindings[module.replace(".", "/") + ".lean"]["sha256"] == expected, "Owned source hash differs")
write_json(OUT / "source-bindings.json", bindings)

archive = Path(os.environ["RUNNER_TEMP"]) / "compact-escape-provider.zip"
try:
    response = OPENER.open(api_request(f"/repos/{REPO}/actions/artifacts/{ARTIFACT_ID}/zip"), timeout=60)
    response.close()
    raise RuntimeError("Expected artifact redirect")
except urllib.error.HTTPError as error:
    require(error.code in (301, 302, 303, 307, 308), "Artifact redirect failed")
    signed_url = error.headers["Location"]
parsed = urllib.parse.urlparse(signed_url)
require(parsed.scheme == "https" and parsed.hostname is not None, "Unsafe artifact location")
# The GitHub token is deliberately absent from the redirected request.
h, size = hashlib.sha256(), 0
with urllib.request.urlopen(signed_url, timeout=60) as response, archive.open("wb") as target:
    while block := response.read(1024 * 1024):
        size += len(block)
        require(size <= ZIP_BYTES, "Artifact download exceeds pinned size")
        h.update(block)
        target.write(block)
require(size == ZIP_BYTES and h.hexdigest() == ZIP_SHA, "Artifact ZIP bytes failed provider binding")
print("COMPACT_ESCAPE_PROVIDER_VERIFIED " + ZIP_SHA, flush=True)


class HashReader:
    def __init__(self, stream):
        self.stream, self.digest, self.bytes = stream, hashlib.sha256(), 0
    def read(self, size=-1):
        block = self.stream.read(size)
        self.digest.update(block)
        self.bytes += len(block)
        return block


progress_prefix = "runs/" + TAG + "/"
seen, expected, marker = set(), None, None
selected_bytes, unpacked = 0, 0
with zipfile.ZipFile(archive) as outer:
    require(set(outer.namelist()) == {"checkpoint.tar.gz", "checkpoint.sha256"}
            and len(outer.namelist()) == 2, "Unexpected ZIP membership")
    require(outer.getinfo("checkpoint.sha256").file_size < 1024, "Oversized checksum text")
    require(outer.read("checkpoint.sha256").decode().split() == [TAR_SHA, "checkpoint.tar.gz"],
            "Inner checksum differs from pinned producer log")
    require(outer.getinfo("checkpoint.tar.gz").file_size == TAR_BYTES, "Inner size differs")
    with outer.open("checkpoint.tar.gz") as inner:
        reader = HashReader(inner)
        with tarfile.open(fileobj=reader, mode="r|gz") as tar:
            for info in tar:
                parts = PurePosixPath(info.name).parts
                require(info.isfile() and parts and not info.name.startswith("/")
                        and ".." not in parts and "." not in parts, "Unsafe checkpoint member")
                require(info.name not in seen, "Duplicate checkpoint member")
                seen.add(info.name)
                unpacked += info.size
                require(unpacked <= 64 * 1024**3, "Checkpoint exceeds unchanged 64GiB limit")
                body = tar.extractfile(info)
                require(body is not None, "Missing regular member body")
                if info.name == "checkpoint.json":
                    require(expected is None and len(seen) == 1 and info.size <= 32 * 1024**2,
                            "Invalid marker position/size")
                    raw = body.read()
                    marker = json.loads(raw)
                    expected = marker["files_sha256"]
                    require(len(expected) == MEMBER_COUNT, "Checkpoint inventory count differs")
                    (OUT / "metadata" / "checkpoint.json").write_bytes(raw)
                    continue
                require(expected is not None and info.name in expected, "Unlisted checkpoint member")
                require(info.name.startswith("cache/" + ABI + "/") or info.name.startswith(progress_prefix),
                        "Checkpoint contains an unexpected namespace")
                keep = info.name.startswith(progress_prefix)
                if keep:
                    selected_bytes += info.size
                    require(info.size <= 16 * 1024**2 and selected_bytes <= 64 * 1024**2,
                            "Selected evidence exceeds bounded size")
                    target = OUT / "progress" / info.name[len(progress_prefix):]
                    target.parent.mkdir(parents=True, exist_ok=True)
                    output = target.open("wb")
                else:
                    output = None
                digest = hashlib.sha256()
                try:
                    while block := body.read(1024 * 1024):
                        digest.update(block)
                        if output is not None:
                            output.write(block)
                finally:
                    if output is not None:
                        output.close()
                require(digest.hexdigest() == expected[info.name], "Checkpoint member hash mismatch: " + info.name)
        while reader.read(1024 * 1024):
            pass
        require(reader.bytes == TAR_BYTES and reader.digest.hexdigest() == TAR_SHA, "Inner bytes mismatch")
require(seen == set(expected) | {"checkpoint.json"}, "Checkpoint membership is incomplete")
archive.unlink()
require(marker["schema"] == "jain-lean-checkpoint-v1" and marker["source_commit"] == CHECKOUT, "Wrong marker source")
producer = marker["producer"]
for key, value in {"GITHUB_REPOSITORY": REPO, "GITHUB_RUN_ID": str(RUN_ID),
                   "GITHUB_RUN_ATTEMPT": str(ATTEMPT), "GITHUB_EVENT_NAME": "pull_request",
                   "GITHUB_SHA": CHECKOUT, "GITHUB_WORKFLOW_SHA": CHECKOUT}.items():
    require(producer.get(key) == value, "Producer field differs: " + key)
identity = marker["identity"]
require(identity["compiler_sha256"] == COMPILER_SHA and identity["platform"] == "Linux"
        and identity["architecture"] == "x86_64" and identity["configuration"] == CONFIG,
        "Compiler/platform/configuration binding differs")
require(hashlib.sha256(json.dumps(identity, sort_keys=True).encode()).hexdigest()[:32] == ABI,
        "Compiler ABI differs")

progress = OUT / "progress"
plan = json.loads((progress / "plan.json").read_text())
summary = json.loads((progress / "summary.json").read_text())
strict = json.loads((progress / "strict-results.json").read_text())
inherited = json.loads((progress / "strict-inherited.json").read_text())
require(plan["source_commit"] == CHECKOUT and plan["base"] == BASE and plan["comparison_base"] == BASE,
        "Plan source/base differs")
require(plan["action"] == "generic-topology--escape-from-unique-limits" and plan["roots"] == ROOTS
        and plan["audits"] == [AUDIT] and plan["whole_project"] is False
        and plan["source_sha256"] == SOURCES, "Plan scope differs")
require(summary["plan"] == plan and summary["identity"] == identity and summary["exit_code"] == 0
        and summary["status"] == "strict-roots-passed-review-required", "Final driver summary differs")
require(strict["audits"] == [AUDIT] and [r["module"] for r in strict["records"]] == ROOTS, "Strict scope/order differs")
require(inherited["owned_roots"] == ROOTS and inherited["inputs_stable"] is True, "Inherited namespace unstable")
expected_outputs = {}
native_hashes = {digest for name, digest in expected.items() if name.startswith("cache/")}
external_imports = {}
for row in strict["records"]:
    module = row["module"]
    require(row["status"] == "passed" and row["exit_code"] == 0 and row["inputs_stable"] is True,
            "Strict root did not pass stably: " + module)
    require(row["compiler_sha256"] == COMPILER_SHA and row["source_sha256"] == SOURCES[module],
            "Strict root source/compiler differs")
    stem = module.replace(".", "/")
    tail = ["-DwarningAsError=true", "-j1", "-M10000", "-o", FRESH + stem + ".olean",
            "-i", FRESH + stem + ".ilean", PREFIX + "/" + stem + ".lean"]
    require(row["command"] == [STATE + "/toolchains/" + ABI + "/bin/lean", *tail], "Gate invocation differs")
    require(row["compiler_command"] == ["/home/runner/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean", *tail],
            "Native compiler invocation differs")
    require(sha((progress / "logs" / (module + ".log")).read_bytes()) == row["log_sha256"], "Root log differs")
    require("strict/" + stem + ".olean" in row["outputs_sha256"]
            and "strict/" + stem + ".ilean" in row["outputs_sha256"], "Required fresh outputs missing")
    for name, digest in row["outputs_sha256"].items():
        require(name.startswith("strict/" + stem + "."), "Unowned output in strict receipt")
        require(sha((progress / name).read_bytes()) == digest, "Fresh owned output hash differs")
        expected_outputs[name] = digest
    own_imports = {p: d for p, d in row["imports_sha256"].items() if "/JainFirst/" in p}
    if module == ORIGIN:
        require(not own_imports, "Standalone theorem acquired a project dependency")
    else:
        require(FRESH + ORIGIN.replace(".", "/") + ".olean" in own_imports, "Audit did not read fresh implementation")
        for path, digest in own_imports.items():
            require(path.startswith(FRESH) and expected_outputs.get("strict/" + path[len(FRESH):]) == digest,
                    "Audit read a cached or different implementation")
    external_imports[module] = {
        "recorded": len(row["imports_sha256"]),
        "digest_present_in_verified_native_checkpoint": sum(d in native_hashes for d in row["imports_sha256"].values()),
        "owned_fresh": len(own_imports),
    }
strict_files = {p.relative_to(progress).as_posix() for p in (progress / "strict").rglob("*") if p.is_file()}
require(strict_files == set(expected_outputs), "Fresh output inventory differs")
audit_text = (progress / "logs" / (AUDIT + ".log")).read_text()
def rows(tag):
    return [json.loads(line.split(tag + " ", 1)[1]) for line in audit_text.splitlines() if tag + " " in line]
declarations, origins = rows("COMPACT_ESCAPE_DECLARATION"), rows("COMPACT_ESCAPE_ORIGIN")
require(len(declarations) == len(origins) == 1, "Exhaustive audit inventory differs")
declaration, origin = declarations[0], origins[0]
require(declaration["name"] == HEAD and declaration["module"] == ORIGIN and declaration["kind"] == "theorem"
        and declaration["exported"] is True and declaration["private"] is False
        and declaration["required_public"] is True, "Required public theorem differs")
require(declaration["type"] == EXPECTED_TYPE and declaration["type_fingerprint"] == 3447407416,
        "Complete original-contract type differs")
allowed = {"propext", "Classical.choice", "Quot.sound"}
require(set(declaration["axioms"]) == allowed and set(origin["distinct_axioms"]) == allowed
        and set(origin["allowed_axioms"]) == allowed, "Recursive axiom audit differs")
require(origin["module"] == ORIGIN and origin["declarations"] == 1 and origin["exported"] == 1
        and origin["private"] == 0 and origin["required_public"] == 1, "Origin inventory differs")
report = {
    "schema": "compact-escape-evidence-23c584/v1",
    "status": "verified",
    "acceptance": "evidence consistency; independent mathematical acceptance remains separate",
    "proof_head": PROOF, "compiled_checkout": CHECKOUT, "producer_run": RUN_ID,
    "producer_attempt": ATTEMPT, "producer_job": JOB_ID,
    "artifact_id": ARTIFACT_ID, "artifact_sha256": ZIP_SHA,
    "checkpoint_sha256": TAR_SHA, "checkpoint_files_verified": MEMBER_COUNT,
    "checkpoint_unpacked_bytes": unpacked, "selected_evidence_bytes": selected_bytes,
    "compiler_sha256": COMPILER_SHA, "configuration": CONFIG,
    "owned_source_sha256": SOURCES, "fresh_outputs_sha256": expected_outputs,
    "audit": declaration, "origin": origin, "external_import_receipt_counts": external_imports,
    "external_import_scope": "All recorded import hashes and stability receipts are preserved; native checkpoint membership is counted. Pinned compiler distribution inputs are not reinstalled or recompiled by this read-only helper.",
    "helper_commit": os.environ.get("GITHUB_SHA"), "helper_source_sha256": sha(Path(__file__).read_bytes()),
}
write_json(OUT / "verification.json", report)
print("COMPACT_ESCAPE_EVIDENCE_VERIFIED " + json.dumps(report, sort_keys=True), flush=True)
