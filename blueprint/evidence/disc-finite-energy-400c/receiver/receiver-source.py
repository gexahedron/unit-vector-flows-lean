#!/usr/bin/env python3
"""Independent receiver for the bounded disc finite-energy compiler evidence.

This program never imports or executes the producer, common build driver, gate,
proof sources, or received Lean outputs. It verifies immutable source bytes,
provider identity, original receipt consistency, fresh-output hashes and the
exhaustive audit. A successful report is compiler/evidence acceptance only;
mathematical contract review is a separate requirement. Python 3.11+.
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
import urllib.error
import urllib.request
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
PROOF = "6175012ae6b01fb52804d20e94477d6dfb6109e8"
TREE = "637dfc503a208dd57436209c9241f2ebfa630150"
CONTROLLER = "884a68aedfcf92f74acd78b4a60fd0ff193e6b52"
CONTROLLER_TREE = "42cb41375635ae5cfcfa927fa00a699ba0e17c13"
PRODUCER_BRANCH = "codex/disc-finite-energy-check-20261209-400c"
PRODUCER_WORKFLOW = ".github/workflows/disc-finite-energy-check-400c.yml"
PRODUCER_HELPER = "tools/lean/disc_finite_energy_evidence_400c.py"
PRODUCER_CONTROL = "ci/lean/checks/disc-finite-energy-400c.json"
PRODUCER_BOOTSTRAP = "tools/lean/disc_finite_energy_bootstrap_400c.py"
PRODUCER_FILES = (PRODUCER_WORKFLOW, PRODUCER_HELPER, PRODUCER_CONTROL, PRODUCER_BOOTSTRAP)
BOOTSTRAP_RECORDS = ("run.json", "artifacts.json", "artifact.json", "checkpoint.json",
                     "download.log", "restore-command.json", "restore.log", "receipt.json")
BOOTSTRAP_RUN = 48169698680
BOOTSTRAP_ARTIFACT = 16223281123
BOOTSTRAP_SOURCE = "8dff0128950400292d98f16e584be93e058ac31e"
BOOTSTRAP_ZIP_SHA = "c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f"
BOOTSTRAP_TAR_SHA = "3d6f3eb2457059362a4cea43697333472e2b4df61c75aff7db2b14aab979b051"
CONTRIBUTION = "ci/lean/contributions/disc-finite-energy-20261209-400c.json"
ACTION = "face-pregluing--disc-coherent-finite-energy"
PREFIX = "JainFirst.Unconditional.DiscFiniteEnergy."
IMPLEMENTATIONS = tuple(PREFIX + name for name in (
    "OrdinaryCentre", "OrdinaryGeometry", "OrdinaryEnergy", "Family", "Consumer"
)) + ("JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroFiniteEnergy",)
AUDIT = PREFIX + "Audit"
ROOTS = sorted((*IMPLEMENTATIONS, AUDIT))
PARTS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
STD3 = {"propext", "Classical.choice", "Quot.sound"}
PINNED = {
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
}
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
SOURCE_FILES = tuple(m.replace(".", "/") + ".lean" for m in ROOTS) + (CONTRIBUTION, *PINNED)
EXPECTED_HEADS = {
    PREFIX + "ordinary_preglue_longitudinal_memLp_two": (IMPLEMENTATIONS[0], "theorem"),
    PREFIX + "ordinary_tube_ambient_readback": (IMPLEMENTATIONS[1], "theorem"),
    PREFIX + "ordinary_tube_full_coefficientDomain": (IMPLEMENTATIONS[1], "theorem"),
    PREFIX + "ordinary_tube_value_smooth_of_physicalSmooth": (IMPLEMENTATIONS[1], "theorem"),
    PREFIX + "ordinary_native_longitudinal_memLp_two": (IMPLEMENTATIONS[2], "theorem"),
    PREFIX + "ordinary_measured_longitudinal_memLp_two": (IMPLEMENTATIONS[2], "theorem"),
    PREFIX + "ordinary_measured_finiteEnergy": (IMPLEMENTATIONS[2], "theorem"),
    **{PREFIX + n: (IMPLEMENTATIONS[3], "definition") for n in
       ("OrdinaryState", "TrineState", "OrdinaryStateFamily", "TrineStateFamily")},
    PREFIX + "ordinaryFamily_finiteEnergy": (IMPLEMENTATIONS[4], "theorem"),
    PREFIX + "trineFamily_finiteEnergy": (IMPLEMENTATIONS[4], "theorem"),
    "JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.actual_trine_measured_zero_finite_energy":
        (IMPLEMENTATIONS[5], "theorem"),
}
HEX64 = re.compile(r"[0-9a-f]{64}")
MAX_ZIP = 160 * 1024**2
MAX_INNER = 384 * 1024**2


class Rejection(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise Rejection(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def pairs_unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def decode(data):
    return json.loads(data, object_pairs_hook=pairs_unique)


def save(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not path.exists(), "Refusing to overwrite original evidence: " + str(path))
    path.write_bytes(data)


def save_json(path, value):
    save(path, (json.dumps(value, sort_keys=True, indent=2) + "\n").encode())


def regular_path(name):
    require(isinstance(name, str) and name and "\\" not in name, "Invalid archive path")
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts and "." not in path.parts,
            "Unsafe archive path: " + name)
    require(path.as_posix() == name and "\x00" not in name, "Noncanonical archive path")
    return name


def hash_map(value, label):
    require(isinstance(value, dict) and value, "Empty or invalid hash map: " + label)
    for key, item in value.items():
        require(isinstance(key, str) and key and isinstance(item, str) and HEX64.fullmatch(item),
                "Malformed digest in " + label)
    return value


class FrozenGit:
    """Read immutable blobs without trusting checkout bytes or git filters."""
    def __init__(self, path, commit, tree=None):
        self.path = Path(path).resolve()
        require(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "Commit is not immutable")
        actual = self.run("rev-parse", commit + "^{commit}").decode().strip()
        require(actual == commit, "Git commit mismatch")
        self.tree = self.run("rev-parse", commit + "^{tree}").decode().strip()
        if tree is not None:
            require(self.tree == tree, "Git tree mismatch")
        self.commit = commit
        self.entries = {}
        for record in self.run("ls-tree", "-r", "-z", commit).split(b"\0"):
            if not record:
                continue
            description, name = record.split(b"\t", 1)
            mode, kind, oid = description.decode().split()
            self.entries[name.decode()] = (mode, kind, oid)
        self.process = subprocess.Popen(
            ["git", "cat-file", "--batch"], cwd=self.path,
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)

    def run(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.path)

    def read(self, name):
        require(name in self.entries, "Missing immutable source: " + name)
        mode, kind, oid = self.entries[name]
        require(mode in ("100644", "100755") and kind == "blob", "Nonregular immutable source")
        self.process.stdin.write((oid + "\n").encode())
        self.process.stdin.flush()
        header = self.process.stdout.readline().decode().strip().split()
        require(len(header) == 3 and header[0] == oid and header[1] == "blob", "Git blob header mismatch")
        length = int(header[2])
        data = self.process.stdout.read(length)
        require(len(data) == length and self.process.stdout.read(1) == b"\n", "Truncated Git blob")
        actual_oid = hashlib.sha1(("blob " + str(length) + "\0").encode() + data).hexdigest()
        require(actual_oid == oid, "Git blob content hash mismatch")
        return data

    def close(self):
        self.process.stdin.close()
        self.process.stdout.close()
        self.process.wait(timeout=30)
        require(self.process.returncode == 0, "Git cat-file failed")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, new_url):
        return None


def github_get(path, binary=False):
    """Keep the credential on api.github.com; fetch signed redirects without it."""
    require(path.startswith("/repos/" + REPOSITORY + "/"), "API request outside the reviewed repository")
    headers = {"Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28",
               "User-Agent": "disc-finite-energy-independent-receiver-400c"}
    token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
    if token:
        headers["Authorization"] = "Bearer " + token
    request = urllib.request.Request("https://api.github.com" + path, headers=headers)
    try:
        response = urllib.request.build_opener(NoRedirect).open(request, timeout=90)
    except urllib.error.HTTPError as error:
        require(binary and error.code in (301, 302, 303, 307, 308), "GitHub API request failed")
        location = error.headers.get("Location", "")
        require(location.startswith("https://"), "Unsafe artifact redirect")
        response = urllib.request.urlopen(location, timeout=120)
    with response:
        limit = MAX_ZIP if binary else 32 * 1024**2
        data = response.read(limit + 1)
    require(len(data) <= limit, "Provider response exceeds bounded transfer")
    return data


def provider(control, destination):
    require(control["schema"] == "disc-finite-energy-independent-receiver-400c/v1", "Receiver control schema")
    require(control["source_commit"] == PROOF and control["source_tree"] == TREE, "Receiver proof pin")
    require(control["controller_commit"] == CONTROLLER, "Receiver controller pin")
    run_id, attempt, artifact_id = control["producer_run_id"], control["producer_run_attempt"], control["artifact_id"]
    require(type(run_id) is int and run_id > 0 and type(attempt) is int and attempt > 0,
            "Missing concrete provider run/attempt")
    require(type(artifact_id) is int and artifact_id > 0, "Missing concrete provider artifact ID")
    prefix = "/repos/" + REPOSITORY
    run_raw = github_get(prefix + "/actions/runs/" + str(run_id))
    run = decode(run_raw)
    require(run["id"] == run_id and run["run_attempt"] == attempt, "Provider run identity")
    require(run["status"] == "completed" and run["conclusion"] == "success", "Producer run did not succeed")
    require(run["repository"]["full_name"] == REPOSITORY, "Provider repository")
    require(run["head_sha"] == CONTROLLER and run["head_branch"] == PRODUCER_BRANCH, "Provider controller head")
    require(run["event"] == "push" and run["path"] == PRODUCER_WORKFLOW, "Provider executing workflow")
    artifact_raw = github_get(prefix + "/actions/artifacts/" + str(artifact_id))
    artifact = decode(artifact_raw)
    name = "disc-finite-energy-400c-" + str(run_id) + "-" + str(attempt)
    require(artifact["id"] == artifact_id and artifact["name"] == name and artifact["expired"] is False,
            "Provider artifact identity")
    require(artifact["workflow_run"]["id"] == run_id and artifact["workflow_run"]["head_sha"] == CONTROLLER,
            "Artifact belongs to another run or controller")
    archive = github_get(prefix + "/actions/artifacts/" + str(artifact_id) + "/zip", binary=True)
    expected = artifact.get("digest")
    require(isinstance(expected, str) and re.fullmatch(r"sha256:[0-9a-f]{64}", expected),
            "Provider artifact has no SHA256 digest; independent byte pin required")
    require(sha(archive) == expected.split(":")[1], "Original provider ZIP digest")
    if control.get("archive_sha256") is not None:
        require(sha(archive) == control["archive_sha256"], "Independent provider ZIP pin")
    save(destination / "provider/run.json", run_raw)
    save(destination / "provider/artifact.json", artifact_raw)
    save(destination / "original-provider-artifact.zip", archive)
    return archive, run, artifact


def unpack(archive, destination):
    with zipfile.ZipFile(io.BytesIO(archive)) as zipped:
        entries = zipped.infolist()
        require(len(entries) == 3 and {e.filename for e in entries} ==
                {"manifest.json", "evidence.tar.gz", "evidence.sha256"}, "Unexpected original ZIP inventory")
        outer = {}
        for entry in entries:
            regular_path(entry.filename)
            kind = stat.S_IFMT(entry.external_attr >> 16)
            require(kind in (0, stat.S_IFREG) and not entry.is_dir(), "Nonregular ZIP member")
            require(0 <= entry.file_size <= MAX_ZIP, "Oversized ZIP member")
            outer[entry.filename] = zipped.read(entry)
    checksum = outer["evidence.sha256"].decode().strip()
    require(re.fullmatch(r"[0-9a-f]{64}  evidence\.tar\.gz", checksum), "Malformed original tar checksum")
    require(sha(outer["evidence.tar.gz"]) == checksum[:64], "Original tar checksum mismatch")
    save(destination / "original-evidence.tar.gz", outer["evidence.tar.gz"])
    members = {}
    total = 0
    with tarfile.open(fileobj=io.BytesIO(outer["evidence.tar.gz"]), mode="r:gz") as tar:
        for entry in tar:
            name = regular_path(entry.name)
            require(entry.isfile() and name not in members, "Nonregular or duplicate tar member")
            total += entry.size
            require(0 <= entry.size <= MAX_INNER and total <= MAX_INNER + 1024**2, "Unbounded inner evidence")
            stream = tar.extractfile(entry)
            require(stream is not None, "Unreadable tar member")
            data = stream.read(entry.size + 1)
            require(len(data) == entry.size, "Truncated tar member")
            members[name] = data
    require(members.get("manifest.json") == outer["manifest.json"], "Original inner/outer manifests differ")
    manifest = decode(outer["manifest.json"])
    require(manifest["schema"] == "disc-finite-energy-scoped-evidence-400c/v1", "Producer schema")
    inventory = manifest["files"]
    require(isinstance(inventory, dict) and set(inventory) == set(members) - {"manifest.json"},
            "Manifest does not cover the complete original artifact")
    for name, row in inventory.items():
        require(type(row.get("bytes")) is int and row["bytes"] == len(members[name]), "Manifest byte count")
        require(row.get("sha256") == sha(members[name]), "Manifest content hash: " + name)
    require(manifest["uncompressed_bytes"] == sum(len(members[n]) for n in inventory), "Manifest total size")
    expected = {"run/" + name for name in
                ("plan.json", "summary.json", "strict-results.json", "strict-inherited.json")}
    expected |= {"run/logs/" + name + ".log" for name in (*ROOTS, "incremental", "fresh-driver")}
    expected |= {"run/strict/" + m.replace(".", "/") + s for m in ROOTS for s in PARTS}
    expected |= {"source/" + p for p in SOURCE_FILES}
    expected |= {"controller/" + p for p in PRODUCER_FILES}
    expected |= {"inputs/" + p for p in ("before.json", "after.json", "stability.json")}
    portable = manifest["cache_provenance"]["portable_bootstrap"]
    require(isinstance(portable, dict) and portable.get("outcome") in ("success", "skipped"),
            "Missing or unsuccessful portable bootstrap decision")
    if portable["outcome"] == "success":
        expected |= {"bootstrap/" + p for p in BOOTSTRAP_RECORDS}
    require(set(inventory) == expected and len(inventory) == (83 if portable["outcome"] == "success" else 75),
            "Original artifact inventory differs from the reviewed bounded scope")
    for name, data in members.items():
        save(destination / "received" / name, data)
    return manifest, members


def check_sources(manifest, members, proof, controller):
    require(manifest["source_commit"] == PROOF and manifest["source_tree"] == TREE, "Manifest proof identity")
    require(manifest["controller_commit"] == CONTROLLER, "Manifest controller identity")
    for path in SOURCE_FILES:
        require(members["source/" + path] == proof.read(path), "Original source differs from immutable Git: " + path)
    for path, digest in PINNED.items():
        require(sha(members["source/" + path]) == digest, "Changed pinned common input: " + path)
    for path in PRODUCER_FILES:
        require(members["controller/" + path] == controller.read(path), "Controller bytes differ from immutable Git")
    require(sha(members["controller/" + PRODUCER_HELPER]) ==
            "32a3e66e09f27b82df49cb732e6ca2935ccb8ff20613c167aa7b14b4a722a1fe", "Reviewed producer helper changed")
    require(sha(members["controller/" + PRODUCER_BOOTSTRAP]) ==
            "e0b25082015f6532e13a7cc46fdef662441ab83af81249d15a11989644a4971b", "Reviewed portable bootstrap changed")
    contribution = decode(members["source/" + CONTRIBUTION])
    require(contribution == {"action": ACTION, "roots": list(IMPLEMENTATIONS), "audits": [AUDIT]},
            "Contribution contract changed")
    control = decode(members["controller/" + PRODUCER_CONTROL])
    require(control["proof_commit"] == PROOF and control["proof_tree"] == TREE and
            control["action"] == ACTION and control["contribution"] == CONTRIBUTION, "Controller source pin")


def independent_package_sources(lock, cache):
    expected_commits, expected_sources = {}, {}
    config_names = {"lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json"}
    for package in lock["packages"]:
        name, revision, url = package["name"], package["rev"], package["url"]
        require(re.fullmatch(r"[A-Za-z0-9_-]+", name), "Unsafe locked package name")
        require(package["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", revision), "Unpinned package")
        require(re.fullmatch(r"https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", url),
                "Unexpected locked package URL")
        directory = cache / name
        if not directory.exists():
            subprocess.run(["git", "init", "--bare", str(directory)], check=True, stdout=subprocess.DEVNULL)
        found = subprocess.run(["git", "cat-file", "-e", revision + "^{commit}"], cwd=directory,
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
        if not found:
            subprocess.run(["git", "fetch", "--depth=1", url, revision], cwd=directory, check=True)
        frozen = FrozenGit(directory, revision)
        try:
            expected_commits[name] = revision
            for path in sorted(frozen.entries):
                if path.endswith(".lean") or PurePosixPath(path).name in config_names:
                    expected_sources[name + "/" + path] = sha(frozen.read(path))
        finally:
            frozen.close()
    return expected_commits, expected_sources


def independent_runtime(runtime):
    runtime = runtime.resolve()
    require(file_sha(runtime / "bin/lean") == COMPILER, "Independent official Lean binary differs")
    files = {str(p.relative_to(runtime)): file_sha(p)
             for p in sorted((runtime / "lib").rglob("*"))
             if p.is_file() and (str(p).endswith(PARTS) or ".so" in p.name)}
    for path in ("bin/lean", "bin/lake"):
        files[path] = file_sha(runtime / path)
    compiler_version = subprocess.check_output([runtime / "bin/lean", "--version"], text=True).strip()
    lake_version = subprocess.check_output([runtime / "bin/lake", "--version"], text=True).strip()
    require("4.36.0" in compiler_version and "4.36.0" in lake_version, "Independent runtime version")
    identity = {"schema": "jain-lean-checkpoint-v1", "platform": "Linux", "architecture": "x86_64",
                "compiler_version": compiler_version, "compiler_sha256": COMPILER,
                "lake_version": lake_version,
                "configuration": {p: PINNED[p] for p in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}}
    return files, identity


def check_snapshots(manifest, members, proof, controller, runtime, package_cache):
    before, after = decode(members["inputs/before.json"]), decode(members["inputs/after.json"])
    require(before == after, "Original source/runtime snapshots changed")
    require(before["schema"] == "disc-finite-energy-immutable-inputs-400c/v1", "Input snapshot schema")
    require(before["source_commit"] == PROOF and before["source_tree"] == TREE and
            before["controller_commit"] == CONTROLLER, "Input snapshot source/controller identity")
    stability = decode(members["inputs/stability.json"])
    require(stability["stable"] is True and
            stability["before_sha256"] == sha(members["inputs/before.json"]) and
            stability["after_sha256"] == sha(members["inputs/after.json"]), "Input stability report binding")
    require(manifest["input_stability"] == {"before": "inputs/before.json", "after": "inputs/after.json",
                                          "report": "inputs/stability.json", "stable": True},
            "Manifest input stability pointers")
    expected_project = {p: sha(proof.read(p)) for p in sorted(proof.entries)
                        if (p == "JainFirst.lean" or p.startswith("JainFirst/")) and p.endswith(".lean")}
    require(before["project_sources_sha256"] == expected_project, "Complete immutable project source inventory")
    require(before["configuration_sha256"] == PINNED and before["compiler_sha256"] == COMPILER,
            "Input snapshot compiler/configuration")
    expected_controller = {p: sha(controller.read(p)) for p in PRODUCER_FILES}
    require(before["controller_files_sha256"] == expected_controller, "Input snapshot controller bytes")
    lock = decode(proof.read("lake-manifest.json"))
    package_cache.mkdir(parents=True, exist_ok=True)
    package_commits, package_sources = independent_package_sources(lock, package_cache)
    require(before["package_commits"] == package_commits, "Full package lock mismatch")
    require(before["package_sources_sha256"] == package_sources, "Package sources differ from immutable upstream Git")
    runtime_files, identity = independent_runtime(runtime)
    require(before["runtime_files_sha256"] == runtime_files, "Official runtime library/companion bytes differ")
    require(before["identity"] == identity and manifest["identity"] == identity, "Complete compiler identity")
    provenance = manifest["cache_provenance"]
    require(provenance["abi_key"] == sha(json.dumps(identity, sort_keys=True).encode())[:32], "Native cache ABI")
    qualification = manifest["dependency_qualification"]
    require(qualification["native_build_log"] == "run/logs/incremental.log" and
            qualification["fresh_inherited_inventory"] == "run/strict-inherited.json" and
            qualification["per_root_inputs"] == "run/strict-results.json", "Dependency qualification pointers")
    return {"identity": identity, "runtime": runtime_files, "project": expected_project,
            "packages": package_sources, "package_commits": package_commits}



def check_bootstrap(manifest, members, identity, run_path, destination):
    portable = manifest["cache_provenance"]["portable_bootstrap"]
    restored = manifest["cache_provenance"]["restored_actions_cache_key"]
    if portable["outcome"] == "skipped":
        require(set(portable) == {"outcome", "actions_cache_matched_key"} and
                isinstance(restored, str) and restored and portable["actions_cache_matched_key"] == restored,
                "Portable restore was skipped without an authenticated Actions cache hit")
        return {"mode": "actions-cache-hit", "key": restored,
                "portable_payload_rehashed_by_receiver": False}
    require(portable["outcome"] == "success" and restored in (None, "") and
            portable["receipt_path"] == "bootstrap/receipt.json" and
            portable["original_records"] == ["bootstrap/" + p for p in BOOTSTRAP_RECORDS],
            "Portable bootstrap scope/pointers")
    receipt = decode(members["bootstrap/receipt.json"])
    require(portable["receipt"] == receipt, "Manifest portable receipt differs from original bytes")
    saved_run = decode(members["bootstrap/run.json"])
    expected_run = {"id": BOOTSTRAP_RUN, "run_attempt": 1, "head_sha": BOOTSTRAP_SOURCE,
                    "head_branch": "main", "event": "push", "path": ".github/workflows/lean-ci.yml",
                    "status": "completed", "conclusion": "success"}
    live_run_raw = github_get("/repos/" + REPOSITORY + "/actions/runs/" + str(BOOTSTRAP_RUN) + "/attempts/1")
    live_run = decode(live_run_raw)
    for candidate in (saved_run, live_run):
        require(all(candidate.get(k) == v for k, v in expected_run.items()), "Pinned portable producer run")
        require(all(candidate.get(k, {}).get("full_name") == REPOSITORY for k in ("repository", "head_repository")),
                "Portable producer repository")
    listing = decode(members["bootstrap/artifacts.json"])
    require(type(listing["total_count"]) is int and listing["total_count"] == len(listing["artifacts"]),
            "Original portable artifact listing is incomplete")
    matches = [r for r in listing["artifacts"] if r.get("name") == "lean-checkpoint-1"]
    saved_artifact = decode(members["bootstrap/artifact.json"])
    require(matches == [saved_artifact], "Original portable artifact selection differs")
    live_artifact_raw = github_get("/repos/" + REPOSITORY + "/actions/artifacts/" + str(BOOTSTRAP_ARTIFACT))
    live_artifact = decode(live_artifact_raw)
    expected_artifact = {"id": BOOTSTRAP_ARTIFACT, "name": "lean-checkpoint-1", "expired": False,
                         "size_in_bytes": 3599096777, "digest": "sha256:" + BOOTSTRAP_ZIP_SHA}
    expected_workflow_run = {"id": BOOTSTRAP_RUN, "head_sha": BOOTSTRAP_SOURCE, "head_branch": "main",
                             "repository_id": 1477884363, "head_repository_id": 1477884363}
    for candidate in (saved_artifact, live_artifact):
        require(all(candidate.get(k) == v for k, v in expected_artifact.items()) and
                all(candidate.get("workflow_run", {}).get(k) == v for k, v in expected_workflow_run.items()),
                "Pinned portable provider artifact")
    save(destination / "provider/bootstrap-run.json", live_run_raw)
    save(destination / "provider/bootstrap-artifact.json", live_artifact_raw)
    checkpoint = decode(members["bootstrap/checkpoint.json"])
    require(checkpoint["schema"] == "jain-lean-checkpoint-v1" and checkpoint["identity"] == identity and
            checkpoint["source_commit"] == BOOTSTRAP_SOURCE and checkpoint["acceptance"] == "cache-and-progress-only",
            "Original portable checkpoint identity/source")
    require(checkpoint["producer"] == {
        "GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(BOOTSTRAP_RUN), "GITHUB_RUN_ATTEMPT": "1",
        "GITHUB_WORKFLOW_SHA": BOOTSTRAP_SOURCE, "GITHUB_EVENT_NAME": "push", "GITHUB_SHA": BOOTSTRAP_SOURCE},
        "Original checkpoint marker producer")
    files = hash_map(checkpoint["files_sha256"], "portable checkpoint inventory")
    require(len(files) == 101476, "Portable checkpoint inventory count")
    abi = manifest["cache_provenance"]["abi_key"]
    require(abi == "46bc52e7df9951794fac271d46a5013a", "Portable checkpoint ABI")
    for path in files:
        regular_path(path)
        require(path.startswith("cache/" + abi + "/") or path.startswith("runs/"),
                "Portable checkpoint contains a source/executable path outside common cache/progress")
    expected = {
        "schema": "disc-finite-energy-portable-restore-400c/v1", "status": "restored",
        "repository": REPOSITORY, "run_id": BOOTSTRAP_RUN, "run_attempt": 1,
        "source_commit": BOOTSTRAP_SOURCE, "workflow_path": ".github/workflows/lean-ci.yml",
        "artifact_id": BOOTSTRAP_ARTIFACT, "artifact_name": "lean-checkpoint-1",
        "artifact_digest": "sha256:" + BOOTSTRAP_ZIP_SHA, "artifact_bytes": 3599096777,
        "archive_sha256": BOOTSTRAP_TAR_SHA, "archive_bytes": 3599096419, "checkpoint_files": 101476,
        "checkpoint_sha256": sha(members["bootstrap/checkpoint.json"]), "identity": identity, "abi_key": abi,
        "actions_cache_matched_key": "", "consumer_source_commit": PROOF, "restore_exit_code": 0,
        "restore_log_sha256": sha(members["bootstrap/restore.log"]),
        "restore_command_sha256": sha(members["bootstrap/restore-command.json"]),
        "download_exit_code": 0, "download_log_sha256": sha(members["bootstrap/download.log"]),
        "acceptance": "dependency-cache-only-all-owned-roots-still-require-fresh-checks"}
    require(all(receipt.get(k) == v for k, v in expected.items()), "Original portable restore receipt binding")
    command = decode(members["bootstrap/restore-command.json"])
    argv = command["argv"]
    proof_path = run_path.split("/.lean-ci/runs/", 1)[0]
    state_path = proof_path + "/.lean-ci"
    require(isinstance(argv, list) and len(argv) == 10 and all(isinstance(v, str) for v in argv) and
            PurePosixPath(argv[0]).is_absolute() and PurePosixPath(argv[0]).name in ("python", "python3", "python3.12") and
            argv[1:7] == [proof_path + "/tools/lean/ci.py", "--repo", proof_path, "--state", state_path, "restore"] and
            argv[8:] == ["--sha256", BOOTSTRAP_TAR_SHA], "Portable restore bypasses the unchanged common checker")
    archive_path = PurePosixPath(argv[7])
    require(str(archive_path.parent.parent) == state_path and archive_path.name == "checkpoint.tar.gz" and
            archive_path.parent.name.startswith("portable-download-400c-"), "Portable original archive path")
    require(command["cwd"] == proof_path and command["exit_code"] == 0 and
            command["log_sha256"] == sha(members["bootstrap/restore.log"]), "Original portable restore command result")
    require(receipt["download_argv"] == ["gh", "run", "download", str(BOOTSTRAP_RUN), "--repo", REPOSITORY,
            "--name", "lean-checkpoint-1", "--dir", str(archive_path.parent)], "Original portable download command")
    completion = "Restored 101476 cache/progress files; proof acceptance remains separate."
    require(members["bootstrap/restore.log"].decode().splitlines().count(completion) == 1,
            "Original portable restore log has no unique native completion")
    control = decode(members["controller/" + PRODUCER_CONTROL])["cache_bootstrap"]
    require(all(control.get(k) == v for k, v in {
        "producer_run": BOOTSTRAP_RUN, "producer_attempt": 1, "producer_commit": BOOTSTRAP_SOURCE,
        "producer_workflow": ".github/workflows/lean-ci.yml", "artifact_id": BOOTSTRAP_ARTIFACT,
        "artifact_name": "lean-checkpoint-1", "artifact_digest": "sha256:" + BOOTSTRAP_ZIP_SHA,
        "archive_sha256": BOOTSTRAP_TAR_SHA}.items()), "Frozen controller portable bootstrap pins")
    return {"mode": "portable-main-checkpoint", "producer_run": BOOTSTRAP_RUN, "producer_attempt": 1,
            "producer_source": BOOTSTRAP_SOURCE, "provider_artifact_id": BOOTSTRAP_ARTIFACT,
            "provider_zip_sha256": BOOTSTRAP_ZIP_SHA, "archive_sha256": BOOTSTRAP_TAR_SHA,
            "original_inventory_files": len(files), "native_restore_exit_code": 0,
            "portable_payload_rehashed_by_receiver": False,
            "boundary": "The small packet preserves the complete original marker and restore records. The 3.6GB payload is not included or downloaded again; its SHA256 and all-member validation rely on the reviewed bootstrap plus unchanged common restore, bound to the successful producer run. All seven owned roots still have independent original-byte checks."}


def imported_source(relative):
    path = PurePosixPath(relative)
    return str(path.parent / (path.name.split(".")[0] + ".lean"))


def owned_imports(source):
    text = source.decode()
    # These pinned module headers contain ordinary one-module import lines.
    return set(re.findall(
        r"(?m)^\s*(?:(?:public|private)\s+)?import\s+(?:all\s+)?"
        r"(JainFirst(?:\.[A-Za-z_][A-Za-z_0-9']*)*)", text))


def check_receipts(manifest, members, inputs, run, artifact):
    require(manifest["action"] == ACTION and manifest["owned_roots"] == ROOTS and
            manifest["audit_roots"] == [AUDIT], "Manifest action/owned scope")
    require(manifest["build_status"] == "strict-roots-passed-review-required" and
            manifest["strict_results_present"] is True and manifest["borrowed_inventory_present"] is True and
            manifest["borrowed_dependency_files_included"] is False, "Manifest build/inventory status")
    expected_producer = {
        "GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(run["id"]),
        "GITHUB_RUN_ATTEMPT": str(run["run_attempt"]), "GITHUB_EVENT_NAME": "push",
        "GITHUB_SHA": CONTROLLER, "GITHUB_REF": "refs/heads/" + PRODUCER_BRANCH,
        "GITHUB_WORKFLOW": "Disc finite energy warm scoped check 400c",
        "GITHUB_WORKFLOW_SHA": CONTROLLER,
        "GITHUB_WORKFLOW_REF": REPOSITORY + "/" + PRODUCER_WORKFLOW + "@refs/heads/" + PRODUCER_BRANCH,
        "PROOF_SHA": PROOF,
    }
    require(manifest["producer"] == expected_producer, "Original producer environment/provider binding")
    plan = decode(members["run/plan.json"])
    summary = decode(members["run/summary.json"])
    receipt = decode(members["run/strict-results.json"])
    inherited = decode(members["run/strict-inherited.json"])
    require(plan["schema"] == "jain-lean-checkpoint-v1" and plan["source_commit"] == PROOF and
            plan["action"] == ACTION and plan["roots"] == ROOTS and plan["audits"] == [AUDIT],
            "Raw common plan identity/scope")
    require(plan["base"] is None and plan["comparison_base"] is None and
            plan["whole_project"] is False and plan["changed_paths"] == [], "Unexpected raw plan expansion")
    expected_source_hashes = {m: sha(members["source/" + m.replace(".", "/") + ".lean"]) for m in ROOTS}
    require(plan["source_sha256"] == expected_source_hashes, "Raw plan exact source hashes")
    require(summary["schema"] == "jain-lean-checkpoint-v1" and summary["plan"] == plan and
            summary["identity"] == inputs["identity"], "Raw summary plan/compiler binding")
    require(summary["status"] == "strict-roots-passed-review-required" and summary["exit_code"] == 0,
            "Raw common build did not complete successfully")
    require(type(summary["started_unix"]) in (int, float) and
            summary["finished_unix"] >= summary["started_unix"] and summary["elapsed_seconds"] >= 0,
            "Malformed common build timing")
    require(receipt["audits"] == [AUDIT] and
            receipt["acceptance"] == "compiler-results-only-independent-audit-review-required",
            "Raw strict receipt audit contract")
    rows = receipt["records"]
    require(isinstance(rows, list) and len(rows) == 7 and {r["module"] for r in rows} == set(ROOTS),
            "Raw strict receipt does not contain seven distinct roots")
    require(inherited["owned_roots"] == ROOTS and inherited["inputs_stable"] is True and
            inherited["acceptance"] == "dependency-progress-only", "Raw inherited dependency stability")
    borrowed = inherited["borrowed"]
    require(isinstance(borrowed, dict) and borrowed, "No original inherited input inventory")
    abi = manifest["cache_provenance"]["abi_key"]
    planned_cache = "lean-v1-" + abi + "-disc-finite-energy-400c-" + CONTROLLER + "-" + str(run["run_attempt"])
    require(manifest["cache_provenance"]["planned_actions_cache_key"] == planned_cache, "Producer cache key binding")
    restored = manifest["cache_provenance"]["restored_actions_cache_key"]
    require(restored is None or restored == "" or
            (isinstance(restored, str) and restored.startswith("lean-v1-" + abi + "-")),
            "Restored cache has another compiler/configuration ABI")
    direct_owned = {m: owned_imports(members["source/" + m.replace(".", "/") + ".lean"]) & set(ROOTS)
                    for m in ROOTS}
    fresh_hashes, external_hashes, seen, timing = {}, {}, set(), {}
    proof_base = run_base = compiler_base = None
    driver = members["run/logs/fresh-driver.log"].decode()
    for row in rows:
        module = row["module"]
        require(row["status"] == "passed" and row["exit_code"] == 0 and row["inputs_stable"] is True,
                "Failed or unstable raw owned root: " + module)
        require(row["compiler_sha256"] == COMPILER and row["source_sha256"] == expected_source_hashes[module],
                "Owned compiler/source digest mismatch")
        command, invocation = row["compiler_command"], row["command"]
        require(isinstance(command, list) and len(command) == 9 and all(isinstance(s, str) for s in command),
                "Malformed real compiler command")
        require(command[1:5] == ["-DwarningAsError=true", "-j1", "-M10000", "-o"] and command[6] == "-i",
                "Changed compiler proof/warning/resource flags")
        require(isinstance(invocation, list) and len(invocation) == 9 and invocation[1:] == command[1:] and
                invocation[0] != command[0], "Raw native admission command differs from real compiler")
        source_suffix = "/" + module.replace(".", "/") + ".lean"
        output_suffix = "/strict/" + module.replace(".", "/") + ".olean"
        require(command[8].endswith(source_suffix) and command[5].endswith(output_suffix), "Owned command module paths")
        this_proof = command[8][:-len(source_suffix)]
        this_run = command[5][:-len(output_suffix)]
        this_compiler = str(PurePosixPath(command[0]).parent.parent)
        require(PurePosixPath(this_proof).is_absolute() and PurePosixPath(this_run).is_absolute() and
                command[0] == this_compiler + "/bin/lean", "Nonabsolute original command paths")
        if proof_base is None:
            proof_base, run_base, compiler_base = this_proof, this_run, this_compiler
            require(run_base.startswith(proof_base + "/.lean-ci/runs/") and
                    re.fullmatch(r"[0-9]+", run_base.split("/")[-1]), "Fresh run location")
        require((this_proof, this_run, this_compiler) == (proof_base, run_base, compiler_base),
                "Roots use different original proof/run/compiler paths")
        require(command[7] == command[5][:-6] + ".ilean", "Owned ilean output path")
        require(invocation[0] == proof_base + "/.lean-ci/toolchains/" + abi + "/bin/lean",
                "The fresh command bypasses the unchanged native admission gate")
        command_line = "+ " + " ".join(invocation)
        require(driver.splitlines().count(command_line) == 1, "Fresh driver lacks exact original command")
        require(direct_owned[module] <= seen, "Owned root did not use topologically prior fresh inputs")
        log_name = "run/logs/" + module + ".log"
        log = members[log_name]
        require(row["log_sha256"] == sha(log), "Original owned compiler log hash")
        require(re.search(r"(?m)^(?:[^\n]*\.lean:\d+:\d+: )?(?:error|warning):", log.decode()) is None,
                "Original owned log contains a compiler error/warning")
        require("sorryAx" not in log.decode() and "declaration uses 'sorry'" not in log.decode(),
                "Original owned log contains an admitted declaration")
        require(type(row["started_unix"]) in (int, float) and row["elapsed_seconds"] >= 0 and
                row["started_unix"] >= summary["started_unix"] and
                row["started_unix"] + row["elapsed_seconds"] <= summary["finished_unix"] + 1,
                "Owned root timing outside original common run")
        if timing:
            prior_end = max(start + elapsed for start, elapsed in timing.values())
            require(row["started_unix"] + 0.001 >= prior_end, "Fresh roots overlap despite sequential driver")
        timing[module] = (row["started_unix"], row["elapsed_seconds"])
        stem = "strict/" + module.replace(".", "/")
        outputs = row["outputs_sha256"]
        require(set(outputs) == {stem + s for s in PARTS}, "Owned root lacks exactly six output companions")
        for relative, digest in outputs.items():
            require(digest == sha(members["run/" + relative]), "Original owned companion digest")
        imported = hash_map(row["imports_sha256"], "raw imports for " + module)
        for dependency in direct_owned[module]:
            dep = run_base + "/strict/" + dependency.replace(".", "/") + ".olean"
            require(dep in imported, "Direct owned import absent from original imported artifact map")
        for path, digest in imported.items():
            require(PurePosixPath(path).is_absolute(), "Relative imported artifact path")
            if path.startswith(run_base + "/strict/"):
                relative = path[len(run_base + "/strict/"):]
                matching = [m for m in ROOTS if relative.startswith(m.replace(".", "/") + ".")]
                if matching:
                    require(len(matching) == 1 and matching[0] in seen and
                            path in fresh_hashes and fresh_hashes[path] == digest,
                            "Imported owned artifact was not the prior fresh output")
                else:
                    require(path in borrowed and borrowed[path]["sha256"] == digest,
                            "Imported project artifact absent from original inherited map")
            else:
                package = re.search(r"/\.lake/packages/([^/]+)/\.lake/build/lib/lean/(.+)$", path)
                if package:
                    package_name, relative = package.groups()
                    source_tail = "/" + imported_source(relative)
                    require(package_name in inputs["package_commits"] and any(
                        n.startswith(package_name + "/") and n.endswith(source_tail)
                        for n in inputs["packages"]), "Imported package module has no immutable source")
                else:
                    runtime_marker = "/lib/lean/"
                    require(runtime_marker in path, "Imported artifact outside recorded project/package/runtime")
                    runtime_relative = "lib/lean/" + path.split(runtime_marker, 1)[1]
                    runtime_prefix = path.split(runtime_marker, 1)[0]
                    require(runtime_prefix in (compiler_base, proof_base + "/.lean-ci/toolchains/" + abi),
                            "Imported runtime has an unrecorded sysroot")
                    require(inputs["runtime"].get(runtime_relative) == digest,
                            "Imported runtime artifact differs from independent official bytes")
                require(path not in external_hashes or external_hashes[path] == digest,
                        "External imported artifact changed between owned roots")
                external_hashes[path] = digest
        for relative, digest in outputs.items():
            fresh_hashes[run_base + "/" + relative] = digest
        seen.add(module)
    strict_prefix = run_base + "/strict/"
    for path, row in borrowed.items():
        require(path.startswith(strict_prefix) and isinstance(row, dict) and
                isinstance(row.get("sha256"), str) and HEX64.fullmatch(row["sha256"]), "Inherited inventory row")
        relative = path[len(strict_prefix):]
        require(row["source"] == proof_base + "/.lake/build/lib/lean/" + relative,
                "Inherited artifact did not come from original native project build")
        require(not any(relative.startswith(m.replace(".", "/") + ".") for m in ROOTS),
                "Cached owned output leaked into fresh namespace")
        require(imported_source(relative) in inputs["project"], "Inherited project module has no immutable source")
    require(len(fresh_hashes) == 42, "Fresh output inventory is not seven by six")
    native_log = members["run/logs/incremental.log"].decode()
    require(native_log.strip(), "Missing original native incremental log")
    return {"owned_roots": len(rows), "fresh_companions": len(fresh_hashes),
            "inherited_companions": len(borrowed), "external_imported_companions": len(external_hashes),
            "original_run_path": run_base,
            "original_command_memory_mib": 10000}


def unique_rows(rows, field, label):
    result = {}
    for row in rows:
        key = row[field]
        require(key not in result, "Duplicate " + label + ": " + str(key))
        result[key] = row
    return result


def axiom_set(value, label):
    require(isinstance(value, list) and all(isinstance(a, str) for a in value) and
            len(value) == len(set(value)), "Malformed recursive axioms: " + label)
    require(set(value) <= STD3, "Unexpected recursive axiom: " + label)
    return set(value)


def fingerprint(value, label):
    require(type(value) is int and 0 <= value < 2**64, "Malformed Lean expression fingerprint: " + label)


def check_audit(members, destination):
    text = members["run/logs/" + AUDIT + ".log"].decode()
    markers = {name: [] for name in ("PUBLIC", "CONTRACT", "AXIOMS", "ORIGIN", "TOTAL")}
    for line in text.splitlines():
        match = re.search(r"\bDISC_FINITE_ENERGY_(PUBLIC|CONTRACT|AXIOMS|ORIGIN|TOTAL) (\{.*\})$", line)
        if match:
            markers[match[1]].append(decode(match[2]))
        elif "DISC_FINITE_ENERGY_" in line:
            raise Rejection("Unparsed or truncated exhaustive audit row")
    public = unique_rows(markers["PUBLIC"], "name", "public head")
    contracts = unique_rows(markers["CONTRACT"], "name", "definition body")
    declarations = unique_rows(markers["AXIOMS"], "name", "actual-origin declaration")
    origins = unique_rows(markers["ORIGIN"], "module", "actual implementation origin")
    require(set(public) == set(EXPECTED_HEADS), "Exhaustive audit public-head inventory")
    definition_names = {n for n, (_, kind) in EXPECTED_HEADS.items() if kind == "definition"}
    require(set(contracts) == definition_names, "Exhaustive audit must print all four contract definitions")
    require(set(origins) == set(IMPLEMENTATIONS) and len(markers["TOTAL"]) == 1, "Exhaustive origin/total inventory")
    require(declarations and all(row["module"] in IMPLEMENTATIONS for row in declarations.values()),
            "Actual-origin row outside the six implementation modules")
    for name, row in declarations.items():
        require(isinstance(name, str) and name and row["kind"] in
                ("axiom", "definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"),
                "Malformed actual-origin declaration")
        require(all(type(row[f]) is bool for f in ("private", "exported", "required_public")), "Origin Boolean flags")
        require(row["private"] == name.startswith("_private."), "Private-name classification mismatch")
        require(row["required_public"] == (name in EXPECTED_HEADS), "Required-head membership mismatch")
        fingerprint(row["type_fingerprint"], name)
        axiom_set(row["axioms"], name)
    for name, (module, kind) in EXPECTED_HEADS.items():
        row = public[name]
        require(row["module"] == module and row["kind"] == kind, "Public actual origin/kind mismatch")
        require(isinstance(row["level_parameters"], list) and
                all(isinstance(p, str) for p in row["level_parameters"]), "Public universe parameters")
        require(isinstance(row["type"], str) and row["type"].strip() and
                "⋯" not in row["type"] and "sorryAx" not in row["type"], "Incomplete or admitted public type")
        fingerprint(row["type_fingerprint"], name)
        require(name in declarations, "Public head absent from full actual-origin audit")
        origin = declarations[name]
        require(origin["module"] == module and origin["kind"] == kind and
                origin["private"] is False and origin["exported"] is True and
                origin["type_fingerprint"] == row["type_fingerprint"], "Public/actual-origin declaration disagreement")
    for name, row in contracts.items():
        require(row["module"] == EXPECTED_HEADS[name][0] and isinstance(row["body"], str) and
                row["body"].strip() and "⋯" not in row["body"] and "sorryAx" not in row["body"],
                "Incomplete or admitted contract definition body")
        fingerprint(row["body_fingerprint"], name)
    fields = ("declarations", "private", "exported", "required_public", "required_theorems",
              "required_definitions", "required_inductives")
    aggregate = {field: 0 for field in fields}
    observed = set()
    for module, row in origins.items():
        names = [name for name, declaration in declarations.items() if declaration["module"] == module]
        required = [name for name in EXPECTED_HEADS if EXPECTED_HEADS[name][0] == module]
        expected = {
            "declarations": len(names), "private": sum(declarations[n]["private"] for n in names),
            "exported": sum(declarations[n]["exported"] for n in names), "required_public": len(required),
            "required_theorems": sum(EXPECTED_HEADS[n][1] == "theorem" for n in required),
            "required_definitions": sum(EXPECTED_HEADS[n][1] == "definition" for n in required),
            "required_inductives": sum(EXPECTED_HEADS[n][1] == "inductive" for n in required),
        }
        require(names and required, "Empty implementation actual-origin inventory")
        for field in fields:
            require(type(row[field]) is int and row[field] == expected[field], "Origin summary count: " + field)
            aggregate[field] += expected[field]
        module_axioms = set().union(*(set(declarations[n]["axioms"]) for n in names))
        require(axiom_set(row["distinct_axioms"], module) == module_axioms, "Origin recursive-axiom union")
        observed |= module_axioms
    total = markers["TOTAL"][0]
    require(type(total["modules"]) is int and total["modules"] == 6, "Total origin count")
    for field in fields:
        require(type(total[field]) is int and total[field] == aggregate[field], "Aggregate audit count: " + field)
    require(total["required_public"] == 14 and total["required_theorems"] == 10 and
            total["required_definitions"] == 4 and total["required_inductives"] == 0, "Aggregate contract inventory")
    require(axiom_set(total["allowed_axioms"], "allowed axioms") == STD3 and
            axiom_set(total["distinct_axioms"], "total") == observed, "Total recursive axioms")
    save_json(destination / "audit-public-contracts.json",
              {"public": list(public.values()), "contract_definitions": list(contracts.values())})
    return {"actual_origins": 6, "actual_origin_declarations": len(declarations),
            "public_heads": len(public), "complete_definition_bodies": len(contracts),
            "private_declarations": total["private"], "exported_declarations": total["exported"],
            "recursive_axioms": sorted(observed), "public_contract_review": "separate requirement"}


def self_test():
    """Only rejection invariants, not a synthetic passing certificate."""
    cases = [
        lambda: regular_path("../escape"),
        lambda: regular_path("/escape"),
        lambda: decode('{"a":1,"a":2}'),
        lambda: axiom_set(["propext", "sorryAx"], "negative fixture"),
        lambda: fingerprint(True, "negative fixture"),
        lambda: unique_rows([{"name": "x"}, {"name": "x"}], "name", "negative fixture"),
    ]
    for number, action in enumerate(cases, 1):
        try:
            action()
        except Rejection:
            continue
        raise Rejection("Negative acceptance test failed: " + str(number))
    print(json.dumps({"negative_rejection_tests": len(cases), "compiler_evidence_accepted": False}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--control", type=Path)
    parser.add_argument("--proof-repo", type=Path)
    parser.add_argument("--controller-repo", type=Path)
    parser.add_argument("--runtime", type=Path)
    parser.add_argument("--package-cache", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    require(all((args.control, args.proof_repo, args.controller_repo, args.runtime,
                 args.package_cache, args.output)), "All verification inputs must be explicit")
    output = args.output.resolve()
    require(not output.exists(), "Use a new independent output directory")
    output.mkdir(parents=True)
    save(output / "receiver-source.py", Path(__file__).read_bytes())
    save(output / "receiver-control.json", args.control.read_bytes())
    control = decode(args.control.read_bytes())
    proof = controller = None
    try:
        proof = FrozenGit(args.proof_repo, PROOF, TREE)
        controller = FrozenGit(args.controller_repo, CONTROLLER, CONTROLLER_TREE)
        archive, run, artifact = provider(control, output)
        manifest, members = unpack(archive, output)
        check_sources(manifest, members, proof, controller)
        inputs = check_snapshots(manifest, members, proof, controller, args.runtime, args.package_cache)
        receipts = check_receipts(manifest, members, inputs, run, artifact)
        bootstrap = check_bootstrap(manifest, members, inputs["identity"], receipts["original_run_path"], output)
        audit = check_audit(members, output)
        report = {
            "schema": "disc-finite-energy-independent-review-400c/v1",
            "status": "compiler-evidence-verified-original-contract-review-required",
            "source_commit": PROOF, "source_tree": TREE, "controller_commit": CONTROLLER,
            "producer_run_id": run["id"], "producer_run_attempt": run["run_attempt"],
            "provider_artifact_id": artifact["id"], "provider_archive_sha256": sha(archive),
            "receiver_sha256": file_sha(Path(__file__)), "identity": inputs["identity"],
            "full_project_source_files": len(inputs["project"]),
            "independently_pinned_package_source_files": len(inputs["packages"]),
            "independently_compared_runtime_files": len(inputs["runtime"]),
            "receipts": receipts, "audit": audit, "bootstrap": bootstrap,
            "scope": [
                "Original provider ZIP and all nested files hashed; all owned output bytes present.",
                "Complete project and package tracked source inventories compared with immutable Git blobs.",
                "Runtime compiler, libraries and companions compared with a separate official toolchain installation.",
                "Seven raw strict records, 42 fresh companions, full logs and native commands checked.",
                "Actual-origin/private/generated audit rows and all 14 heads/four definition bodies reconciled.",
                "Imported project/package binary bytes are not in the bounded producer artifact.",
                "Their native-build qualification and before/after stability rely on reviewed common-driver receipts, with cross-record hash consistency checked here.",
                "This receiver does not recompile Lean or independently kernel-check imported dependency binaries.",
                "When the portable main-checkpoint fallback is used, its complete original marker, eight restore records and live provider metadata are checked. The large dependency payload is not downloaded or rehashed a second time; the reviewed hosted bootstrap and unchanged native restore supply that validation.",
                "Tracked-source snapshots omit untracked source; the reviewed clean checkouts and source-free incremental cache restoration provide that provenance.",
                "The artifact preserves complete theorem types and definition bodies for separate mathematical contract review.",
            ],
            "mathematical_action_acceptance": False,
        }
        save_json(output / "review.json", report)
        print(json.dumps(report, sort_keys=True))
    except Exception as error:
        save_json(output / "rejection.json", {"status": "rejected", "error": str(error),
                                            "exception": type(error).__name__,
                                            "mathematical_action_acceptance": False})
        raise
    finally:
        if proof is not None:
            proof.close()
        if controller is not None:
            controller.close()


if __name__ == "__main__":
    main()
