#!/usr/bin/env python3
"""Authenticate original compact common-checker evidence at exact proof 642491 with lossless audit formatting.

No producer release is accepted until its immutable published identities and
source bytes are pinned below. The old hosted/transport checkers are unchanged.
Historical outer-ZIP digest metadata is not a historical byte-verification
claim. The actual new provider ZIP and its complete checkpoint are checked here.
"""
from __future__ import annotations
import argparse
import base64
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
REPOSITORY_ID = 1477884363
PROOF = "64249185c6924e54ab153103e1688ec4a5a0ea0d"
PROOF_TREE = "7d1726b6d7281e35fbdc07643c663a1911e01eef"
OLD = "4f41a7ea1d547ea2f6720bb0976fc0af765f7f51"
OLD_RUN, OLD_ARTIFACT, OLD_BYTES = 48121840750, 16194439975, 3288991255
OLD_DIGEST = "79d54cb0e140a240142baac353fc91797a481ced7bdb93e791a81908de62c717"
BASE_HASH = "3d69f4fa269ac74c51b0f31ec192c1293abcdcc363c005e84eff737b5c2e90df"
OLD_HOSTED_HASH = "6d21b7b0185df43c3794c2a4359f1917b3eae4aaf6ed9f50a19925b8d3fcbbe5"
PRESERVATION_HASH = "b43e96192a1dcb4bb8a40786e11bb6d5949a314de9986a98d6d7c8a17125a81d"
CLOSURE_HASH = "e0e68a30b76d041d04ee58706d9181b367a1157d04de7d89d08af25736ecc1e8"
NEW_SOURCE_HASH = "a3a602c92c8872a76615f2c6b49817abc8f9447177f09d6e0d32f8a2b2d52623"
WORKFLOW = ".github/workflows/autonomous-weights-cached-check-6c82.yml"
CONTROLLER = "tools/lean/autonomous_weights_cached_check_6c82.py"
BRANCH = "evidence/autonomous-weights-6c82-quiet-check"
TARGETS = ["JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Retained",
           "JainFirst.Unconditional.CylindricalEndBlocks.Characters"]
NEW = {"JainFirst.Unconditional.AutonomousContinuationWeights." + x for x in ("Matrix", "Consumer", "Audit")}
# Filled only from the actual independently authenticated publication. An absent
# pin fails closed before any full execution review or acceptance is possible.
RELEASE = {'commit': '999c287f334063426a6133a1c684ef215cc44d09', 'tree': '3f071cc3944e59ea5972350b90ef138a4416f15a', 'parent': '3d62684634541edda97a9a5b2bcae3f8805d4b32', 'run': 48218742406, 'attempt': 1, 'workflow_id': 446290296, 'job': 148013176371, 'artifact_name': 'autonomous-weights-cached-raw-6c82-48218742406-1', 'files': {'.github/workflows/autonomous-weights-cached-check-6c82.yml': '05d7fe7001fea88a96e5973b42e617b9c77554a97400775717e079041bfd3f8e', 'tools/lean/autonomous_weights_cached_check_6c82.py': 'f7856160d43309030e08bab8f8abe058acb2e671caee0acb05707052c7949877'}, 'required_steps': ['Check out the workflow controller', 'Check out the exact designated proof source', 'Install the pinned Lean toolchain', 'Obtain the historical source tree for input comparison', 'Authenticate and restore the exact successful common checkpoint', 'Restore the exact complete quiet native cache', 'Require and record the exact quiet native cache hit', 'Restore locked package sources and official mathlib cache', 'Qualify sources and permit only the observed bounded cache frontier', 'Require complete native coverage before any compiler build', 'Plan exactly seven implementation roots and their exhaustive audit', 'Run unchanged common incremental and fresh eight-root checks', 'Package raw fresh evidence without the borrowed cache', 'Publish compact raw evidence and cache qualification']}
ORIGINAL_QUERY_PROOF = "3f924377866a9811ab9d4de8891e681ade14f1e9"
ORIGINAL_QUERY_TREE = "28415ab9f9a51f686b663083dd50f5c21f20afc2"
ORIGINAL_AUDIT_HASH = "332d423851e90b532fabb98454e2a03bbf7f80b14e1ea0edca0eead60e7a802b"
COMPACT_AUDIT_HASH = "1d1560326ea8f9681db37a578577f75a1f37a315f8f7428b68713466514ca4e1"
WARM_REQUIRED_STEPS = (
    "Restore the exact complete quiet native cache",
    "Require and record the exact quiet native cache hit",
    "Require complete native coverage before any compiler build",
)
MIB = 1024**2
MAX_OUTER, MAX_INNER, MAX_JSON, MAX_LOG = 512*MIB, 512*MIB, 32*MIB, 96*MIB
OUTER_NAMES = {"checkpoint.tar.gz", "checkpoint.sha256", "raw-packet.json", "provenance.json",
               "native-hydration.json", "native-hydration.log", "source-qualification.json",
               "source-qualification.log", "common-fetch.log", "common-pack.log",
               "cache-producer-run.json", "cache-producer-jobs.json", "cache-producer-artifacts.json",
               "cache-producer-artifact.json", "cache-coverage.json", "quiet-native-cache-restore.json"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with Path(path).open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def object_pairs(pairs):
    value = {}
    for name, item in pairs:
        require(name not in value, "Duplicate JSON key: " + name)
        value[name] = item
    return value


def read(path, maximum=MAX_INNER):
    path = Path(path)
    require(path.is_file() and not path.is_symlink() and path.stat().st_size <= maximum,
            "Missing/nonregular/oversize input: " + str(path))
    return json.loads(path.read_text(), object_pairs_hook=object_pairs)


def write(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".tmp")
    with temporary.open("x") as output:
        output.write(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def canonical(name):
    p = PurePosixPath(name)
    return (bool(name) and bool(p.parts) and len(name) <= 1024 and not p.is_absolute()
            and p.as_posix() == name and all(x not in {"", ".", ".."} for x in p.parts)
            and "\\" not in name and not any(ord(x) < 32 for x in name))


def copy_member(source, target, expected):
    target.parent.mkdir(parents=True, exist_ok=True)
    h, total = hashlib.sha256(), 0
    with target.open("xb") as output:
        while block := source.read(min(MIB, expected-total+1)):
            total += len(block)
            require(total <= expected, "Member exceeds declared size")
            h.update(block)
            output.write(block)
    require(total == expected, "Short archive member")
    return {"sha256": h.hexdigest(), "bytes": total}


class LimitedReader:
    def __init__(self, source, maximum):
        self.source, self.maximum, self.total = source, maximum, 0

    def read(self, size=-1):
        left = self.maximum-self.total
        value = self.source.read(left+1 if size < 0 else min(size, left+1))
        self.total += len(value)
        require(self.total <= self.maximum, "Decompressed checkpoint exceeds budget")
        return value


def load_base(path):
    require(sha(path) == BASE_HASH, "Independent base reviewer differs from reviewed bytes")
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("direct_review_base_6c82", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def metadata_header(path, m):
    value = {}
    with Path(path).open() as source:
        parser = m.JSONStream(source)
        parser.take("{")
        while parser.peek() != "}":
            key = parser.value()
            parser.take(":")
            require(key not in value, "Duplicate checkpoint metadata key")
            if key == "files_sha256":
                parser.skip()
                value[key] = None
            else:
                value[key] = parser.value()
            if parser.peek() != ",":
                break
            parser.take(",")
        parser.take("}")
        require(parser.peek() == "", "Trailing checkpoint JSON bytes")
    return value


def primary_auth(primary, controller_source):
    require(RELEASE is not None, "No actual producer release is pinned; acceptance is disabled")
    p = RELEASE
    run, jobs, artifact, commit = [read(primary / name, MAX_JSON) for name in
                                  ("run.json", "jobs.json", "artifact.json", "commit.json")]
    require(commit["sha"] == p["commit"] and commit["tree"]["sha"] == p["tree"]
            and [x["sha"] for x in commit["parents"]] == [p["parent"]], "Controller commit/tree/parent differs")
    require(run["id"] == p["run"] and run["run_attempt"] == p["attempt"] and run["workflow_id"] == p["workflow_id"]
            and run["path"] == WORKFLOW and run["event"] == "push" and run["head_branch"] == BRANCH
            and run["head_sha"] == p["commit"] and run["head_commit"]["id"] == p["commit"]
            and run["head_commit"]["tree_id"] == p["tree"] and run["status"] == "completed"
            and run["conclusion"] == "success"
            and all(run[k]["id"] == REPOSITORY_ID and run[k]["full_name"] == REPOSITORY
                    for k in ("repository", "head_repository")), "Primary controller run identity/status differs")
    require(jobs["total_count"] == len(jobs["jobs"]) <= 100, "Incomplete primary jobs")
    matches = [j for j in jobs["jobs"] if j["id"] == p["job"]]
    require(len(matches) == 1, "Exact controller job missing or duplicated")
    job = matches[0]
    require(job["run_id"] == p["run"] and job["run_attempt"] == p["attempt"] and job["head_sha"] == p["commit"]
            and job["name"] == "check" and job["status"] == "completed" and job["conclusion"] == "success",
            "Primary controller job identity/status differs")
    for name in p["required_steps"]:
        steps = [s for s in job["steps"] if s["name"] == name]
        require(len(steps) == 1 and steps[0]["status"] == "completed" and steps[0]["conclusion"] == "success",
                "Required actual workflow step did not succeed: " + name)
    require(artifact["name"] == p["artifact_name"] and artifact["expired"] is False
            and 0 < artifact["size_in_bytes"] <= MAX_OUTER + MIB
            and re.fullmatch(r"sha256:[0-9a-f]{64}", artifact["digest"])
            and artifact["workflow_run"]["id"] == p["run"]
            and artifact["workflow_run"]["head_sha"] == p["commit"]
            and artifact["workflow_run"]["repository_id"] == artifact["workflow_run"]["head_repository_id"] == REPOSITORY_ID,
            "Primary compact artifact identity/digest/size differs")
    entries = read(primary / "source-files.json", MAX_JSON)
    require(len(entries) == len(p["files"]), "Published controller source inventory differs")
    seen = set()
    for entry in entries:
        request, response = entry["request"], entry["response"]
        name = request["path"]
        require(name in p["files"] and name not in seen, "Unexpected/duplicate controller source")
        seen.add(name)
        require(request["repository_full_name"] == REPOSITORY and request["ref"] == p["commit"]
                and request["encoding"] == response["encoding"] == "base64"
                and response["display_url"] == "https://github.com/"+REPOSITORY+"/blob/"+p["commit"]+"/"+name,
                "Controller source response is not pinned to the published commit")
        raw = base64.b64decode("".join(response["content"].split()), validate=True)
        require(hashlib.sha256(raw).hexdigest() == p["files"][name]
                and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == response["sha"]
                and (controller_source / name).read_bytes() == raw, "Published controller source bytes differ")
    log_path = primary / "job.log"
    require(log_path.is_file() and not log_path.is_symlink() and log_path.stat().st_size <= MAX_LOG, "Missing/oversize primary job log")
    checkouts = re.findall(r"git log -1 --format=['\"]?%H['\"]?\s*\n[^\n]*?([0-9a-f]{40})", log_path.read_text())
    require(checkouts == [p["commit"], PROOF], "Actual controller/proof checkout order or identities differ")
    return artifact


def extract_outer(path, destination, artifact):
    require(path.is_file() and not path.is_symlink() and path.stat().st_size == artifact["size_in_bytes"]
            and sha(path) == artifact["digest"][7:], "Actual new provider ZIP bytes differ")
    files, seen = {}, set()
    with zipfile.ZipFile(path) as archive:
        infos = archive.infolist()
        require(len(infos) <= len(OUTER_NAMES)+1, "Unexpected outer ZIP member count")
        total = 0
        for item in infos:
            name = item.filename.rstrip("/") if item.is_dir() else item.filename
            require(canonical(name) and name not in seen and not (item.flag_bits & 1), "Unsafe/duplicate/encrypted ZIP member")
            seen.add(name)
            mode = stat.S_IFMT(item.external_attr >> 16)
            require(mode in {0, stat.S_IFREG, stat.S_IFDIR}, "Nonregular ZIP member")
            if item.is_dir():
                require(name == "empty-evidence-cache" and item.file_size == 0, "Unexpected ZIP directory")
                continue
            require(name in OUTER_NAMES and mode != stat.S_IFDIR and 0 <= item.file_size <= MAX_OUTER,
                    "Unexpected/oversize outer member")
            if name.endswith(".json"):
                require(item.file_size <= MAX_JSON, "Outer JSON exceeds bound")
            if name.endswith(".log"):
                require(item.file_size <= MAX_LOG, "Outer log exceeds bound")
            total += item.file_size
        require(total <= MAX_OUTER and shutil.disk_usage(destination.parent).free >= total+MAX_INNER+64*MIB,
                "Outer artifact exceeds file/disk budget")
        destination.mkdir()
        for item in infos:
            if not item.is_dir():
                with archive.open(item) as source:
                    files[item.filename] = copy_member(source, destination / item.filename, item.file_size)
    require(set(files) == OUTER_NAMES, "Missing/extra controller evidence files")
    checksum = (destination / "checkpoint.sha256").read_text()
    require(re.fullmatch(r"[0-9a-f]{64}  checkpoint\.tar\.gz\n?", checksum)
            and sha(destination / "checkpoint.tar.gz") == checksum.split()[0], "Inner compressed checkpoint checksum differs")
    return files


def extract_checkpoint(path, destination, m):
    files, total = {}, 0
    destination.mkdir()
    with gzip.open(path, "rb") as raw:
        limited = LimitedReader(raw, MAX_INNER+16*MIB)
        with tarfile.open(fileobj=limited, mode="r|") as archive:
            for item in archive:
                require(item.type in {tarfile.REGTYPE, tarfile.AREGTYPE} and not item.sparse
                        and canonical(item.name) and item.name not in files and len(files) < 4096,
                        "Unsafe/duplicate checkpoint member")
                require((not files and item.name == "checkpoint.json") or item.name.startswith("runs/"),
                        "Compact checkpoint must contain only its marker and actual latest run")
                total += item.size
                require(0 <= item.size <= MAX_INNER and total <= MAX_INNER, "Checkpoint exceeds raw byte budget")
                with archive.extractfile(item) as source:
                    files[item.name] = copy_member(source, destination / item.name, item.size)
        while limited.read(MIB):
            pass
    marker = destination / "checkpoint.json"
    require(marker.stat().st_size <= MAX_JSON, "Compact checkpoint marker exceeds bound")
    inventory = {}
    for name, digest in m.stream_map(marker, "files_sha256"):
        require(canonical(name) and name.startswith("runs/") and name not in inventory
                and re.fullmatch(r"[0-9a-f]{64}", digest), "Unsafe/duplicate/non-evidence checkpoint inventory")
        inventory[name] = digest
    require(set(files) == set(inventory) | {"checkpoint.json"}
            and all(files[name]["sha256"] == digest for name, digest in inventory.items()),
            "Complete checkpoint inventory differs from actual member bytes")
    prefixes = {"/".join(PurePosixPath(name).parts[:2]) for name in inventory}
    require(len(prefixes) == 1 and re.fullmatch(r"runs/[0-9]+", next(iter(prefixes))), "Checkpoint does not have one actual latest run")
    return next(iter(prefixes)), files, metadata_header(marker, m)


def verify_audit_rendering_transition(repo, m):
    """Bind an old import-discovery receipt to an explicitly reviewed header-preserving edit.

    This is an inference about import names, not a new native query or compiler receipt.
    The original query JSON, source hashes, commands and raw stdout remain untouched.
    """
    require(m.git(repo, "rev-parse", ORIGINAL_QUERY_PROOF + "^{tree}").decode().strip() == ORIGINAL_QUERY_TREE,
            "Original native-query proof tree changed")
    unchanged = [m.source_name(module) for module in m.ROOTS]
    unchanged += [*m.CONFIGS, m.MANIFEST, "tools/lean/ci.py", "tools/lean/lean_gate.py"]
    for name in unchanged:
        previous = m.git(repo, "show", ORIGINAL_QUERY_PROOF + ":" + name)
        current = m.git(repo, "show", PROOF + ":" + name)
        require(previous == current == (repo / name).read_bytes(),
                "Audit-only transfer changed a mathematical source or build control: " + name)
    name = m.source_name(m.AUDIT)
    previous = m.git(repo, "show", ORIGINAL_QUERY_PROOF + ":" + name)
    current = m.git(repo, "show", PROOF + ":" + name)
    require(hashlib.sha256(previous).hexdigest() == ORIGINAL_AUDIT_HASH
            and hashlib.sha256(current).hexdigest() == COMPACT_AUDIT_HASH == m.AUDIT_HASH
            and current == (repo / name).read_bytes(), "Audit rendering transition differs from exact reviewed bytes")
    # This fixed boundary is after every module/import directive in both pinned sources.
    boundary = b"\n/-! Exhaustive actual-origin,"
    require(previous.count(boundary) == current.count(boundary) == 1,
            "Pinned Audit header boundary missing or duplicated")
    old_header, new_header = previous.split(boundary, 1)[0], current.split(boundary, 1)[0]
    require(old_header == new_header, "Audit module/import header changed")
    return {"original_query_proof": ORIGINAL_QUERY_PROOF, "current_proof": PROOF,
            "original_receipt_sha256": NEW_SOURCE_HASH,
            "old_audit_sha256": ORIGINAL_AUDIT_HASH, "new_audit_sha256": COMPACT_AUDIT_HASH,
            "identical_import_header_sha256": hashlib.sha256(old_header).hexdigest(),
            "unchanged_mathematical_sources": [m.source_name(module) for module in m.ROOTS],
            "basis": "Byte-identical module/import header transfers only the independent expected import names; the old query receipt retains its original source identity. The new authenticated controller must still run actual native source qualification on all 1802 current sources, then unchanged fresh8, companion, import and exhaustive audit checks.",
            "raw_queries_relabelled": False, "compiler_receipts_relabelled": False}


def verify_qualification(upload, source, repo, m, preservation_path, closure_path, new_source_path):
    p = RELEASE
    provenance, native, qualified, raw_packet = [read(upload / name, MAX_JSON) for name in
        ("provenance.json", "native-hydration.json", "source-qualification.json", "raw-packet.json")]
    helpers = {name: source["source_sha256"][name] for name in (*m.CONFIGS, "tools/lean/ci.py", "tools/lean/lean_gate.py")}
    producer = {"GITHUB_RUN_ID": str(p["run"]), "GITHUB_RUN_ATTEMPT": str(p["attempt"]),
                "GITHUB_WORKFLOW_SHA": p["commit"], "GITHUB_SHA": p["commit"], "GITHUB_EVENT_NAME": "push"}
    require(provenance["kind"] == "raw-owned-evidence-only" and provenance["acceptance"] == "none"
            and provenance["proof_commit"] == PROOF and provenance["cache_source_commit"] == OLD
            and provenance["common_helpers_and_configuration_sha256"] == helpers
            and provenance["controller_commit"] == p["commit"] and provenance["controller_sha256"] == p["files"][CONTROLLER]
            and provenance["workflow"] == producer and provenance["fetch_exit_code"] == 0
            and provenance["outer_artifact_digest"] == {"value": "sha256:"+OLD_DIGEST,
                "basis": "authenticated GitHub metadata; outer ZIP is not independently rehashed here"},
            "Actual controller/cache provenance differs")
    old_run, old_jobs, old_artifacts, old_artifact = [read(upload / name, MAX_JSON) for name in
        ("cache-producer-run.json", "cache-producer-jobs.json", "cache-producer-artifacts.json", "cache-producer-artifact.json")]
    require(old_run["id"] == OLD_RUN and old_run["run_attempt"] == 1 and old_run["head_sha"] == OLD
            and old_run["event"] == "push" and old_run["head_branch"] == "main"
            and old_run["path"] == ".github/workflows/lean-ci.yml" and old_run["status"] == "completed"
            and old_run["conclusion"] == "success" and old_run["head_repository"]["full_name"] == REPOSITORY,
            "Historical primary producer identity differs")
    require(old_artifact["id"] == OLD_ARTIFACT and old_artifact["name"] == "lean-checkpoint-1"
            and old_artifact["size_in_bytes"] == OLD_BYTES and old_artifact["digest"] == "sha256:"+OLD_DIGEST
            and old_artifact["expired"] is False and old_artifact["workflow_run"]["id"] == OLD_RUN
            and old_artifact["workflow_run"]["head_sha"] == OLD
            and [x["id"] for x in old_artifacts["artifacts"] if x["name"] == "lean-checkpoint-1"] == [OLD_ARTIFACT]
            and old_jobs["jobs"] and all(x["conclusion"] == "success" for x in old_jobs["jobs"]),
            "Historical primary artifact/jobs differ")
    require(native["command"] == ["lake", "--no-build", "--rehash", "--no-ansi", "--wfail", "build",
                                   *["+"+target+":olean" for target in TARGETS]]
            and native["proof_commit"] == PROOF and native["acceptance"] == "cache-qualification-only"
            and native["exit_code"] in (0, 3), "Unexpected native no-build qualification outcome")
    env = native["environment"]
    require(all(env[k] == v for k, v in {"LAKE_ARTIFACT_CACHE":"true", "LAKE_RESTORE_ARTIFACTS":"true",
                "LAKE_OVERRIDE_LEAN":"true", "JAIN_LEAN_JOBS":"1", "JAIN_LEAN_MEMORY_MIB":"10000"}.items()),
            "Native qualification changed the common gate/cache environment")
    require(sha(preservation_path) == PRESERVATION_HASH and sha(closure_path) == CLOSURE_HASH
            and sha(new_source_path) == NEW_SOURCE_HASH,
            "Independent original source-preservation inputs changed")
    preservation, closure = read(preservation_path, MAX_JSON), read(closure_path, MAX_JSON)
    expected = {row["module"]: row for row in preservation["sources"]}
    discovered = read(new_source_path, MAX_JSON)
    require(set(closure) == set(expected) and set(discovered["modules"]) == NEW
            and discovered["proof_commit"] == ORIGINAL_QUERY_PROOF and discovered["existing_closure_sha256"] == CLOSURE_HASH
            and discovered["compiler_sha256"] == m.COMPILER_HASH
            and len(discovered["raw_queries"]) == 3
            and {row["module"] for row in discovered["raw_queries"]} == NEW
            and all(row["exit_code"] == 0 and row["stderr"] == ""
                    and row["compiler_sha256"] == m.COMPILER_HASH
                    and row["command"][1] == "--src-deps"
                    and row["source_sha256"] == discovered["modules"][row["module"]]["source_sha256"]
                    for row in discovered["raw_queries"]),
            "Additive native source discovery does not cover exactly the three new owned modules")
    require(source["audit_rendering_transition"] == verify_audit_rendering_transition(repo, m),
            "Audit-only source transfer changed during review")
    # Separate inferred expectations; never alter the raw historical receipt or its source hashes.
    transferred = {}
    for module, row in discovered["modules"].items():
        old_bytes = m.git(repo, "show", ORIGINAL_QUERY_PROOF + ":" + m.source_name(module))
        require(hashlib.sha256(old_bytes).hexdigest() == row["source_sha256"],
                "Original native query source does not match its original Git object: " + module)
        transferred[module] = {"imports": list(row["imports"]),
            "source_sha256": source["source_sha256"][m.source_name(module)]}
    closure = {**closure, **transferred}
    require(len(expected) == 1799 and set(closure) == set(expected) | NEW
            and qualified["proof_commit"] == PROOF and qualified["cache_source_commit"] == OLD
            and qualified["existing_project_count"] == 1799 and qualified["roots"] == sorted(m.OWNED)
            and qualified["new_project_modules"] == sorted(NEW) and set(qualified["modules"]) == set(closure)
            and qualified["acceptance"] == "none", "Qualified native source closure differs")
    for module, row in qualified["modules"].items():
        name = m.source_name(module)
        raw = (repo / name).read_bytes()
        blob = hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
        require(row["source"] == name and row["source_sha256"] == closure[module]["source_sha256"] == hashlib.sha256(raw).hexdigest()
                and row["proof_git_blob"] == blob and set(row["project_imports"]) == set(closure[module]["imports"]),
                "Actual native-qualified source differs: " + module)
        if module in expected:
            require(row["cache_source_git_blob"] == blob == expected[module]["git_blob_sha"]
                    and row["source_sha256"] == expected[module]["source_sha256"], "Historical imported source differs: " + module)
        else:
            require(row["cache_source_git_blob"] is None, "New owned source was treated as historical")
    lock = read(repo / "lake-manifest.json", MAX_JSON)
    expected_packages = [{"name": x["name"], "revision": x["rev"], "url": x["url"], "tracked_sources_clean": True}
                         for x in lock["packages"] if x["type"] == "git"]
    require(len(expected_packages) == len(lock["packages"]) and qualified["packages"] == expected_packages,
            "Actual package qualification differs from the exact source lock")
    require(raw_packet["kind"] == "raw-owned-evidence-only" and raw_packet["acceptance"] == "none"
            and raw_packet["complete_reusable_cache"] is False and raw_packet["proof_commit"] == PROOF
            and raw_packet["archive_sha256"] == sha(upload / "checkpoint.tar.gz")
            and raw_packet["archive_bytes"] == (upload / "checkpoint.tar.gz").stat().st_size,
            "Raw compact checkpoint declaration differs from actual bytes")
    coverage = verify_cache_coverage(upload, native, qualified, m)
    require(native["exit_code"] == coverage["native_exit_code"] == 0
            and coverage["status"] == "complete-compatible-cache"
            and coverage["observed_missing_frontier"] == coverage["allowed_existing_warmup"] == []
            and coverage["unaffected_project_count"] == 1799
            and coverage["recorded_unaffected_companions"] == 1799 * 6,
            "This rerun requires complete native cache coverage before fresh compilation")
    restore = read(upload / "quiet-native-cache-restore.json", MAX_JSON)
    require(restore == {
        "acceptance": "none",
        "cache_key": "lean-v1-46bc52e7df9951794fac271d46a5013a-3d62684634541edda97a9a5b2bcae3f8805d4b32-autonomous-weights-partial-1",
        "cache_hit": True, "cache_path": "proof/.lean-ci/cache",
        "cache_scope": "refs/heads/evidence/autonomous-weights-6c82-quiet-check",
        "producer_run": 48212077138, "producer_attempt": 1,
        "producer_controller": "3d62684634541edda97a9a5b2bcae3f8805d4b32",
        "proof_commit": PROOF, "consumer_workflow_commit": p["commit"],
        "consumer_run": str(p["run"]), "consumer_attempt": str(p["attempt"]),
        "qualification": "Exact cache transport match only; historical source qualification, native rehash and all eight fresh roots remain required"},
        "Actual quiet native cache transport receipt differs from exact producer/consumer pins")
    coverage["quiet_native_cache_restore"] = restore
    coverage["quiet_native_cache_restore_sha256"] = sha(upload / "quiet-native-cache-restore.json")
    return provenance, native, raw_packet, coverage



def verify_cache_coverage(upload, native, qualified, m):
    frontier = {"JainFirst.Pairwise." + name for name in (
        "NativeCylindricalAlignedReadback", "NativeCylindricalAdmissibleWindowGeometry",
        "NativeCylindricalGraphEndClasses", "NativeCylindricalEndAmbientMap",
        "NativeCylindricalTraceSphereCoefficient", "CylindricalGraphFredholmTangents",
        "NativeCylindricalRetainedSpectralWeight", "CobordismFixedBoundaryWeightedSideTangent",
        "NativeCylindricalAdmissibleEndGeometry", "NativeCylindricalBrokenCharactersRemaining",
        "HamiltonianImageNativeCounts")}
    coverage = read(upload / "cache-coverage.json", MAX_JSON)
    require(native["initial_diagnostic_run"] == 48201492329
            and native["initial_diagnostic_artifact"] == 16237331431
            and native["initial_diagnostic_artifact_sha256"] == "093558c26570b00a4e459890e2806afa499a9fbdf205689bec1ebdb06e1e7fe2",
            "Partial-cache optimization is not tied to the actual preserved initial diagnostic")
    code = native["exit_code"]
    require(type(code) is int and code in {0, 3}, "Unexpected native qualification exit status")
    log = (upload / "native-hydration.log").read_text()
    affected = set()
    if code == 3:
        building = re.findall(r"^.*? Building (JainFirst(?:\.[A-Za-z_][A-Za-z_0-9']*)*)$", log, re.M)
        reported = re.findall(r"^- (JainFirst(?:\.[A-Za-z_][A-Za-z_0-9']*)*)$", log, re.M)
        errors = [line for line in log.splitlines() if line.startswith("error:")]
        require(len(building) == len(reported) == 11 and set(building) == set(reported) == frontier
                and errors == ["error: target is out-of-date and needs to be rebuilt"] * 11,
                "Raw native log differs from the exact allowed11-miss frontier")
        affected = set(frontier)
        graph = qualified["modules"]
        while True:
            downstream = {name for name, row in graph.items() if name not in NEW
                          and any(dep in affected for dep in row["project_imports"])}
            if downstream <= affected:
                break
            affected |= downstream
        require(len(affected) == 33, "Derived existing-source warmup scope differs from exactly33")
    else:
        require(not any(line.startswith("error:") for line in log.splitlines()),
                "Complete-cache qualification log contains a native error")
    existing = set(qualified["modules"]) - NEW
    cached = existing - affected
    expected_status = "bounded-partial-compatible-cache" if affected else "complete-compatible-cache"
    require(len(existing) == 1799 and len(cached) == (1766 if affected else 1799)
            and native["status"] == expected_status
            and native["allowed_existing_warmup_count"] == len(affected)
            and native["unaffected_project_count"] == len(cached)
            and coverage["proof_commit"] == PROOF and coverage["cache_source_commit"] == OLD
            and coverage["no_build_exit_code"] == code
            and coverage["observed_missing_frontier"] == (sorted(frontier) if affected else [])
            and coverage["allowed_existing_warmup"] == sorted(affected)
            and coverage["new_owned_sources"] == sorted(NEW)
            and coverage["unaffected_project_count"] == len(cached)
            and coverage["acceptance"] == "none"
            and set(coverage["unaffected_output_sets_sha256"]) == cached,
            "Actual cache-coverage record differs from independently derived source scope")
    for module, outputs in coverage["unaffected_output_sets_sha256"].items():
        stem = ".lake/build/lib/lean/" + module.replace(".", "/")
        require(set(outputs) == {stem + suffix for suffix in m.PARTS}
                and all(isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{64}", digest) for digest in outputs.values()),
                "Cached source lacks exactly six recorded native companion identities: " + module)
    return {"native_exit_code": code, "status": expected_status,
            "observed_missing_frontier": sorted(frontier) if affected else [],
            "allowed_existing_warmup": sorted(affected), "unaffected_project_count": len(cached),
            "recorded_unaffected_companions": len(cached) * len(m.PARTS),
            "raw_native_log_sha256": sha(upload / "native-hydration.log"),
            "raw_cache_coverage_sha256": sha(upload / "cache-coverage.json"),
            "scope": "Authenticated frozen producer rehashed all recorded cached companions. This is optimization/source qualification only; proof acceptance additionally requires the unchanged complete fresh8/output/import/audit gates."}


def verify_common(run_dir, checkpoint_path, prefix, checkpoint, source, repo, m):
    checked = PROOF
    report = {}
    plan, summary = read(run_dir / 'plan.json'), read(run_dir / 'summary.json')
    inherited, results = read(run_dir / 'strict-inherited.json'), read(run_dir / 'strict-results.json')
    require(plan['schema'] == 'jain-lean-checkpoint-v1' and plan['action'] == m.ACTION
            and plan['roots'] == sorted(m.OWNED) and plan['audits'] == [m.AUDIT]
            and plan['whole_project'] is False and plan['source_commit'] == checked,
            'Hosted plan does not select the exact original eight roots')
    expected_sources = {module: source['source_sha256'][m.source_name(module)] for module in m.OWNED}
    require(plan['source_sha256'] == expected_sources, 'Hosted plan source hashes differ')
    require(summary['plan'] == plan and summary['schema'] == 'jain-lean-checkpoint-v1'
            and summary['exit_code'] == 0 and summary['status'] == 'strict-roots-passed-review-required'
            and summary['identity'] == checkpoint['identity'], 'Raw common summary is unsuccessful or mismatched')
    identity = summary['identity']
    require(identity['compiler_sha256'] == m.COMPILER_HASH and identity['compiler_version'] == m.COMPILER_VERSION
            and identity['platform'] == 'Linux' and identity['architecture'] == 'x86_64'
            and identity['configuration'] == {n: source['source_sha256'][n] for n in m.CONFIGS},
            'Actual hosted compiler/configuration identity differs from reviewed source')
    require(inherited['owned_roots'] == sorted(m.OWNED) and inherited['inputs_stable'] is True,
            'Missing exact common inherited-input stability receipt')
    require(results['audits'] == [m.AUDIT] and len(results['records']) == 8
            and {r['module'] for r in results['records']} == set(m.OWNED), 'Missing/duplicated exact strict receipt')
    records = {r['module']: r for r in results['records']}
    # Source headers are pinned bytes. This replicates only the owned DAG;
    # it does not trust the order asserted by the producer's summary.
    edges = {}
    for module in m.OWNED:
        raw = (repo / m.source_name(module)).read_text()
        imports = re.findall(r'(?m)^\s*(?:public\s+)?import(?:\s+all)?\s+([A-Za-z_][A-Za-z_0-9.\x27]*)', raw)
        edges[module] = [x for x in imports if x in m.OWNED]
    ordered, visiting = [], set()
    def visit(module):
        require(module not in visiting, 'Owned source import cycle')
        if module in ordered:
            return
        visiting.add(module)
        for dep in edges[module]:
            visit(dep)
        visiting.remove(module)
        ordered.append(module)
    for module in plan['roots']:
        visit(module)
    require([r['module'] for r in results['records']] == ordered, 'Common strict order differs from exact owned source DAG')
    original_prefix = prefix
    expected_raw_files = {original_prefix + '/' + p.relative_to(run_dir).as_posix(): sha(p)
                          for p in run_dir.rglob('*') if p.is_file()}
    for name, value in m.stream_map(checkpoint_path, 'files_sha256'):
        if name.startswith('runs/'):
            require(expected_raw_files.pop(name, None) == value, 'Original raw run member omitted or changed: ' + name)
    require(not expected_raw_files, 'Scoped run files absent from original checkpoint inventory')
    total_imports = 0
    for module in ordered:
        r = records[module]
        require(r['status'] == 'passed' and r['exit_code'] == 0 and r['inputs_stable'] is True
                and r['compiler_sha256'] == m.COMPILER_HASH and r['source_sha256'] == expected_sources[module],
                'Failed/stale strict compiler record: ' + module)
        command = r['compiler_command']
        require(len(command) == 9 and command[1:4] == ['-DwarningAsError=true', '-j1', '-M10000']
                and command[4] == '-o' and command[6] == '-i'
                and command[8].endswith('/' + m.source_name(module)), 'Unexpected actual hosted strict invocation')
        original_repo = command[8][:-len(m.source_name(module))].rstrip('/')
        original_run = original_repo + '/.lean-ci/' + original_prefix
        stem = 'strict/' + module.replace('.', '/')
        require(command[5] == original_run + '/' + stem + '.olean'
                and command[7] == original_run + '/' + stem + '.ilean'
                and r['command'][1:] == command[1:]
                and r['command'][0].startswith(original_repo + '/.lean-ci/toolchains/')
                and r['command'][0].endswith('/bin/lean'), 'Hosted output/gate path mismatch')
        expected_outputs = {stem + suffix for suffix in m.PARTS}
        require(set(r['outputs_sha256']) == expected_outputs, 'Strict record lacks exactly six output companions')
        for name, value in r['outputs_sha256'].items():
            require(sha(run_dir / name) == value, 'Actual owned companion bytes differ: ' + name)
        log = run_dir / 'logs' / (module + '.log')
        require(sha(log) == r['log_sha256'], 'Actual compiler log bytes differ: ' + module)
        imports = r['imports_sha256']
        require(imports and all(re.fullmatch('[0-9a-f]{64}', value) for value in imports.values()), 'Empty or malformed native import inventory')
        total_imports += len(imports)
        for name, value in imports.items():
            if name.startswith(original_run + '/strict/'):
                relative = name[len(original_run) + 1:]
                owner = next((x for x in m.OWNED if relative in {'strict/' + x.replace('.', '/') + s for s in m.PARTS}), None)
                if owner:
                    require(ordered.index(owner) < ordered.index(module) and records[owner]['outputs_sha256'][relative] == value,
                            'Fresh root imported stale owned bytes')
                else:
                    require(name in inherited['borrowed'] and inherited['borrowed'][name]['sha256'] == value,
                            'Project import is not bound by common inherited stability receipt')
            else:
                compiler_root = str(Path(command[0]).parent.parent)
                overlay_root = str(Path(r['command'][0]).parent.parent)
                require(name.startswith(original_repo + '/.lake/packages/') or name.startswith(compiler_root + '/lib/lean/')
                        or name.startswith(overlay_root + '/lib/lean/'),
                        'Unrecognized external/runtime import provenance path: ' + name)
            if name.endswith('.olean'):
                root = name[:-len('.olean')]
                require(all(root + suffix in imports for suffix in m.PARTS), 'Native import inventory omits artifact companions: ' + name)
        for borrowed in inherited['borrowed']:
            require(not any(borrowed == original_run + '/strict/' + x.replace('.', '/') + suffix
                            for x in m.OWNED for suffix in m.PARTS), 'Owned cached output leaked into borrowed namespace')
    report['audit'] = m.audit_review(run_dir / 'logs' / (m.AUDIT + '.log'))
    report['strict_order'] = ordered
    report['actual_owned_output_companions_rehashed'] = 48
    report['raw_direct_import_file_entries'] = total_imports
    report['compiler_identity'] = identity
    return report, original_repo, original_run



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primary", type=Path)
    parser.add_argument("--controller-source", type=Path)
    parser.add_argument("--zip", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--repo", type=Path, default=Path("/tmp/jain-6c82d078fe7b"))
    parser.add_argument("--base-reviewer", type=Path, default=Path("/tmp/jain-6c82-recovery-phase/verifier-compact/base-review-compact.py"))
    parser.add_argument("--source-preservation", type=Path, default=Path("/tmp/jain-6c82-old-cache-source-preservation.json"))
    parser.add_argument("--closure", type=Path, default=Path("/tmp/jain-6c82-build/project-closure.json"))
    parser.add_argument("--new-source-deps", type=Path, default=Path("/tmp/jain-6c82-new-owned-source-deps.json"))
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--preflight", action="store_true")
    args = parser.parse_args()
    report = {"schema":"jain-6c82-direct-compact-checkpoint-review/v3", "accepted":False,
              "blueprint_status":"open", "reviewer_sha256":sha(Path(__file__)),
              "base_reviewer_sha256":BASE_HASH, "proof_gate_source_sha256":OLD_HOSTED_HASH}
    pending = None
    try:
        m = load_base(args.base_reviewer)
        source = m.source_review(args.repo, PROOF)
        source["audit_rendering_transition"] = verify_audit_rendering_transition(args.repo, m)
        report["source"] = source
        if args.preflight:
            report["status"] = "exact-proof-source-preflight-only-no-execution-acceptance"
            report["producer_release_pinned"] = RELEASE is not None
            write(args.report, report)
            print(json.dumps({"status":report["status"],"accepted":False}))
            return 0
        require(all(x is not None for x in (args.primary,args.controller_source,args.zip,args.output)),
                "Full review requires independent primary, controller source, actual ZIP and new output directory")
        require(not args.output.exists(), "Refusing to overwrite existing evidence")
        require(RELEASE is not None and set(WARM_REQUIRED_STEPS) <= set(RELEASE["required_steps"]),
                "The exact complete-cache workflow steps must be included in the actual producer pins")
        artifact = primary_auth(args.primary, args.controller_source)
        input_names = ("run.json","jobs.json","artifact.json","commit.json","source-files.json","job.log")
        inputs = {n:sha(args.primary/n) for n in input_names}
        args.output.parent.mkdir(parents=True,exist_ok=True)
        pending = Path(tempfile.mkdtemp(prefix="."+args.output.name+"-pending-",dir=args.output.parent))
        outer = extract_outer(args.zip,pending/"upload",artifact)
        prefix, inventory, checkpoint = extract_checkpoint(pending/"upload/checkpoint.tar.gz",pending/"checkpoint",m)
        require(checkpoint["schema"] == "jain-lean-checkpoint-v1" and checkpoint["source_commit"] == PROOF,
                "Common checkpoint was not packed from the exact proof source")
        require(checkpoint["producer"] == {"GITHUB_REPOSITORY":REPOSITORY,"GITHUB_RUN_ID":str(RELEASE["run"]),
            "GITHUB_RUN_ATTEMPT":str(RELEASE["attempt"]),"GITHUB_WORKFLOW_SHA":RELEASE["commit"],
            "GITHUB_EVENT_NAME":"push","GITHUB_SHA":RELEASE["commit"]},"Common checkpoint controller identity differs")
        provenance,native,raw_packet,coverage = verify_qualification(pending/"upload",source,args.repo,m,args.source_preservation,args.closure,args.new_source_deps)
        proof,original_repo,original_run = verify_common(pending/"checkpoint"/prefix,pending/"checkpoint/checkpoint.json",
                                                       prefix,checkpoint,source,args.repo,m)
        require(original_repo.endswith("/proof") and raw_packet["run"] == original_run
                and raw_packet["status"] == "strict-roots-passed-review-required"
                and provenance["identity"] == checkpoint["identity"],"Actual proof/state/compiler path binding differs")
        env = native["environment"]
        abi = Path(env["LAKE_CACHE_DIR"]).name
        require(env["LAKE_CACHE_DIR"] == original_repo+"/.lean-ci/cache/"+abi
                and env["LEAN_SYSROOT"] == original_repo+"/.lean-ci/toolchains/"+abi
                and env["LEAN"] == env["LEAN_SYSROOT"]+"/bin/lean", "Native gate/cache path differs from common state")
        require(inputs == {n:sha(args.primary/n) for n in input_names} and sha(args.zip)==artifact["digest"][7:]
                and all(sha(args.controller_source/n)==h for n,h in RELEASE["files"].items())
                and sha(args.base_reviewer)==BASE_HASH, "Independent authentication inputs changed during review")
        report.update(proof)
        report.update(accepted=True,status="full-autonomous-coefficient-theorem-evidence-accepted",
                      producer=RELEASE,artifact={"id":artifact["id"],"bytes":artifact["size_in_bytes"],"digest":artifact["digest"]},
                      independent_primary_sha256=inputs,outer_inventory=outer,complete_checkpoint_members=len(inventory),
                      native_cache_qualification=coverage,
                      blueprint_reason="Frozen broader moving-track prerequisite remains Open; no structural refreeze or invented Conditional premise.",
                      historical_cache_scope="Historical outer digest is primary metadata only; reviewed unchanged common fetch verifies inner checksum/ABI/full member inventory. This exact rerun separately requires complete native cache qualification; that optimization evidence does not grant proof acceptance. No fabricated historical outer-byte receipt.",
                      import_provenance_scope="Authenticated frozen controller, exact original proof checkout, locked native source/cache qualification and common inherited-input stability. The complete new evidence checkpoint and all48 owned companions were independently rehashed locally; omitted inherited compiled payloads were not recompiled locally.")
        write(pending/"acceptance.json",report)
        pending.rename(args.output)
        pending=None
        write(args.report,report)
        print(json.dumps({"accepted":True,"output":str(args.output),"blueprint_status":"open"}))
        return 0
    except Exception as error:
        if pending is None and report["accepted"]:
            print(json.dumps({"status":"verified-output-published-reporting-failed","accepted":True,
                              "output":str(args.output),"error":type(error).__name__+": "+str(error)}),file=sys.stderr)
            return 2
        if pending is not None:
            shutil.rmtree(pending)
        report.update(accepted=False,status="rejected-or-incomplete",error=type(error).__name__+": "+str(error))
        write(args.report,report)
        print(json.dumps({"accepted":False,"error":report["error"]}),file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
