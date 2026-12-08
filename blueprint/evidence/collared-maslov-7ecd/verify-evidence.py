#!/usr/bin/env python3
"""Independently read the original scoped Actions ZIP and its proof evidence.

No Lean runtime, producer imports, archive extraction, network access or build
is used. Supply run/attempt/head/source/ZIP identifiers obtained independently
from GitHub, not copied from the packet being checked. A consistent failed
packet returns zero with verdict failure-evidence-only; it never becomes a
passing compiler check. Rejected evidence returns one. Even a complete passing
packet establishes owned compiler/audit evidence only, not mathematical
acceptance, whole-project freshness, or verification of absent dependency bytes.
"""
from __future__ import annotations

import argparse
from collections import Counter
import gzip
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import tarfile
import zipfile


ACTION = "cylindrical-continuation-energy--collared-maslov"
REPOSITORY = "gexahedron/unit-vector-flows-lean"
PREFIX = "JainFirst.Unconditional.ContinuationCollaredMaslov."
IMPLEMENTATIONS = tuple(PREFIX + name for name in (
    "NativeSections", "ClosedDifference", "GeometricMaslov", "CappedMaslov",
    "SelectedApplication", "SelectedRelativeApplication", "Consumer",
))
AUDIT = PREFIX + "Audit"
ROOTS = sorted((*IMPLEMENTATIONS, AUDIT))
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
CONTRIBUTION = "ci/lean/contributions/collared-maslov-20261208-7ecd.json"
WORKFLOW = ".github/workflows/collared-maslov-check-7ecd.yml"
SOURCE_PATHS = {module.replace(".", "/") + ".lean" for module in ROOTS} | {
    *CONFIGS, CONTRIBUTION, WORKFLOW, "tools/lean/ci.py", "tools/lean/lean_gate.py",
    "tools/lean/collared_maslov_evidence_7ecd.py",
}
COMPANIONS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
COMPILER_SHA256 = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
REVIEWED_AUDIT_SHA256 = "9a54043380d92d9a8fc96e2a5f556af2acdbe9096476a9709c5001deea76e718"
STD3 = {"propext", "Classical.choice", "Quot.sound"}
PASS_STATUS = "strict-roots-passed-review-required"
FAIL_STATUSES = {"failed", "interrupted-or-invalidated"}
MAX_CONTENT = 384 * 1024**2
MAX_ARCHIVE = 128 * 1024**2
MAX_MANIFEST = 2 * 1024**2
RUN_JSON = {"run/plan.json", "run/summary.json", "run/strict-results.json",
            "run/strict-inherited.json"}
LOGS = {"run/logs/incremental.log", "run/logs/fresh-driver.log"} | {
    "run/logs/" + module + ".log" for module in ROOTS
}
STRICT_FILES = {"run/strict/" + module.replace(".", "/") + suffix
                for module in ROOTS for suffix in COMPANIONS}
REQUIRED = {
    PREFIX + "NativeSections": {
        PREFIX + "discMaslov_eq_of_plane_eq": "theorem",
        PREFIX + "maslov_eq_of_plane_eq": "theorem",
        PREFIX + "exists_originalCollaredNativeSections": "theorem",
        PREFIX + "originalCollaredNativeSections": "definition",
        PREFIX + "originalCollaredNativeSections_lower": "theorem",
        PREFIX + "originalCollaredNativeSections_upper": "theorem",
    },
    PREFIX + "ClosedDifference": {
        PREFIX + "actualCollaredSquare_end_paths_eq": "theorem",
        PREFIX + "actualCollaredClosedDifference": "definition",
        PREFIX + "actualCollaredClosedDifference_val": "theorem",
        PREFIX + "actualSewnWholeClass_sub_eq_closedDifference": "theorem",
    },
    PREFIX + "GeometricMaslov": {
        PREFIX + "exists_fullProduct_closed_discMaslovSum": "theorem",
    },
    PREFIX + "CappedMaslov": {
        PREFIX + "exists_actualCollaredDiscMaslovSum": "theorem",
        PREFIX + "cappedWindows_geometricMaslov_eq_original": "theorem",
        PREFIX + "relativeCappedWindows_geometricMaslov_eq_original": "theorem",
    },
    PREFIX + "SelectedApplication": {
        PREFIX + "selectedContinuation_geometricMaslov_of_originalPacketWeight": "theorem",
    },
    PREFIX + "SelectedRelativeApplication": {
        PREFIX + "selectedRelativeContinuation_geometricMaslov_of_originalPacketWeight": "theorem",
    },
    PREFIX + "Consumer": {
        PREFIX + "Consumer.originalMaslov_eq_of_native_tangent_readbacks": "theorem",
        PREFIX + "Consumer.originalCollared_geometric_contract": "theorem",
    },
}


class Rejected(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise Rejected(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def stream_digest(stream):
    checksum, size = hashlib.sha256(), 0
    for block in iter(lambda: stream.read(1024 * 1024), b""):
        checksum.update(block)
        size += len(block)
    return checksum.hexdigest(), size


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def read_json(data):
    def invalid_constant(value):
        raise Rejected("Non-finite JSON constant: " + value)
    return json.loads(data, object_pairs_hook=unique_object,
                      parse_constant=invalid_constant)


def is_sha(value, length=64):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{%d}" % length, value) is not None


def safe_relative(name):
    require(isinstance(name, str) and name and "\\" not in name and "\x00" not in name,
            "Invalid archive path")
    path = PurePosixPath(name)
    require(not path.is_absolute() and path.as_posix() == name
            and all(part not in ("", ".", "..") for part in path.parts),
            "Non-canonical archive path: " + name)
    return path


def safe_absolute(name):
    require(isinstance(name, str) and "\\" not in name and "\x00" not in name,
            "Invalid producer artifact path")
    path = PurePosixPath(name)
    require(path.is_absolute() and path.as_posix() == name and ".." not in path.parts,
            "Non-canonical producer artifact path: " + name)
    return path


def owned_artifact(name):
    """Recognize every basename.* companion, not just the six exported suffixes."""
    path = PurePosixPath(name)
    for module in ROOTS:
        stem = PurePosixPath(module.replace(".", "/"))
        if (path.name.startswith(stem.name + ".")
                and path.parent.parts[-len(stem.parent.parts):] == stem.parent.parts):
            return module
    return None


def owned_source_imports(source):
    """Read the literal import headers used by these eight reviewed modules.

    The source is byte-bound to the checked commit. Recording every literal
    owned import, including both public and import-all forms, avoids accepting
    an input inventory from which an owned dependency was simply omitted.
    """
    imports = set()
    for line in source.decode("utf-8").splitlines():
        match = re.fullmatch(r"\s*(?:public\s+)?import(?:\s+all)?\s+([A-Za-z_][A-Za-z_0-9.']*)\s*", line)
        if match and match.group(1).startswith(PREFIX):
            require(match.group(1) in ROOTS, "Source imports an unowned contribution module")
            imports.add(match.group(1))
    return imports


class Packet:
    def __init__(self, path, expected_zip_sha):
        require(is_sha(expected_zip_sha), "Expected ZIP SHA256 is required")
        require(path.is_file() and not path.is_symlink(), "Original ZIP must be a regular file")
        require(path.stat().st_size <= MAX_ARCHIVE + 4 * 1024**2, "ZIP exceeds scoped size budget")
        with path.open("rb") as stream:
            self.zip_sha, self.zip_bytes = stream_digest(stream)
        require(self.zip_sha == expected_zip_sha, "Original ZIP SHA256 differs from GitHub metadata")
        with zipfile.ZipFile(path) as archive:
            entries = archive.infolist()
            names = [entry.filename for entry in entries]
            require(len(names) == 3 and set(names) ==
                    {"evidence.tar.gz", "evidence.sha256", "manifest.json"},
                    "ZIP must contain exactly the three original exporter files")
            for entry in entries:
                safe_relative(entry.filename)
                mode = stat.S_IFMT(entry.external_attr >> 16)
                require(mode in (0, stat.S_IFREG) and not entry.is_dir()
                        and not entry.flag_bits & 1, "ZIP links, special entries or encryption are forbidden")
                bound = MAX_ARCHIVE if entry.filename == "evidence.tar.gz" else MAX_MANIFEST
                require(0 <= entry.file_size <= bound, "ZIP member exceeds scoped size budget")
            compressed = archive.read("evidence.tar.gz")
            checksum = archive.read("evidence.sha256").decode("ascii")
            manifest_bytes = archive.read("manifest.json")
        match = re.fullmatch(r"([0-9a-f]{64})  evidence\.tar\.gz\n", checksum)
        require(match is not None and digest(compressed) == match.group(1),
                "Original tar archive SHA256 does not match evidence.sha256")
        self.tar_sha, self.tar_bytes = digest(compressed), len(compressed)
        self.manifest_sha = digest(manifest_bytes)
        self.manifest = read_json(manifest_bytes)
        require(self.manifest["schema"] == "collared-maslov-scoped-check-evidence-7ecd/v1",
                "Unexpected evidence manifest schema")
        with gzip.GzipFile(fileobj=io.BytesIO(compressed)) as stream:
            expanded = stream.read(MAX_CONTENT + 8 * 1024**2 + 1)
        require(len(expanded) <= MAX_CONTENT + 8 * 1024**2, "Tar expansion exceeds scoped budget")
        self.tar = tarfile.open(fileobj=io.BytesIO(expanded), mode="r:")
        members = self.tar.getmembers()
        require(len(members) <= 512, "Unexpectedly large tar member inventory")
        self.members = {}
        for member in members:
            safe_relative(member.name)
            require(member.isfile() and member.sparse is None and not member.linkname,
                    "Tar links, special entries and sparse files are forbidden")
            require(member.name not in self.members, "Duplicate tar member: " + member.name)
            require(0 <= member.size <= MAX_CONTENT, "Tar member exceeds scoped budget")
            self.members[member.name] = member
        require(not expanded[self.tar.offset:].strip(b"\0"), "Tar contains unaccounted trailing bytes")
        require(self.read("manifest.json") == manifest_bytes,
                "Inner and outer manifests differ byte for byte")
        self.inventory = self.manifest["files"]
        require(isinstance(self.inventory, dict), "Manifest file inventory is not an object")
        require(set(self.members) == set(self.inventory) | {"manifest.json"},
                "Tar members and complete manifest inventory differ")
        allowed = {"source/" + name for name in SOURCE_PATHS} | RUN_JSON | LOGS | STRICT_FILES
        require(set(self.inventory) <= allowed, "Packet contains unexpected or borrowed dependency files")
        require({name for name in self.inventory if name.startswith("source/")} ==
                {"source/" + name for name in SOURCE_PATHS}, "Packet source inventory is incomplete")
        require({"run/plan.json", "run/summary.json", "run/logs/incremental.log"} <= set(self.inventory),
                "Packet omits the plan, summary or incremental log")
        total = 0
        for name, metadata in self.inventory.items():
            safe_relative(name)
            require(set(metadata) == {"sha256", "bytes"} and is_sha(metadata["sha256"])
                    and type(metadata["bytes"]) is int and metadata["bytes"] >= 0,
                    "Malformed inventory metadata for " + name)
            stream = self.tar.extractfile(self.members[name])
            require(stream is not None, "Tar file could not be read: " + name)
            with stream:
                actual_sha, actual_size = stream_digest(stream)
            require(actual_sha == metadata["sha256"] and actual_size == metadata["bytes"]
                    and actual_size == self.members[name].size,
                    "Packaged file differs from its inventory: " + name)
            total += actual_size
        require(total == self.manifest["uncompressed_bytes"] and total <= MAX_CONTENT,
                "Uncompressed inventory size is inconsistent")
        self.content_bytes = total

    def read(self, name):
        require(name in self.members, "Missing packet file: " + name)
        stream = self.tar.extractfile(self.members[name])
        require(stream is not None, "Cannot read packet file: " + name)
        with stream:
            return stream.read()

    def json(self, name):
        return read_json(self.read(name))


def git(repo, *arguments):
    return subprocess.check_output(["git", *arguments], cwd=repo, stderr=subprocess.PIPE)


def verify_binding(packet, args):
    manifest = packet.manifest
    producer = manifest["producer"]
    require(is_sha(args.pr_head, 40) and is_sha(args.source_commit, 40), "Invalid expected commit SHA")
    require(args.run_id.isdecimal() and int(args.run_id) > 0 and args.attempt > 0,
            "Invalid expected run or attempt")
    expected = {
        "GITHUB_REPOSITORY": REPOSITORY, "GITHUB_EVENT_NAME": "pull_request",
        "GITHUB_RUN_ID": args.run_id, "GITHUB_RUN_ATTEMPT": str(args.attempt),
        "GITHUB_SHA": args.source_commit, "GITHUB_WORKFLOW_SHA": args.source_commit,
        "PR_HEAD_SHA": args.pr_head,
    }
    for key, value in expected.items():
        require(producer.get(key) == value, "Producer binding differs: " + key)
    for key in ("BASE_SHA", "CHECKED_BASE_SHA"):
        require(is_sha(producer[key], 40), "Missing producer base SHA: " + key)
    if args.checked_base:
        require(producer["CHECKED_BASE_SHA"] == args.checked_base, "Checked base differs from expected metadata")
    if args.event_base:
        require(producer["BASE_SHA"] == args.event_base, "Event base differs from expected metadata")
    require(manifest["source_commit"] == args.source_commit, "Manifest source commit differs")
    require(manifest["action"] == ACTION and manifest["owned_roots"] == ROOTS
            and manifest["audit_roots"] == [AUDIT], "Manifest does not name exactly the owned action and roots")
    require(manifest["borrowed_dependency_files_included"] is False,
            "Packet incorrectly claims dependency bytes are included")
    require(manifest["acceptance"] ==
            "compiler-evidence-only-independent-axiom-and-original-contract-review-required",
            "Packet acceptance scope changed")
    plan, summary = packet.json("run/plan.json"), packet.json("run/summary.json")
    require(plan["schema"] == summary["schema"] == "jain-lean-checkpoint-v1", "Unexpected run schema")
    require(plan["action"] == ACTION and plan["roots"] == ROOTS and plan["audits"] == [AUDIT]
            and plan["whole_project"] is False, "Plan changes the exact owned-root scope")
    require(plan["source_commit"] == args.source_commit and summary["plan"] == plan,
            "Summary does not bind the exact source plan")
    require(plan["base"] == plan["comparison_base"] == producer["CHECKED_BASE_SHA"],
            "Plan does not use the checked integration base")
    require(summary["status"] == manifest["build_status"]
            and summary["status"] in FAIL_STATUSES | {PASS_STATUS}, "Unknown or conflicting build status")
    require(summary["acceptance"] == "none" and type(summary["exit_code"]) is int,
            "Summary acceptance or exit code is invalid")
    require(summary["status"] != "failed" or summary["exit_code"] != 0,
            "A failed summary has a zero exit code")
    for flag, name in (("strict_results_present", "run/strict-results.json"),
                       ("borrowed_inventory_present", "run/strict-inherited.json")):
        require(manifest[flag] is (name in packet.inventory), "Manifest presence flag differs: " + flag)
    specification = packet.json("source/" + CONTRIBUTION)
    require(specification["action"] == ACTION and sorted(specification["roots"]) == sorted(IMPLEMENTATIONS)
            and specification["audits"] == [AUDIT], "Contribution manifest roots differ")
    require(set(plan["source_sha256"]) == set(ROOTS), "Plan source-hash inventory differs")
    for module in ROOTS:
        name = "source/" + module.replace(".", "/") + ".lean"
        require(plan["source_sha256"][module] == packet.inventory[name]["sha256"],
                "Plan source hash differs: " + module)
    identity = manifest["identity"]
    require(summary["identity"] == identity and identity["schema"] == "jain-lean-checkpoint-v1",
            "Compiler/configuration identity differs between summary and manifest")
    require(identity["compiler_sha256"] == COMPILER_SHA256
            and identity["platform"] == "Linux" and identity["architecture"] == "x86_64",
            "Compiler binary digest or platform is not the pinned official Linux identity")
    require(set(identity["configuration"]) == set(CONFIGS), "Compiler configuration inventory differs")
    for name in CONFIGS:
        require(identity["configuration"][name] == packet.inventory["source/" + name]["sha256"],
                "Compiler configuration digest differs: " + name)
    cache = manifest["cache_provenance"]
    abi = digest(json.dumps(identity, sort_keys=True).encode())[:32]
    require(cache["abi_key"] == abi and cache["portable_checkpoint_included"] is False,
            "Cache ABI or packet scope differs")
    expected_key = f"lean-v1-{abi}-{args.source_commit}-collared-maslov-fast-{args.attempt}"
    require(cache["planned_actions_cache_key"] == expected_key, "Planned cache key is not source/attempt bound")
    restored = cache["restored_actions_cache_key"]
    require(restored in (None, "") or (isinstance(restored, str) and restored.startswith(f"lean-v1-{abi}-")),
            "Restored cache key has a different ABI")
    return plan, summary, abi


def verify_checkout(packet, args):
    repo = args.repo.resolve()
    checkout_commit = git(repo, "rev-parse", "HEAD").decode().strip()
    parents = git(repo, "rev-list", "--parents", "-n", "1", args.source_commit).decode().split()
    producer = packet.manifest["producer"]
    require(parents == [args.source_commit, producer["CHECKED_BASE_SHA"], args.pr_head],
            "Checked source is not the expected two-parent integration")
    require(subprocess.run(["git", "merge-base", "--is-ancestor", producer["BASE_SHA"], parents[1]],
                           cwd=repo, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0,
            "Event base is not an ancestor of the actual checked base")
    for name in sorted(SOURCE_PATHS):
        path = repo.joinpath(*PurePosixPath(name).parts)
        require(not any(parent.is_symlink() for parent in (path, *path.parents) if parent != repo.parent),
                "Checkout source path contains a symlink: " + name)
        actual = path.read_bytes()
        require(actual == packet.read("source/" + name), "Passing packet differs from current checkout: " + name)
        require(actual == git(repo, "show", args.source_commit + ":" + name),
                "Passing packet source does not match checked integration commit: " + name)
        require(actual == git(repo, "show", checkout_commit + ":" + name),
                "Current owned/config source is not committed: " + name)
    require(packet.inventory["source/" + AUDIT.replace(".", "/") + ".lean"]["sha256"] == REVIEWED_AUDIT_SHA256,
            "Exhaustive audit source changed; independent source review and repinning are required")
    require(git(repo, "rev-parse", "HEAD").decode().strip() == checkout_commit,
            "Checkout HEAD changed during verification")
    return checkout_commit


def verify_audit(log_bytes):
    rows, origins, summary = {}, {}, None
    closed_origins = set()
    kinds = {"definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}
    for line in log_bytes.decode("utf-8").splitlines():
        if "COLLARED_MASLOV_" not in line:
            continue
        require(summary is None, "Audit emitted records after its final summary")
        match = re.search(r"\bCOLLARED_MASLOV_(AXIOMS|ORIGIN|SUMMARY) (\{.*\})$", line)
        require(match is not None and line.count("COLLARED_MASLOV_") == 1, "Malformed audit marker")
        category, value = match.group(1), read_json(match.group(2))
        if category == "AXIOMS":
            require(set(value) == {"name", "module", "private", "required_public", "kind", "axioms"},
                    "Unexpected audit declaration fields")
            name, owner = value["name"], value["module"]
            require(isinstance(name, str) and name and name not in rows and owner in IMPLEMENTATIONS
                    and owner not in closed_origins, "Duplicate, late or unowned audit declaration")
            require(type(value["private"]) is bool and type(value["required_public"]) is bool
                    and value["private"] == name.startswith("_private."), "Invalid audit privacy flag")
            require(value["kind"] in kinds, "An originating declaration is an axiom or has an unknown kind")
            axioms = value["axioms"]
            require(isinstance(axioms, list) and all(isinstance(a, str) for a in axioms)
                    and len(axioms) == len(set(axioms)) and set(axioms) <= STD3,
                    "Non-Std3 or duplicate recursive axiom")
            wanted = REQUIRED[owner]
            require(value["required_public"] == (name in wanted), "Required-public inventory flag differs")
            if name in wanted:
                require(not value["private"] and value["kind"] == wanted[name],
                        "Required public declaration is private or has a different kind")
            rows[name] = value
        elif category == "ORIGIN":
            require(set(value) == {"module", "declarations", "private", "required_public"},
                    "Unexpected audit origin fields")
            owner = value["module"]
            require(owner in IMPLEMENTATIONS and owner not in origins, "Duplicate or unknown audit origin")
            own = [row for row in rows.values() if row["module"] == owner]
            require(own and type(value["declarations"]) is int and value["declarations"] == len(own)
                    and type(value["private"]) is int and value["private"] == sum(r["private"] for r in own)
                    and type(value["required_public"]) is int
                    and value["required_public"] == len(REQUIRED[owner]), "Audit origin counts differ")
            require({r["name"] for r in own if r["required_public"]} == set(REQUIRED[owner]),
                    "Origin omitted a required exported head")
            origins[owner] = value
            closed_origins.add(owner)
        else:
            require(set(value) == {"origins", "declarations", "private", "required_public", "distinct_axioms"},
                    "Unexpected audit summary fields")
            summary = value
    require(summary is not None and set(origins) == set(IMPLEMENTATIONS), "Audit lacks all seven origins and final summary")
    heads = {name for required in REQUIRED.values() for name in required}
    require(len(heads) == 18 and {name for name, row in rows.items() if row["required_public"]} == heads,
            "Audit does not cover exactly the 18 required public heads")
    axioms = {a for row in rows.values() for a in row["axioms"]}
    counts = {"origins": 7, "declarations": len(rows), "private": sum(r["private"] for r in rows.values()),
              "required_public": 18}
    for key, expected in counts.items():
        require(type(summary[key]) is int and summary[key] == expected, "Audit summary count differs: " + key)
    require(isinstance(summary["distinct_axioms"], list)
            and len(summary["distinct_axioms"]) == len(set(summary["distinct_axioms"]))
            and set(summary["distinct_axioms"]) == axioms <= STD3, "Audit summary axioms differ")
    return {**counts, "distinct_axioms": sorted(axioms), "required_public_heads": sorted(heads),
            "origins_detail": [origins[owner] for owner in IMPLEMENTATIONS],
            "audit_log_sha256": digest(log_bytes)}


def verify_strict(packet, summary, abi):
    require(summary["exit_code"] == 0, "Passing summary has nonzero exit code")
    require(set(packet.inventory) == {"source/" + name for name in SOURCE_PATHS} | RUN_JSON | LOGS | STRICT_FILES,
            "Passing packet omits or adds strict evidence files")
    results = packet.json("run/strict-results.json")
    require(results["audits"] == [AUDIT] and results["acceptance"] ==
            "compiler-results-only-independent-audit-review-required", "Strict-results scope differs")
    records = results["records"]
    require(isinstance(records, list) and len(records) == 8
            and {row["module"] for row in records} == set(ROOTS), "Strict results omit or duplicate an owned root")
    inherited = packet.json("run/strict-inherited.json")
    require(inherited["owned_roots"] == ROOTS and inherited["inputs_stable"] is True
            and inherited["acceptance"] == "dependency-progress-only", "Inherited-input scope or stability differs")
    borrowed = inherited["borrowed"]
    require(isinstance(borrowed, dict) and borrowed, "Missing inherited-input inventory")
    fresh_root, source_root, completed = None, None, set()
    available_outputs, imported_external = {}, {}
    for row in records:
        module = row["module"]
        require(row["status"] == "passed" and type(row["exit_code"]) is int and row["exit_code"] == 0
                and row["inputs_stable"] is True, "Failed or unstable strict receipt: " + module)
        source_name = module.replace(".", "/") + ".lean"
        require(row["source_sha256"] == packet.inventory["source/" + source_name]["sha256"]
                and row["compiler_sha256"] == COMPILER_SHA256, "Receipt source/compiler hash differs: " + module)
        require(row["log_sha256"] == packet.inventory["run/logs/" + module + ".log"]["sha256"],
                "Receipt log hash differs: " + module)
        command, compiler = row["command"], row["compiler_command"]
        require(isinstance(command, list) and isinstance(compiler, list)
                and len(command) == len(compiler) == 9
                and all(isinstance(value, str) for value in command + compiler)
                and command[1:] == compiler[1:]
                and compiler[1:3] == ["-DwarningAsError=true", "-j1"]
                and re.fullmatch(r"-M[1-9][0-9]*", compiler[3]) is not None
                and compiler[4] == "-o" and compiler[6] == "-i", "Strict compiler command changed")
        for name in (command[0], compiler[0], compiler[5], compiler[7], compiler[8]):
            safe_absolute(name)
        stem = module.replace(".", "/")
        require(compiler[5].endswith("/strict/" + stem + ".olean")
                and compiler[8].endswith("/" + source_name), "Receipt output/source path differs")
        current_fresh = compiler[5][:-len(stem + ".olean")].rstrip("/")
        current_source = compiler[8][:-len(source_name)].rstrip("/")
        require(re.search(r"/\.lean-ci/runs/[0-9]+/strict$", current_fresh) is not None,
                "Strict output is outside the owned fresh run namespace")
        require(compiler[7] == current_fresh + "/" + stem + ".ilean"
                and command[0] == current_source + "/.lean-ci/toolchains/" + abi + "/bin/lean"
                and compiler[0].endswith("/bin/lean"), "Receipt gate or companion path differs")
        if fresh_root is None:
            fresh_root, source_root = current_fresh, current_source
        require((current_fresh, current_source) == (fresh_root, source_root), "Receipts mix producer workspaces or runs")
        expected_outputs = {"strict/" + stem + suffix for suffix in COMPANIONS}
        require(set(row["outputs_sha256"]) == expected_outputs, "Receipt lacks the six exact output companions")
        for name, checksum in row["outputs_sha256"].items():
            require(checksum == packet.inventory["run/" + name]["sha256"], "Fresh output hash differs: " + name)
        inputs = row["imports_sha256"]
        require(isinstance(inputs, dict) and inputs, "Strict receipt lacks input inventory")
        for dependency in owned_source_imports(packet.read("source/" + source_name)):
            require(dependency in completed, "Owned direct import was not freshly checked first")
            for suffix in COMPANIONS:
                name = fresh_root + "/" + dependency.replace(".", "/") + suffix
                require(name in inputs and name in available_outputs
                        and inputs[name] == available_outputs[name],
                        "Receipt omitted or changed a direct owned import companion: " + name)
        for name, checksum in inputs.items():
            safe_absolute(name)
            require(is_sha(checksum), "Invalid imported artifact digest")
            owner = owned_artifact(name)
            if owner is not None:
                require(owner in completed and name in available_outputs and available_outputs[name] == checksum,
                        "Owned import is stale, self-imported or outside the fresh namespace: " + name)
            elif name.startswith(fresh_root + "/"):
                require(name in borrowed and borrowed[name]["sha256"] == checksum,
                        "Fresh inherited import differs from its inventory: " + name)
            else:
                require("/.lake/build/lib/lean/JainFirst" not in name,
                        "Project import bypasses the fresh namespace: " + name)
                require(name not in imported_external or imported_external[name] == checksum,
                        "External imported artifact changed between strict receipts: " + name)
                imported_external[name] = checksum
        for name, checksum in row["outputs_sha256"].items():
            available_outputs[fresh_root + "/" + name.removeprefix("strict/")] = checksum
        completed.add(module)
    sources = set()
    for target, entry in borrowed.items():
        safe_absolute(target)
        require(set(entry) == {"source", "sha256"} and is_sha(entry["sha256"]), "Malformed inherited artifact entry")
        safe_absolute(entry["source"])
        require(target.startswith(fresh_root + "/"), "Inherited target is outside this fresh run")
        relative = target.removeprefix(fresh_root + "/")
        safe_relative(relative)
        require(relative.startswith("JainFirst/") or relative.startswith("JainFirst."),
                "Inherited target is outside the project namespace")
        require(entry["source"] == source_root + "/.lake/build/lib/lean/" + relative,
                "Inherited source/target paths alias different project artifacts")
        require(owned_artifact(target) is None and owned_artifact(entry["source"]) is None,
                "An owned output was inherited from cache")
        require(entry["source"] not in sources, "Inherited inventory aliases one source twice")
        sources.add(entry["source"])
    audit = verify_audit(packet.read("run/logs/" + AUDIT + ".log"))
    return {"receipts": 8, "owned_output_companions": 48, "borrowed_inventory_entries": len(borrowed),
            "external_import_inventory_entries": len(imported_external), "audit": audit}


def verify(args, report):
    packet = Packet(args.artifact_zip, args.zip_sha256)
    try:
        plan, summary, abi = verify_binding(packet, args)
        report.update({"archive_bytes_verified": True, "producer": packet.manifest["producer"],
                       "producer_status": summary["status"], "zip_sha256": packet.zip_sha,
                       "tar_sha256": packet.tar_sha, "manifest_sha256": packet.manifest_sha,
                       "packaged_files_verified": len(packet.inventory), "content_bytes": packet.content_bytes,
                       "source_commit": plan["source_commit"], "owned_roots": ROOTS,
                       "compiler_sha256": COMPILER_SHA256, "cache_provenance": packet.manifest["cache_provenance"]})
        if summary["status"] in FAIL_STATUSES:
            partial = packet.json("run/strict-results.json")["records"] if "run/strict-results.json" in packet.inventory else []
            require(isinstance(partial, list) and len(partial) <= 8
                    and len({row["module"] for row in partial}) == len(partial)
                    and {row["module"] for row in partial} <= set(ROOTS), "Malformed partial strict inventory")
            report.update(verdict="failure-evidence-only", current_source_match_required=False,
                          partial_strict_statuses=dict(Counter(row["status"] for row in partial)))
            return
        report["checkout_commit"] = verify_checkout(packet, args)
        report["strict"] = verify_strict(packet, summary, abi)
        report.update(verdict="owned-compiler-and-audit-evidence-consistent", current_source_match_required=True,
                      current_source_bytes_match=True, owned_compiler_evidence_complete=True)
    finally:
        packet.tar.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact-zip", required=True, type=Path)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--run-id", required=True)
    parser.add_argument("--attempt", required=True, type=int)
    parser.add_argument("--pr-head", required=True)
    parser.add_argument("--source-commit", required=True, help="Expected checked integration SHA from GitHub")
    parser.add_argument("--zip-sha256", required=True, help="Expected original Actions ZIP digest from GitHub")
    parser.add_argument("--checked-base", help="Optional independently observed first-parent base SHA")
    parser.add_argument("--event-base", help="Optional independently observed event base SHA")
    parser.add_argument("--report", required=True, type=Path)
    args = parser.parse_args()
    report = {
        "schema": "collared-maslov-independent-evidence-review-7ecd/v1",
        "verdict": "rejected", "archive_bytes_verified": False,
        "owned_compiler_evidence_complete": False, "mathematical_acceptance": False,
        "whole_project_freshness": False, "imported_dependency_bytes_packaged": False,
        "limits": [
            "This reader checks original artifact bytes and the producer's compiler/audit receipts; it does not rerun Lean.",
            "Inherited and external dependency bytes are absent. Their recorded hashes/provenance are checked for consistency only.",
            "Freshness is scoped to the seven implementation roots and Audit, not the whole project.",
            "Mathematical original-contract review and the exact inherited selected-family premise remain separate.",
        ],
        "expected": {"run_id": args.run_id, "attempt": args.attempt, "pr_head": args.pr_head,
                     "source_commit": args.source_commit, "zip_sha256": args.zip_sha256},
        "verifier_sha256": digest(Path(__file__).read_bytes()),
    }
    exit_code = 0
    try:
        verify(args, report)
    except Exception as error:
        report.update(verdict="rejected", error_type=type(error).__name__, error=str(error),
                      owned_compiler_evidence_complete=False)
        exit_code = 1
    args.report.parent.mkdir(parents=True, exist_ok=True)
    temporary = args.report.with_suffix(args.report.suffix + ".tmp")
    temporary.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    temporary.replace(args.report)
    compact = {key: report[key] for key in (
        "verdict", "archive_bytes_verified", "owned_compiler_evidence_complete", "mathematical_acceptance",
    )}
    compact.update(run_id=args.run_id, attempt=args.attempt, report=str(args.report))
    for key in ("source_commit", "zip_sha256", "tar_sha256", "packaged_files_verified", "error_type", "error"):
        if key in report:
            compact[key] = report[key]
    if "strict" in report:
        compact["strict_receipts"] = report["strict"]["receipts"]
        compact["audited_declarations"] = report["strict"]["audit"]["declarations"]
        compact["required_public_heads"] = report["strict"]["audit"]["required_public"]
    print("COLLARED_MASLOV_EVIDENCE_REVIEW " + json.dumps(compact, sort_keys=True, separators=(",", ":")))
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
