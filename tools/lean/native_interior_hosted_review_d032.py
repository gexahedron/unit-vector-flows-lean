#!/usr/bin/env python3
"""Verify the exact d032 scoped compiler packet, without executing producer code.

This program reads authenticated artifact bytes, Git source objects and actual
compiler/audit records. It never invokes Lean or mutates a Git ref, source,
blueprint or mathematical status. Successful output still requires independent
mathematical review of the actual public types and complete contract bodies.
"""
from __future__ import annotations
import argparse
from collections import Counter
import gzip
import hashlib
import io
import json
import math
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tarfile
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/paper-frontier-20261209-d032"
WORKFLOW = ".github/workflows/native-interior-scoped-check-d032.yml"
PROOF_HEAD = "e0c40ba3bd9495f53750c074550e77c5d20307a0"
PROOF_ANCHOR = "7db3736d5173ddd647dcea77ec7c99486326985a"
ORIGINAL_BASE = "b7e3f4be580b0e0d5ffbffddb8a4495224da2ecd"
ACTION = "ordinary-low-dimensional-compactification--boundary-interior-charts"
RUN_ID, ATTEMPT = 48373133683, 1
PREFIX = "JainFirst.Unconditional.NativeInteriorCharts."
AUDIT = PREFIX + "AuditD032"
CONTRIBUTION = "ci/lean/contributions/native-interior-charts-d032.json"
PUBLIC_INVENTORY = "docs/validation/native-interior-charts-d032/audit-inventory-d032.json"
INVENTORY_SHA = "84ceff583cf0289be1aeab2c8f48f43c994c3cc55107fba0ecc3d0418f62c243"
COMPANIONS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
COMPILER_SHA = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
ABI = "46bc52e7df9951794fac271d46a5013a"
DONOR_RUN, DONOR_ARTIFACT = 48169698680, 16223281123
DONOR_HEAD = "8dff0128950400292d98f16e584be93e058ac31e"
DONOR_ZIP_SHA = "c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f"
DONOR_ZIP_BYTES = 3599096777
DONOR_TAR_SHA = "3d6f3eb2457059362a4cea43697333472e2b4df61c75aff7db2b14aab979b051"
DONOR_RECEIPT = "transport/native-interior-d032-donor.json"
MAX_ZIP = 132 * 1024**2
MAX_COMPRESSED = 128 * 1024**2
MAX_PAYLOAD = 384 * 1024**2
SCHEMA = "native-interior-scoped-evidence-verification-d032/v1"
STATUS = "evidence-verified-review-required"

ORIGINS = [
    "JainFirst.Unconditional.NativeInteriorCharts.BaseForwardPhysicalCore",
    "JainFirst.Unconditional.NativeInteriorCharts.BaseRank",
    "JainFirst.Unconditional.NativeInteriorCharts.BaseRankUpper",
    "JainFirst.Unconditional.NativeInteriorCharts.BaseSlice",
    "JainFirst.Unconditional.NativeInteriorCharts.BaseStratum",
    "JainFirst.Unconditional.NativeInteriorCharts.ChartIndex",
    "JainFirst.Unconditional.NativeInteriorCharts.ClassOpen",
    "JainFirst.Unconditional.NativeInteriorCharts.ConsumerD032",
    "JainFirst.Unconditional.NativeInteriorCharts.LocalDimension",
    "JainFirst.Unconditional.NativeInteriorCharts.OpenChart",
    "JainFirst.Unconditional.NativeInteriorCharts.Ordinary",
    "JainFirst.Unconditional.NativeInteriorCharts.ProperSlice",
    "JainFirst.Unconditional.NativeInteriorCharts.ProperStratum",
    "JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineChart",
    "JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum",
    "JainFirst.Unconditional.NativeInteriorCharts.Selected",
    "JainFirst.Unconditional.NativeInteriorCharts.StageClass",
    "JainFirst.Unconditional.NativeInteriorCharts.StratumTransport"
]

PINS = {
    "JainFirst/Unconditional/NativeInteriorCharts/BaseForwardPhysicalCore.lean": "50a1b8e4dae09f5d9c0f01b1eb96d001df484835f575e996870cf1eee58407e0",
    "JainFirst/Unconditional/NativeInteriorCharts/BaseRank.lean": "0bba43e28c2eb6d86467503a2fa1897f82600bb815ecd17d2a1ceaddf6ed46c4",
    "JainFirst/Unconditional/NativeInteriorCharts/BaseRankUpper.lean": "ca7f52cd7b2a233a457092d7b22d0659076c5bd7a1b0c8f8e9130178c37ae4a8",
    "JainFirst/Unconditional/NativeInteriorCharts/BaseSlice.lean": "883d2f879a7eb9129a9cdbc0bba6f6b3829c839e8e886ccc758fb27c999050d5",
    "JainFirst/Unconditional/NativeInteriorCharts/BaseStratum.lean": "646cf0fd44a02194ccab83f50a436ccc4ab54e11b14c2cbade41e05273de819a",
    "JainFirst/Unconditional/NativeInteriorCharts/ChartIndex.lean": "be5f16156f5c04a6f6f2b7608a3dd38b662ca83ea9d3f3a87c5a1471edb33d14",
    "JainFirst/Unconditional/NativeInteriorCharts/ClassOpen.lean": "0fcef573eb0a753ca40b78fe07e03c84b4bbccfa80031e23c48145881b2ac9f1",
    "JainFirst/Unconditional/NativeInteriorCharts/ConsumerD032.lean": "a2201fb2b4fffe6a20e040026a83530f03a901cdc2c01a1f7ff9706eea3cd226",
    "JainFirst/Unconditional/NativeInteriorCharts/LocalDimension.lean": "8083a8234f7f403e039d1b402e62ebee8a66e4fa0628ca1c61a4dedf755f1fd9",
    "JainFirst/Unconditional/NativeInteriorCharts/OpenChart.lean": "45ce4039a487bc921cfa699562ef076138292a3cbb2663f6b40aa99310b7397c",
    "JainFirst/Unconditional/NativeInteriorCharts/Ordinary.lean": "84e1ee8ec7e361a9b3383603266476b9f229f4978f1b30f3e7934b0088cf019a",
    "JainFirst/Unconditional/NativeInteriorCharts/ProperSlice.lean": "cb925c7c885deb571e6c0411bd70236a8fef1c5bbe1dc8c92d54a320f0b45d78",
    "JainFirst/Unconditional/NativeInteriorCharts/ProperStratum.lean": "b3d56895ca5ed65021f71ed73c3299331b74653a2d8afc9a81545c77e44cc4cf",
    "JainFirst/Unconditional/NativeInteriorCharts/RetainedTrineChart.lean": "0b966313e8c38091474d2caaf5e1db0af05ae0e9eb358960f63a63ae00426a95",
    "JainFirst/Unconditional/NativeInteriorCharts/RetainedTrineStratum.lean": "0dd90c010b3d90c83e046bf28989bc754e3d2dfd157c3a390fa1d2345c44328d",
    "JainFirst/Unconditional/NativeInteriorCharts/Selected.lean": "5766ef495460f1cc867d6d3ff1b7b6d9780abf505a051e829a3069c0c055c16b",
    "JainFirst/Unconditional/NativeInteriorCharts/StageClass.lean": "d9b209fcdf75790a0444537c15254d1b6be151cdf66873f3cf22caf6c8160300",
    "JainFirst/Unconditional/NativeInteriorCharts/StratumTransport.lean": "5bb8c12d942ad330a3d84c04622d80354c408f4c2d3cf60ef383db4f49f38c9d",
    "JainFirst/Unconditional/NativeInteriorCharts/AuditD032.lean": "38b7b4db406f3338ebd52d1f125eeb5c645f7f5f427445cc71aa8c0a73d6aa2e",
    "ci/lean/contributions/native-interior-charts-d032.json": "0b1526c68128b5a6e39da112508f3c2f7e24cbbe6b298601353fd935d6432d3a",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
    ".github/workflows/lean-ci.yml": "1810ad87399d2b1814c2b6eed86401532c14db881e8d9961d6db48a500982c45",
    "tools/lean/native_interior_scoped_evidence_d032.py": "437d58f36018ee8ed143b38bca5a2eaddfc371da54576de9ded4349faf210484",
    ".github/workflows/native-interior-scoped-check-d032.yml": "c33f6f1c6659f4fa2918dc8b1b4a354e370e03a5a0bc4ca10e4b3507d31bcd12"
}

ROOTS = sorted(ORIGINS + [AUDIT])
NEEDS = [
    "ordinary-low-dimensional-compactification--native-geometry",
    "mixed-regularity--native-quotient-coverage",
    "mixed-regularity--base-native-quotient-coverage",
    "varying-vertex-data--native-quotient-coverage",
    "local-index-gluing--proper-stage",
    "local-index-gluing--base-stage",
    "ordinary-low-dimensional-compactification--trine-compactness-selection",
]
INSTANCE_PROOFS = {
    PREFIX + "baseLocalFullnessManifold",
    PREFIX + "baseLocalFullnessExponent",
    PREFIX + "bo4BridgeFour",
}


def require(test, message):
    if not test:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def file_sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def invalid_constant(value):
    raise ValueError("Non-finite JSON value: " + value)


def js(raw):
    return json.loads(raw, object_pairs_hook=unique_keys, parse_constant=invalid_constant)


def safe_path(name, absolute=False):
    require(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
            "Invalid path")
    path = PurePosixPath(name)
    require(path.is_absolute() == absolute and str(path) == name and ".." not in path.parts,
            "Unsafe or noncanonical path: " + name)
    return path


def hex_hash(value, length=64):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{" + str(length) + "}", value) is not None


def module_path(module):
    return module.replace(".", "/") + ".lean"


def git(repo, *arguments):
    return subprocess.check_output(["git", *arguments], cwd=repo, stderr=subprocess.PIPE)


def frozen(repo, commit, path):
    return git(repo, "show", commit + ":" + path)


def verify_provider(args):
    run, artifact = js(args.run_json.read_bytes()), js(args.artifact_json.read_bytes())
    require((args.run_id, args.attempt, args.proof_head) == (RUN_ID, ATTEMPT, PROOF_HEAD),
            "This reviewer is pinned to one corrected proof run/head/attempt")
    require(run["id"] == RUN_ID and run["run_attempt"] == ATTEMPT
            and run["head_sha"] == PROOF_HEAD and run["head_branch"] == BRANCH
            and run["event"] == "pull_request" and run["path"].split("@", 1)[0] == WORKFLOW
            and run["repository"]["full_name"] == REPOSITORY
            and run["head_repository"]["full_name"] == REPOSITORY,
            "Wrong original provider run/source/branch/workflow/repository")
    require(run["status"] == "completed" and run["conclusion"] == "success",
            "The exact corrected producer has not completed successfully")
    expected = f"native-interior-scoped-check-d032-{RUN_ID}-{ATTEMPT}"
    require(artifact["name"] == expected and artifact.get("expired") is False
            and type(artifact["id"]) is int and artifact["id"] > 0
            and artifact["workflow_run"]["id"] == RUN_ID
            and artifact["workflow_run"]["head_sha"] == PROOF_HEAD
            and artifact["workflow_run"]["head_branch"] == BRANCH,
            "Wrong original provider artifact identity")
    require(type(artifact["size_in_bytes"]) is int
            and 0 < artifact["size_in_bytes"] <= MAX_ZIP
            and args.artifact.stat().st_size == artifact["size_in_bytes"],
            "Original ZIP byte length or budget differs")
    digest = file_sha(args.artifact)
    require(artifact["digest"] == "sha256:" + digest,
            "Original ZIP differs from the independently obtained provider digest")
    return run, artifact, digest


def read_packet(args):
    with zipfile.ZipFile(args.artifact) as archive:
        entries = archive.infolist()
        require(len(entries) == 3 and {item.filename for item in entries} ==
                {"manifest.json", "evidence.tar.gz", "evidence.sha256"},
                "Unexpected or duplicate original ZIP inventory")
        for item in entries:
            safe_path(item.filename)
            require(not item.is_dir() and not (item.flag_bits & 1)
                    and stat.S_IFMT(item.external_attr >> 16) in (0, stat.S_IFREG),
                    "Nonregular, linked or encrypted ZIP member")
        require(archive.getinfo("manifest.json").file_size <= 1024**2
                and archive.getinfo("evidence.sha256").file_size <= 256
                and archive.getinfo("evidence.tar.gz").file_size <= MAX_COMPRESSED
                and sum(item.file_size for item in entries) <= MAX_ZIP,
                "Expanded ZIP exceeds a declared bound")
        outer = archive.read("manifest.json")
        compressed = archive.read("evidence.tar.gz")
        sidecar = archive.read("evidence.sha256").decode("ascii")
    require(sidecar.strip() == sha(compressed) + "  evidence.tar.gz",
            "Original inner archive checksum differs")
    manifest = js(outer)
    require(isinstance(manifest["files"], dict) and len(manifest["files"]) <= 255,
            "Invalid or oversized declared tar inventory")
    contents, observed, total = {}, {}, 0
    with tarfile.open(fileobj=io.BytesIO(compressed), mode="r:gz") as archive:
        for member in archive:
            safe_path(member.name)
            require(member.isfile() and not member.linkname and member.name not in observed
                    and 0 <= member.size <= MAX_PAYLOAD and len(observed) < 256,
                    "Duplicate, nonregular, linked or oversized tar member")
            total += member.size
            require(total <= MAX_PAYLOAD + 1024**2, "Expanded tar exceeds its bound")
            stream = archive.extractfile(member)
            require(stream is not None, "Missing regular tar member data")
            digest, size, chunks = hashlib.sha256(), 0, []
            with stream:
                for block in iter(lambda: stream.read(1024 * 1024), b""):
                    size += len(block)
                    digest.update(block)
                    if not member.name.startswith("run/strict/"):
                        chunks.append(block)
            require(size == member.size, "Truncated tar member")
            observed[member.name] = {"bytes": size, "sha256": digest.hexdigest()}
            if chunks or size == 0:
                contents[member.name] = b"".join(chunks)
        tail = archive.fileobj.read(10241)
        require(len(tail) <= 10240 and not any(tail) and archive.fileobj.read(1) == b"",
                "Trailing hidden archive or payload")
    require(contents.pop("manifest.json", None) == outer, "Inner/outer manifests differ")
    observed.pop("manifest.json", None)
    require(observed == manifest["files"]
            and manifest["uncompressed_bytes"] == sum(row["bytes"] for row in observed.values())
            and manifest["uncompressed_bytes"] <= MAX_PAYLOAD,
            "Manifest does not bind the exact complete tar inventory")
    source_files = {"source/" + path for path in PINS}
    output_files = {"run/strict/" + module.replace(".", "/") + suffix
                    for module in ROOTS for suffix in COMPANIONS}
    run_files = {"run/" + name for name in
                 ("plan.json", "summary.json", "strict-results.json", "strict-inherited.json")}
    run_files |= {"run/logs/" + name for name in
                  ("incremental.log", "fresh-driver.log", *(module + ".log" for module in ROOTS))}
    require(type(manifest.get("donor_receipt_present")) is bool,
            "Missing actual donor-receipt presence flag")
    extra = {DONOR_RECEIPT} if manifest["donor_receipt_present"] else set()
    require(set(observed) == source_files | output_files | run_files | extra,
            "Missing or unexpected exact source, receipt, log or owned output member")
    return manifest, contents, observed, sha(compressed), sha(outer)


def source_binding(args, manifest, data):
    require(manifest["schema"] == "native-interior-scoped-check-evidence-d032/v1"
            and manifest["action"] == ACTION and manifest["owned_roots"] == ROOTS
            and manifest["audit_roots"] == [AUDIT]
            and manifest["proof_source_reference"] == PROOF_ANCHOR
            and manifest["acceptance"] ==
                "compiler-evidence-only-independent-axiom-and-original-contract-review-required",
            "Wrong source/action/root/acceptance scope")
    source = manifest["source_commit"]
    require(hex_hash(source, 40), "Malformed checked integration commit")
    producer = manifest["producer"]
    expected = {
        "GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(RUN_ID),
        "GITHUB_RUN_ATTEMPT": str(ATTEMPT), "GITHUB_EVENT_NAME": "pull_request",
        "GITHUB_SHA": source, "GITHUB_WORKFLOW_SHA": source, "PR_HEAD_SHA": PROOF_HEAD,
        "PR_NUMBER": "160", "PR_HEAD_REF": BRANCH,
    }
    require(all(producer.get(key) == value for key, value in expected.items()),
            "Original producer identity differs from fixed head/run/PR")
    parents = git(args.repo, "rev-list", "--parents", "-n", "1", source).decode().split()
    require(len(parents) == 3 and parents[0] == source and parents[2] == PROOF_HEAD
            and producer["CHECKED_BASE_SHA"] == parents[1],
            "Artifact does not describe the genuine checked two-parent PR merge")
    base = parents[1]
    require(hex_hash(producer["BASE_SHA"], 40), "Invalid original event-base identity")
    git(args.repo, "merge-base", "--is-ancestor", producer["BASE_SHA"], base)
    git(args.repo, "merge-base", "--is-ancestor", PROOF_ANCHOR, PROOF_HEAD)
    for path, digest in PINS.items():
        raw = data["source/" + path]
        require(sha(raw) == digest and raw == frozen(args.repo, source, path)
                and raw == frozen(args.repo, PROOF_HEAD, path),
                "Transported source/control differs from its fixed reviewed Git bytes: " + path)
    spec = js(data["source/" + CONTRIBUTION])
    require(spec == {"action": ACTION, "roots": ORIGINS, "audits": [AUDIT]},
            "Contribution does not retain the exact 18 implementation and audit roots")
    inventory_raw = frozen(args.repo, PROOF_HEAD, PUBLIC_INVENTORY)
    require(sha(inventory_raw) == INVENTORY_SHA
            and frozen(args.repo, source, PUBLIC_INVENTORY) == inventory_raw,
            "Original public/body inventory changed")
    inventory = js(inventory_raw)
    require(inventory["implementation_origins"] == ORIGINS
            and inventory["action"] == ACTION and inventory["audit"] == AUDIT
            and {row["path"]: row["sha256"] for row in inventory["implementation_files"]} ==
                {module_path(module): PINS[module_path(module)] for module in ORIGINS},
            "Public inventory does not bind all exact implementation files")
    def node(commit):
        rows = [row for row in js(frozen(args.repo, commit, "blueprint/milestones.json"))["nodes"]
                if row.get("id") == ACTION]
        require(len(rows) == 1, "Original action is absent or duplicated")
        return rows[0]
    original, current = node(ORIGINAL_BASE), node(source)
    require(original["needs"] == current["needs"] == NEEDS
            and all(current[key] == original[key] for key in ("id", "statement", "assumptions")),
            "Original statement, assumptions or ordered seven prerequisites were weakened")
    return source, base, inventory, {
        "proof_head": PROOF_HEAD, "source_commit": source, "integration_base": base,
        "original_action_commit": ORIGINAL_BASE, "original_action": original,
        "compiled_action": current, "source_control_sha256": PINS,
        "public_inventory_sha256": INVENTORY_SHA,
        "source_binding_scope": "Exact 19 owned sources and reviewed common controls; no claim that plan hashes all transitive project sources.",
    }


def verify_receipts(args, manifest, data, members, source, base):
    plan, summary, inherited, strict = (js(data["run/" + name]) for name in
        ("plan.json", "summary.json", "strict-inherited.json", "strict-results.json"))
    identity = manifest["identity"]
    source_hashes = {module: PINS[module_path(module)] for module in ROOTS}
    require(plan["schema"] == summary["schema"] == identity["schema"] == "jain-lean-checkpoint-v1"
            and plan["source_commit"] == source and plan["roots"] == ROOTS
            and plan["audits"] == [AUDIT] and plan["action"] == ACTION
            and plan["base"] == plan["comparison_base"] == base
            and plan["whole_project"] is False and plan["source_sha256"] == source_hashes,
            "Incorrect original plan identity, exact root scope or owned source hashes")
    changed = git(args.repo, "diff", "--no-renames", "--name-only", base, source, "--").decode().splitlines()
    require(plan["changed_paths"] == changed, "Plan does not describe the exact checked integration diff")
    require(summary["plan"] == plan and summary["identity"] == identity and summary["exit_code"] == 0
            and summary["status"] == manifest["build_status"] == "strict-roots-passed-review-required",
            "Actual compiler summary is unsuccessful or inconsistent")
    require(identity["platform"] == "Linux" and identity["architecture"] == "x86_64"
            and identity["compiler_sha256"] == COMPILER_SHA
            and "version 4.36.0" in identity["compiler_version"]
            and data["source/lean-toolchain"].decode().strip() == "leanprover/lean4:v4.36.0"
            and identity["configuration"] == {path: PINS[path] for path in CONFIGS}
            and sha(json.dumps(identity, sort_keys=True).encode())[:32] == ABI,
            "Actual compiler/toolchain/configuration/ABI identity differs")
    require(manifest["strict_results_present"] is True
            and manifest["borrowed_inventory_present"] is True
            and manifest["borrowed_dependency_files_included"] is False
            and inherited["owned_roots"] == ROOTS and inherited["inputs_stable"] is True
            and inherited["acceptance"] == "dependency-progress-only"
            and strict["audits"] == [AUDIT]
            and strict["acceptance"] == "compiler-results-only-independent-audit-review-required",
            "Missing, unstable or weakened original fresh/inherited evidence")
    # run_logged prints its parent command to provider stdout, outside this
    # child-output log. The reviewed source and workflow pins authenticate the
    # exact Lake command; the successful original summary binds its completion.
    # Preserve the complete incremental log without inventing a command record.
    data["run/logs/incremental.log"].decode()
    records = strict["records"]
    require(len(records) == 19 and {record["module"] for record in records} == set(ROOTS),
            "Nineteen unique fresh owned-root receipts are required")
    require(all(type(summary[key]) in (int, float) and math.isfinite(summary[key])
                for key in ("started_unix", "finished_unix", "elapsed_seconds"))
            and summary["finished_unix"] >= summary["started_unix"]
            and summary["elapsed_seconds"] >= 0, "Invalid original build timestamps")
    driver = data["run/logs/fresh-driver.log"].decode()
    by_module, remote_repo, remote_run, compiler, owned_reuse = {}, None, None, None, []
    compact = []
    for record in records:
        module = record["module"]
        require(record["status"] == "passed" and record["exit_code"] == 0
                and record["inputs_stable"] is True
                and record["source_sha256"] == source_hashes[module]
                and record["compiler_sha256"] == COMPILER_SHA,
                "Unsuccessful, unstable or differently sourced fresh root: " + module)
        command, invoked = record["compiler_command"], record["command"]
        require(len(command) == len(invoked) == 9
                and all(isinstance(item, str) for item in command + invoked)
                and command[1:4] == ["-DwarningAsError=true", "-j1", "-M6000"]
                and command[4] == "-o" and command[6] == "-i" and invoked[1:] == command[1:],
                "Fresh compiler command does not preserve exact Werror/jobs/memory/source flags")
        relative, stem = module_path(module), "strict/" + module.replace(".", "/")
        require(command[8].endswith("/" + relative) and command[5].endswith("/" + stem + ".olean"),
                "Fresh source or output path does not identify this exact module")
        rr = command[8][:-len(relative)].rstrip("/")
        rn = command[5][:-len(stem + ".olean")].rstrip("/")
        safe_path(rr, absolute=True)
        safe_path(rn, absolute=True)
        if remote_repo is None:
            remote_repo, remote_run, compiler = rr, rn, command[0]
        require((rr, rn, command[0]) == (remote_repo, remote_run, compiler)
                and re.fullmatch(re.escape(rr) + r"/\.lean-ci/runs/[0-9]+", rn)
                and command[7] == rn + "/" + stem + ".ilean"
                and invoked[0] == rr + "/.lean-ci/toolchains/" + ABI + "/bin/lean"
                and compiler.endswith("/leanprover--lean4---v4.36.0/bin/lean"),
                "Fresh roots do not share the exact real compiler/gate/private namespace")
        require(driver.count("+ " + " ".join(invoked) + "\n") == 1,
                "Fresh driver omits or duplicates the actual compiler invocation")
        log = data["run/logs/" + module + ".log"]
        text = log.decode()
        require(sha(log) == record["log_sha256"] and text in driver,
                "Complete compiler log differs from its receipt/driver binding")
        require(not re.search(r"(?m)(?:^|\s)(?:error|warning):", text),
                "Actual fresh compiler log contains a diagnostic: " + module)
        outputs = {stem + suffix: members["run/" + stem + suffix]["sha256"] for suffix in COMPANIONS}
        require(record["outputs_sha256"] == outputs
                and all(members["run/" + path]["bytes"] > 0 for path in outputs),
                "Actual owned output six-tuple differs from the original fresh receipt")
        imported = record["imports_sha256"]
        require(isinstance(imported, dict) and imported
                and all(hex_hash(digest) for digest in imported.values()),
                "Missing or malformed actual imported-file hashes")
        for path in imported:
            safe_path(path, absolute=True)
        direct = set(re.findall(
            r"(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)",
            data["source/" + relative].decode())) & set(ROOTS)
        seen_owned = set()
        for prior_module in ROOTS:
            fresh_stem = rn + "/strict/" + prior_module.replace(".", "/")
            used = {path: digest for path, digest in imported.items() if path.startswith(fresh_stem + ".")}
            if used:
                require(prior_module in by_module, "Owned root used before its successful fresh receipt")
                wanted = {rn + "/" + path: digest
                          for path, digest in by_module[prior_module]["outputs_sha256"].items()}
                require(used == wanted, "Owned import is not the exact preceding fresh six-tuple")
                seen_owned.add(prior_module)
                owned_reuse.append({"consumer": module, "import": prior_module, "companions": 6})
            require(not any(path.endswith("/" + prior_module.replace(".", "/") + suffix)
                            and path != fresh_stem + suffix
                            for path in imported for suffix in COMPANIONS),
                    "Cached or alternate-namespace owned import was substituted")
        require(direct <= seen_owned, "A direct owned import is missing from actual compiler inputs")
        require(all(type(record[key]) in (int, float) and math.isfinite(record[key])
                    for key in ("started_unix", "elapsed_seconds"))
                and summary["started_unix"] <= record["started_unix"] <= summary["finished_unix"]
                and record["elapsed_seconds"] >= 0
                and record["started_unix"] + record["elapsed_seconds"] <= summary["finished_unix"] + 0.01,
                "Fresh compiler timestamps are invalid or outside the original build")
        for prior_module in seen_owned:
            prior = by_module[prior_module]
            require(prior["started_unix"] + prior["elapsed_seconds"] <= record["started_unix"] + 0.01,
                    "Actual owned import predates its claimed fresh completion")
        by_module[module] = record
        compact.append({key: record[key] for key in
            ("module", "status", "exit_code", "inputs_stable", "source_sha256", "compiler_sha256",
             "compiler_command", "log_sha256", "outputs_sha256", "started_unix", "elapsed_seconds")}
            | {"actual_import_hash_entries": len(imported)})
    borrowed = inherited["borrowed"]
    require(isinstance(borrowed, dict) and borrowed, "Missing original inherited-byte inventory")
    for path, entry in borrowed.items():
        safe_path(path, absolute=True)
        require(path.startswith(remote_run + "/strict/") and hex_hash(entry["sha256"]),
                "Malformed inherited destination/hash")
        relative = path.removeprefix(remote_run + "/strict/")
        require(entry["source"] == remote_repo + "/.lake/build/lib/lean/" + relative,
                "Inherited record does not bind the exact original cached source")
        require(not any(relative.startswith(module.replace(".", "/") + ".") for module in ROOTS),
                "An owned root was borrowed from cache")
    fresh_outputs = {remote_run + "/" + path: digest
                     for record in records for path, digest in record["outputs_sha256"].items()}
    project_inputs, external_inputs = 0, 0
    for record in records:
        for path, digest in record["imports_sha256"].items():
            if path.startswith(remote_run + "/strict/"):
                project_inputs += 1
                if path in fresh_outputs:
                    require(fresh_outputs[path] == digest, "Fresh owned import hash changed")
                else:
                    require(path in borrowed and borrowed[path]["sha256"] == digest,
                            "Actual project import is absent or different in the inherited inventory")
            else:
                require("/JainFirst/" not in path
                        and not any(path.endswith("/JainFirst" + suffix) for suffix in COMPANIONS),
                        "A project import escaped the checked private namespace")
                external_inputs += 1
    return {
        "fresh_roots": 19, "fresh_output_companions": 114,
        "compiler_sha256": COMPILER_SHA, "compiler_version": identity["compiler_version"],
        "abi_key": ABI, "owned_import_reuses": owned_reuse,
        "borrowed_inventory_entries": len(borrowed),
        "actual_project_import_hash_bindings": project_inputs,
        "actual_external_import_hash_bindings": external_inputs,
        "actual_import_hash_entries": project_inputs + external_inputs,
        "incremental_command": ["lake", "--no-ansi", "--wfail", "build"]
            + ["+" + module + ":olean" for module in ROOTS],
        "incremental_command_binding": "The exact pinned ci.py and workflow specify this command; the original successful summary binds its completed phase. Parent invocation text is outside incremental.log; that complete child-output log is preserved without this extra claim.",
        "source_hash_scope": "The original plan hashes exactly the nineteen owned sources.",
        "dependency_check_scope": "The unchanged authenticated Lake phase traces/rebuilds dependencies; original stable imported-byte records are cross-bound, not an independent replay of absent dependency binaries.",
    }, compact


def verify_cache(args, manifest):
    run = js(args.baseline_run_json.read_bytes())
    artifact = js(args.baseline_artifact_json.read_bytes())
    require(run["id"] == DONOR_RUN and run["run_attempt"] == 1
            and run["head_sha"] == DONOR_HEAD and run["head_branch"] == "main"
            and run["event"] == "push" and run["status"] == "completed" and run["conclusion"] == "success"
            and run["path"].split("@", 1)[0] == ".github/workflows/lean-ci.yml"
            and run["repository"]["full_name"] == REPOSITORY
            and run["head_repository"]["full_name"] == REPOSITORY,
            "Wrong original full-checkpoint provider run")
    require(artifact["id"] == DONOR_ARTIFACT and artifact["name"] == "lean-checkpoint-1"
            and artifact["expired"] is False and artifact["size_in_bytes"] == DONOR_ZIP_BYTES
            and artifact["digest"] == "sha256:" + DONOR_ZIP_SHA
            and artifact["workflow_run"]["id"] == DONOR_RUN
            and artifact["workflow_run"]["head_sha"] == DONOR_HEAD,
            "Wrong original full-checkpoint provider artifact")
    require((manifest["pinned_donor_run"], manifest["pinned_donor_attempt"],
             manifest["pinned_donor_artifact"]) == (DONOR_RUN, 1, DONOR_ARTIFACT),
            "Producer changed its pinned donor identities")
    matched = manifest["incremental_cache_matched_key"]
    require(matched is None or isinstance(matched, str), "Malformed matched cache key")
    if matched:
        require(matched.startswith("lean-v1-" + ABI + "-native-interior-d032-full-48169698680-1-")
                and not manifest["donor_receipt_present"], "Incompatible cache match or stale donor receipt")
    else:
        require(manifest["donor_receipt_present"], "Owned-cache miss lacks original authenticated donor receipt")
    return {
        "matched_actions_cache_key": matched,
        "donor_run": DONOR_RUN, "donor_attempt": 1, "donor_artifact": DONOR_ARTIFACT,
        "official_donor_run_sha256": sha(args.baseline_run_json.read_bytes()),
        "official_donor_artifact_sha256": sha(args.baseline_artifact_json.read_bytes()),
        "scope": "Original provider and recorded restore provenance only; absent multi-gigabyte dependency payload is not re-downloaded or recompiled by this checker.",
    }


def verify_donor_receipt(manifest, data, cache):
    if not manifest["donor_receipt_present"]:
        return
    receipt = js(data[DONOR_RECEIPT])
    expected_run = {"id": DONOR_RUN, "run_attempt": 1, "event": "push",
                    "status": "completed", "conclusion": "success", "head_sha": DONOR_HEAD,
                    "head_branch": "main", "path": ".github/workflows/lean-ci.yml"}
    expected_artifact = {"id": DONOR_ARTIFACT, "name": "lean-checkpoint-1", "expired": False,
                         "size_in_bytes": DONOR_ZIP_BYTES, "digest": "sha256:" + DONOR_ZIP_SHA}
    expected_producer = {"GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(DONOR_RUN),
                         "GITHUB_RUN_ATTEMPT": "1", "GITHUB_EVENT_NAME": "push",
                         "GITHUB_SHA": DONOR_HEAD, "GITHUB_WORKFLOW_SHA": DONOR_HEAD}
    require(receipt["schema"] == "native-interior-d032-donor-receipt/v1"
            and receipt["run"] == expected_run and receipt["artifact"] == expected_artifact
            and receipt["checkpoint_sha256"] == DONOR_TAR_SHA
            and receipt["source_commit"] == DONOR_HEAD and receipt["producer"] == expected_producer
            and receipt["identity"] == manifest["identity"] and receipt["abi_key"] == ABI
            and receipt["donor_state"] == ".lean-ci/donor-48169698680"
            and receipt["cache"] == ".lean-ci/cache"
            and receipt["acceptance"] == "dependency-cache-only-fresh-owned-root-checks-required",
            "Authenticated donor restore receipt differs from the exact original compiler/provider")
    cache["original_restore_receipt_sha256"] = sha(data[DONOR_RECEIPT])
    cache["original_checkpoint_tar_sha256"] = DONOR_TAR_SHA


def verify_audit(data, inventory):
    categories = ("PUBLIC", "CONTRACT", "AXIOMS", "ORIGIN", "TOTAL")
    rows = {kind: [] for kind in categories}
    for line in data["run/logs/" + AUDIT + ".log"].decode().splitlines():
        match = re.search(r"NATIVE_INTERIOR_D032_(PUBLIC|CONTRACT|AXIOMS|ORIGIN|TOTAL) (\{.*\})\s*$", line)
        if match:
            rows[match[1]].append(js(match[2]))
        elif "NATIVE_INTERIOR_D032_" in line:
            raise ValueError("Malformed or truncated structured actual audit output")
    require(len(rows["PUBLIC"]) == 48 and len(rows["CONTRACT"]) == 18
            and len(rows["ORIGIN"]) == 18 and len(rows["TOTAL"]) == 1,
            "Incomplete actual public/body/origin/total audit output")
    heads = {row["name"]: {key: row[key] for key in ("module", "kind")}
             for row in inventory["required_public_heads"]}
    bodies = set(inventory["expanded_contract_bodies"])
    definitions = set(inventory["expanded_definition_bodies"])
    instances = set(inventory["expanded_instance_proof_bodies"])
    require(len(heads) == 48 and Counter(row["kind"] for row in heads.values()) ==
            Counter({"theorem": 31, "definition": 15, "inductive": 1, "constructor": 1})
            and len(bodies) == 18 and len(definitions) == 15
            and instances == INSTANCE_PROOFS and bodies == definitions | instances
            and not definitions & instances and set(inventory["allowed_recursive_axioms"]) == AXIOMS,
            "Frozen public/kernel-kind/body inventory differs from the reviewed contract")
    public = {row["name"]: row for row in rows["PUBLIC"]}
    contracts = {row["name"]: row for row in rows["CONTRACT"]}
    declarations = {row["name"]: row for row in rows["AXIOMS"]}
    origins = {row["module"]: row for row in rows["ORIGIN"]}
    require(len(public) == len(rows["PUBLIC"]) and set(public) == set(heads)
            and len(contracts) == len(rows["CONTRACT"]) and set(contracts) == bodies
            and len(declarations) == len(rows["AXIOMS"])
            and len(origins) == len(rows["ORIGIN"]) and set(origins) == set(ORIGINS),
            "Duplicate, missing or different actual-origin/public/body declaration inventory")
    kinds = {"axiom", "definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}
    for name, row in declarations.items():
        require(isinstance(name, str) and name and row["module"] in ORIGINS and row["kind"] in kinds
                and all(type(row[key]) is bool for key in ("private", "exported", "required_public"))
                and row["required_public"] == (name in heads)
                and isinstance(row["axioms"], list)
                and len(row["axioms"]) == len(set(row["axioms"])) and set(row["axioms"]) <= AXIOMS
                and type(row["type_fingerprint"]) is int and row["type_fingerprint"] >= 0,
                "Invalid originating declaration or nonstandard recursive axiom: " + name)
    type_bindings, body_bindings = {}, {}
    for name, expected in heads.items():
        p, d = public[name], declarations.get(name)
        require(d is not None and all(p[key] == d[key] == expected[key] for key in ("module", "kind"))
                and d["private"] is False and d["exported"] is True
                and p["type_fingerprint"] == d["type_fingerprint"]
                and type(p["type_fingerprint"]) is int and p["type_fingerprint"] >= 0
                and isinstance(p["type"], str) and p["type"].strip() and "⋯" not in p["type"]
                and isinstance(p["level_parameters"], list)
                and all(isinstance(level, str) for level in p["level_parameters"])
                and len(p["level_parameters"]) == len(set(p["level_parameters"])),
                "Actual complete public type/kind/origin/export binding differs: " + name)
        type_bindings[name] = {"module": p["module"], "kind": p["kind"],
                               "type_sha256": sha(p["type"].encode()),
                               "type_fingerprint": p["type_fingerprint"]}
    for name in bodies:
        row = contracts[name]
        expected_kind = "theorem" if name in instances else "definition"
        expected_body_kind = "instance_proof" if name in instances else "definition"
        require(row["module"] == heads[name]["module"]
                and row["kind"] == heads[name]["kind"] == expected_kind
                and row["body_kind"] == expected_body_kind
                and isinstance(row["body"], str) and row["body"].strip() and "⋯" not in row["body"]
                and type(row["body_fingerprint"]) is int and row["body_fingerprint"] >= 0,
                "Actual complete definition/instance-proof body differs: " + name)
        body_bindings[name] = {"module": row["module"], "kind": row["kind"],
                               "body_kind": row["body_kind"], "body_sha256": sha(row["body"].encode()),
                               "body_fingerprint": row["body_fingerprint"]}
    def count(selected):
        required = [row for row in selected if row["required_public"]]
        census = Counter(row["kind"] for row in required)
        return {
            "declarations": len(selected), "private": sum(row["private"] for row in selected),
            "exported": sum(row["exported"] for row in selected),
            "required_public": len(required), "required_theorems": census["theorem"],
            "required_definitions": census["definition"], "required_inductives": census["inductive"],
            "required_constructors": census["constructor"],
            "distinct_axioms": sorted(set().union(*(set(row["axioms"]) for row in selected))),
        }
    def matches(reported, computed):
        return all(reported[key] == value for key, value in computed.items() if key != "distinct_axioms") \
            and len(reported["distinct_axioms"]) == len(computed["distinct_axioms"]) \
            and set(reported["distinct_axioms"]) == set(computed["distinct_axioms"])
    independent_origins = {}
    for owner, reported in origins.items():
        computed = count([row for row in declarations.values() if row["module"] == owner])
        require(computed["declarations"] > 0 and matches(reported, computed),
                "Actual origin summary differs from independently counted private/generated rows")
        independent_origins[owner] = computed
    totals, reported = count(list(declarations.values())), rows["TOTAL"][0]
    require(matches(reported, totals) and reported["modules"] == 18
            and totals["required_public"] == 48 and totals["required_theorems"] == 31
            and totals["required_definitions"] == 15 and totals["required_inductives"] == 1
            and totals["required_constructors"] == 1 and reported["expanded_contract_bodies"] == 18
            and reported["expanded_definition_bodies"] == 15
            and reported["expanded_instance_proof_bodies"] == 3
            and len(reported["allowed_axioms"]) == 3 and set(reported["allowed_axioms"]) == AXIOMS,
            "Actual aggregate audit differs from the exhaustive reviewed 18-origin contract")
    return {
        "origins": independent_origins, "totals": totals, "public_types": type_bindings,
        "contract_bodies": body_bindings,
        "expanded_contract_bodies": 18, "expanded_definition_bodies": 15,
        "expanded_instance_proof_bodies": 3,
        "expression_check": "The pinned Audit checks actual Lean expressions for metavariables, free variables, loose bound variables and incomplete printing. These records retain full pretty-printed values, not serialized expression ASTs.",
    }, rows


def readable_files(args, data, source_info, receipt_info, compact, audit, rows):
    require(not args.readable.exists(), "Refusing to overwrite an existing readable evidence directory")
    args.readable.mkdir(parents=True)
    files, storage = {}, {}
    def save(name, raw):
        safe_path(name)
        require("/" not in name and len(raw) <= MAX_PAYLOAD, "Oversized or non-flat readable output")
        path = args.readable / name
        with path.open("xb") as stream:
            stream.write(raw)
        files[name] = {"bytes": len(raw), "sha256": sha(raw)}
    def compressed(name, member):
        raw = data[member]
        buffer = io.BytesIO()
        with gzip.GzipFile(filename="", mode="wb", fileobj=buffer, compresslevel=6, mtime=0) as stream:
            stream.write(raw)
        payload = buffer.getvalue()
        require(gzip.decompress(payload) == raw, "Complete gzip round-trip differs from the original member")
        save(name, payload)
        storage[name] = {
            "original_tar_member": member, "uncompressed_bytes": len(raw), "uncompressed_sha256": sha(raw),
            "compressed_bytes": len(payload), "compressed_sha256": sha(payload),
            "parameters": {"filename": "", "mtime": 0, "compresslevel": 6},
            "complete_roundtrip_verified": True,
        }
    save("audit-public-types.json", encoded(rows["PUBLIC"]))
    save("audit-contract-bodies.json", encoded(rows["CONTRACT"]))
    save("audit-origins.json", encoded({"origins": rows["ORIGIN"], "total": rows["TOTAL"][0],
                                      "independently_counted": audit["totals"]}))
    save("audit-declarations.jsonl", b"".join(
        (json.dumps(row, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n").encode()
        for row in rows["AXIOMS"]))
    save("source-snapshot.json", encoded(source_info))
    save("receipt-summary.json", encoded({"compiler_evidence": receipt_info, "records": compact}))
    for name in ("plan.json", "summary.json", "strict-results.json"):
        save(name, data["run/" + name])
    compressed("audit.log.gz", "run/logs/" + AUDIT + ".log")
    compressed("strict-inherited.json.gz", "run/strict-inherited.json")
    compressed("incremental.log.gz", "run/logs/incremental.log")
    compressed("fresh-driver.log.gz", "run/logs/fresh-driver.log")
    if DONOR_RECEIPT in data:
        save("donor-receipt.json", data[DONOR_RECEIPT])
    require(len(files) == (14 if DONOR_RECEIPT in data else 13)
            and sum(row["bytes"] for row in files.values()) <= MAX_PAYLOAD,
            "Readable evidence inventory or aggregate budget differs")
    return files, storage


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("repo", "artifact", "run-json", "artifact-json", "baseline-run-json",
                 "baseline-artifact-json", "output", "readable"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--proof-head", required=True)
    parser.add_argument("--run-id", type=int, required=True)
    parser.add_argument("--attempt", type=int, required=True)
    args = parser.parse_args()
    require(not args.output.exists(), "Refusing to overwrite previous verification evidence")
    run, artifact, zip_digest = verify_provider(args)
    manifest, data, members, tar_digest, manifest_digest = read_packet(args)
    source, base, inventory, source_info = source_binding(args, manifest, data)
    compiler, compact = verify_receipts(args, manifest, data, members, source, base)
    cache = verify_cache(args, manifest)
    verify_donor_receipt(manifest, data, cache)
    audit, rows = verify_audit(data, inventory)
    readable, storage = readable_files(args, data, source_info, compiler, compact, audit, rows)
    result = {
        "schema": SCHEMA, "status": STATUS, "mathematical_acceptance": False,
        "proof_head": PROOF_HEAD, "source_commit": source, "integration_base": base, "action": ACTION,
        "independent_checker_sha256": file_sha(Path(__file__)),
        "official_run": {"id": RUN_ID, "attempt": ATTEMPT, "metadata_sha256": sha(args.run_json.read_bytes())},
        "artifact": {"id": artifact["id"], "name": artifact["name"], "zip_sha256": zip_digest,
                     "zip_bytes": args.artifact.stat().st_size,
                     "metadata_sha256": sha(args.artifact_json.read_bytes()),
                     "inner_tar_sha256": tar_digest, "manifest_sha256": manifest_digest,
                     "inventory_files": len(members), "uncompressed_bytes": manifest["uncompressed_bytes"]},
        "source_binding": source_info, "compiler_evidence": compiler, "cache_provenance": cache,
        "exhaustive_audit": audit, "readable_files": readable, "gzip_storage": storage,
        "limits": [
            "Evidence verification only: independent mathematical assessment of the actual public types, full contract bodies and original statement remains required.",
            "The exact GitHub execution and pinned compiler/common build gates remain trusted infrastructure.",
            "The original plan hashes nineteen owned sources; no complete transitive source rehash is inferred from that plan.",
            "Borrowed dependency binaries are not transported or recompiled by this checker; their original stable imported-byte records are preserved and cross-bound.",
            "No producer Python or transported executable is imported or executed, and no Lean compiler, branch ref or blueprint status is changed.",
        ],
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("xb") as stream:
        stream.write(encoded(result))
    print("NATIVE_INTERIOR_D032_EVIDENCE_VERIFIED " + json.dumps({
        "schema": SCHEMA, "status": STATUS, "proof_head": PROOF_HEAD,
        "source_commit": source, "run_id": RUN_ID, "attempt": ATTEMPT,
        "fresh_roots": 19, "fresh_output_companions": 114, "actual_origins": 18,
        "public_heads": 48, "contract_bodies": 18, "mathematical_acceptance": False,
        "report_sha256": file_sha(args.output), "readable_files": len(readable),
    }, sort_keys=True), flush=True)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, subprocess.CalledProcessError,
            zipfile.BadZipFile, tarfile.TarError, RecursionError, UnicodeError) as error:
        print(json.dumps({"schema": SCHEMA, "status": "rejected", "reason": str(error),
                          "mathematical_acceptance": False}), file=sys.stderr)
        sys.exit(1)


