#!/usr/bin/env python3
"""Unlaunched blueprint publication skeleton; missing pins fail closed.

This controller publishes only a reviewed one-edge/status metadata correction.
It cannot fabricate proof acceptance. Its source, helper, request, full durable
replay, accepted report, exact destination parent and branch need final review.
"""
from __future__ import annotations

import argparse
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tempfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
CONTROLLER_BRANCH = "evidence/autonomous-weights-6c82-blueprint-publisher"
OWNED_PR_BRANCH = "codex/autonomous-continuation-weights-20261209-6c82"
PROOF = "64249185c6924e54ab153103e1688ec4a5a0ea0d"
PROOF_TREE = "7d1726b6d7281e35fbdc07643c663a1911e01eef"
ACTION = "cylindrical-comparison--autonomous-continuation-weights"
REMOVED_PREREQUISITE = "capped-weights--continuation-moving-track-labels"
BASE = "blueprint/evidence/autonomous-continuation-weights-6c82"
HISTORY = BASE + "/structural-refreeze-before/"
BUILDER = "blueprint/build.py"
BUILDER_SHA256 = "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3"
REQUIRED_COMMITS = (
    PROOF,
    "3f924377866a9811ab9d4de8891e681ade14f1e9",
    "c952a73b297e3bfbe27fb8a72f28eb74abba758b",
    "4f41a7ea1d547ea2f6720bb0976fc0af765f7f51",
)
OWNED = tuple(
    "JainFirst/Unconditional/CylindricalAutonomousContinuationWeights/" + name + ".lean"
    for name in ("UpperTransport", "View", "Class", "Evaluation", "Retained")
) + tuple(
    "JainFirst/Unconditional/AutonomousContinuationWeights/" + name + ".lean"
    for name in ("Matrix", "Consumer", "Audit")
)
METADATA = (
    "blueprint/milestones.json", "blueprint/atomic/catalogue.json",
    "blueprint/evidence/complete-source-audit.json", "blueprint/frozen.json",
    "blueprint/frozen_layout.json", "blueprint/frozen.lock.json",
)
GENERATED = ("blueprint/index.html", "blueprint/dependency_graph.svg")
HISTORY_FILES = tuple(HISTORY + name for name in (
    "original-action.json", "frozen.json", "frozen_layout.json", "frozen.lock.json", "layout_areas.json"
))
REVISION = BASE + "/structural-revision.json"
ALLOWLIST = set(METADATA + GENERATED + HISTORY_FILES + (REVISION,))

# Unset until root has the actual accepted packet, its durable publication and
# final independently reviewed helper/request. No acceptance stub is generated.
TARGET_BRANCH = OWNED_PR_BRANCH
APPROVED_PARENT = "40803ed7a1b0d3a4b874a15097d9f8adc511ba5b"
SPARSE_INPUTS = "tools/lean/autonomous_weights_blueprint_inputs_6c82.json"
SPARSE_INPUTS_SHA256 = "34d0e065a5d08e40a6eda372ddf1b7ae7d2dd4e04b2cfa0bcc889db84ac8043b"
DIRECTORY_INPUTS = ("JainFirst/", "ci/lean/", "tools/lean/", BASE + "/")
ROOT_INPUTS = ("AGENTS.md", "JainFirst.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json")
PINS = {
    "helper": {"path": BASE + "/prepare_structural_publication.py", "sha256": "40d3e8479d544befcc48ad6c96ab132e80de688703d0e7046e6e11209536a6b3"},
    "request": {"path": BASE + "/publication-request.json", "sha256": "c95af09c39620bb702566c1673998c3904e54e8d52802d8d8216280748823438"},
    "accepted_report": {"path": BASE + "/verification.json", "sha256": "45c79ef4b0bf7584685f78efe42575fdc3bd43ba9b5eabc66f242c5dd4d2157d"},
    "final_original_contract_review": {"path": BASE + "/final-original-contract-review.json", "sha256": "4de5fb0ec39389a599f34d9ea49416eacc5c3254b1e8ed2d523afb399b5f6db4"},
    "replay": {"path": BASE + "/replay.py", "sha256": "f993fcdb173eed743b9516367ebc91f85306ee5cd18d03aa475f5e522fbeeaf8"},
    "packet_inventory": {"path": BASE + "/packet-inventory.json", "sha256": "2afdaee948a34b0477649170079d352180f6eb6f938f22c52d219b57c15ef682"},
    "source_closure": {"path": BASE + "/reviewers/existing-source-closure.json.gz", "sha256": "87a0526b2ed3bf5f93c3cc3a9de26eb78f3f1d990aa4cf42ffe70b5e8250e247"},
}
CLOSURE_DECODED_SHA256 = "e0e68a30b76d041d04ee58706d9181b367a1157d04de7d89d08af25736ecc1e8"


def require(value, message):
    if not value:
        raise ValueError(message)


def digest(path):
    with Path(path).open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def no_duplicate_keys(items):
    value = {}
    for key, item in items:
        require(key not in value, "Duplicate JSON key")
        value[key] = item
    return value


def read(path):
    return json.loads(Path(path).read_bytes(), object_pairs_hook=no_duplicate_keys)


def config():
    require(TARGET_BRANCH == OWNED_PR_BRANCH,
            "Draft remains blocked: exact owned PR branch must be pinned and reviewed")
    require(isinstance(APPROVED_PARENT, str) and re.fullmatch("[0-9a-f]{40}", APPROVED_PARENT),
            "Draft remains blocked: approved target parent is unset")
    for name, pin in PINS.items():
        path = PurePosixPath(pin["path"])
        require(path.as_posix() == pin["path"] and not path.is_absolute()
                and ".." not in path.parts and pin["path"].startswith(BASE + "/"),
                "Pinned input is outside this evidence packet: " + name)
        require(isinstance(pin["sha256"], str) and re.fullmatch("[0-9a-f]{64}", pin["sha256"]),
                "Draft remains blocked: actual immutable input hash is unset: " + name)
    require(len(ALLOWLIST) == 14, "Incorrect publication write scope")
    require(isinstance(SPARSE_INPUTS_SHA256, str) and re.fullmatch("[0-9a-f]{64}", SPARSE_INPUTS_SHA256),
            "Draft remains blocked: final parent-specific sparse inventory hash is unset")
    location = Path(__file__).resolve().parents[2] / SPARSE_INPUTS
    require(digest(location) == SPARSE_INPUTS_SHA256, "Reviewed sparse inventory bytes changed")
    inventory = read(location)
    require(inventory["schema"] == "jain-6c82-blueprint-sparse-inputs/v1"
            and inventory["parent"] == APPROVED_PARENT
            and inventory["builder_sha256"] == BUILDER_SHA256,
            "Sparse input inventory is not bound to the approved parent and unchanged builder")
    wanted = sorted(set("/" + name for name in (*DIRECTORY_INPUTS, *ROOT_INPUTS, *inventory["explicit_inputs"])))
    require(inventory["sparse_patterns"] == wanted, "Sparse patterns differ from the exact reviewed input list")
    require(all(re.fullmatch(r"/[A-Za-z0-9_./-]+", name) for name in wanted)
            and all("/../" not in name and "/./" not in name for name in wanted),
            "Sparse input contains unsupported glob or noncanonical syntax")
    require(set(inventory["input_git_blobs"]) == set(inventory["explicit_inputs"]),
            "Sparse input Git inventory is incomplete")
    return inventory


def collect_inputs(repo, commit, check_materialized=False):
    """Read only required metadata Git objects; never enumerate blob sizes."""
    def git_read(*args):
        return subprocess.check_output(["git", "-C", str(repo), *args], stderr=subprocess.PIPE)
    require(re.fullmatch("[0-9a-f]{40}", commit), "Input collection requires an immutable commit")
    tree = {}
    for row in git_read("ls-tree", "-r", "-z", commit).split(b"\0"):
        if row:
            metadata, name = row.split(b"\t", 1)
            mode, kind, oid = metadata.decode().split()
            if kind == "blob":
                tree[name.decode()] = (mode, oid)
    builder = git_read("show", commit + ":" + BUILDER)
    require(hashlib.sha256(builder).hexdigest() == BUILDER_SHA256, "Builder changed before inventory derivation")
    required = set(ROOT_INPUTS) | set(METADATA) | set(GENERATED) | {
        BUILDER, "blueprint/template.html", "blueprint/archive_template.html",
        "blueprint/archived.html", "blueprint/bundled.html", "blueprint/archived.json",
        "blueprint/layout_areas.json", "blueprint/math-references.json",
        "blueprint/atomic/manifest.json", "blueprint/atomic/before-milestones.json",
        "blueprint/atomic/before-math-references.json", "blueprint/atomic/catalogue.json",
        "blueprint/atomic/coverage.json", "blueprint/atomic/decisions.json",
        "blueprint/pruning/manifest.json", "blueprint/pruning/before-milestones.json",
        "blueprint/pruning/catalogue.json", "blueprint/pruning/decisions.json",
        "blueprint/pruning/catalogue-math-references.json",
    }
    cache = {}
    def record(name):
        required.add(name)
        if name not in cache:
            cache[name] = json.loads(git_read("show", commit + ":" + name), object_pairs_hook=no_duplicate_keys)
        return cache[name]
    active = record("blueprint/milestones.json")
    require(active["meta"].get("atomicPlan"), "Unexpected non-atomic blueprint requires a new inventory review")
    for name in record("blueprint/atomic/manifest.json")["preserved"]:
        required.add("blueprint/" + name)
    for name in record("blueprint/pruning/manifest.json")["before"]:
        required.add("blueprint/pruning/" + name)
    for name in record("blueprint/frozen.lock.json")["files"]:
        required.add("blueprint/" + name)
    documents = [active] + [record(name) for name in (
        "blueprint/atomic/before-milestones.json", "blueprint/atomic/catalogue.json",
        "blueprint/pruning/before-milestones.json", "blueprint/pruning/catalogue.json", "blueprint/archived.json"
    )]
    for document in documents:
        for node in document["nodes"]:
            required.update(node["files"])
    catalogue = record("blueprint/atomic/catalogue.json")
    for packet in catalogue.get("sourceEvidence", {}).values():
        required.update(row["path"] for row in packet.get("records", []))
    if active["meta"].get("sourceAudit"):
        required.update(record("blueprint/" + active["meta"]["sourceAudit"])["sourceSha256"])
    for source in record("blueprint/math-references.json")["sources"].values():
        required.update(source[key] for key in ("path", "tex") if source.get(key))
    for name in required:
        path = PurePosixPath(name)
        require(not path.is_absolute() and path.as_posix() == name and ".." not in path.parts,
                "Noncanonical actual builder input")
        require(name in tree and tree[name][0] == "100644", "Missing or nonordinary builder input: " + name)
        if check_materialized:
            canonical_file(repo, name)
    explicit = sorted(name for name in required if not name.startswith(DIRECTORY_INPUTS) and name not in ROOT_INPUTS)
    return {"schema": "jain-6c82-blueprint-sparse-inputs/v1", "parent": commit,
            "builder_sha256": BUILDER_SHA256, "all_required_input_count": len(required),
            "explicit_inputs": explicit, "input_git_blobs": {name: tree[name][1] for name in explicit},
            "root_git_blobs": {name: tree[name][1] for name in ROOT_INPUTS},
            "sparse_patterns": sorted(set("/" + name for name in (*DIRECTORY_INPUTS, *ROOT_INPUTS, *explicit))),
            "scope": "Actual unchanged-builder reads and unchanged historical outputs; source directories and own packet only. No blanket peer evidence-directory checkout."}


def canonical_file(root, relative):
    path = root / relative
    require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(root),
            "Missing or redirected publication input: " + relative)
    return path


def accepted(report):
    require(report.get("accepted") is True
            and report.get("status") == "full-autonomous-coefficient-theorem-evidence-accepted"
            and report["source"]["proof_head"] == PROOF
            and report["source"]["checked_commit"] == PROOF
            and report["source"]["proof_tree"] == PROOF_TREE
            and len(report["strict_order"]) == 8
            and report["actual_owned_output_companions_rehashed"] == 48
            and report["audit"]["origins"] == 7
            and report["audit"]["required_public"] == 21,
            "Actual complete eight-root independent proof acceptance is required")


def run(args, cwd, env, log):
    with log.open("xb") as output:
        result = subprocess.run(args, cwd=cwd, env=env, stdout=output, stderr=subprocess.STDOUT)
    require(result.returncode == 0, f"Reviewed command failed: {Path(args[1]).name}; inspect {log.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-config", action="store_true")
    parser.add_argument("--emit-sparse-output", action="store_true")
    parser.add_argument("--collect-inputs", action="store_true")
    parser.add_argument("--commit")
    parser.add_argument("--inventory-output", type=Path)
    parser.add_argument("--repo", type=Path)
    args = parser.parse_args()
    if args.collect_inputs:
        require(args.repo is not None and args.commit is not None and args.inventory_output is not None,
                "Read-only inventory collection requires repo, commit and external output")
        require(not args.inventory_output.resolve().is_relative_to(args.repo.resolve())
                and not args.inventory_output.exists(), "Inventory output must be fresh and outside its source checkout")
        inventory = collect_inputs(args.repo, args.commit)
        args.inventory_output.parent.mkdir(parents=True, exist_ok=True)
        args.inventory_output.write_text(json.dumps(inventory, indent=2, sort_keys=True) + "\n")
        print(json.dumps({"inventory_parent": args.commit, "all_required_inputs": inventory["all_required_input_count"],
                          "explicit_sparse_inputs": len(inventory["explicit_inputs"]),
                          "inventory_sha256": digest(args.inventory_output), "publication": "not invoked"}))
        return
    inventory = config()  # Publisher work is blocked until final immutable pins exist.
    if args.check_config:
        if args.emit_sparse_output:
            path = os.environ.get("GITHUB_OUTPUT")
            require(bool(path), "GitHub step output file is unavailable")
            with Path(path).open("a") as output:
                output.write("patterns<<JAIN_6C82_SPARSE_END\n" + "\n".join(inventory["sparse_patterns"])
                             + "\nJAIN_6C82_SPARSE_END\n")
        print("Pins are syntactically present; actual acceptance and scope checks still remain.")
        return
    require(args.repo is not None, "Target checkout is required")
    repo = args.repo.resolve(strict=True)
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_EVENT_NAME") == "push"
            and os.environ.get("GITHUB_REF") == "refs/heads/" + CONTROLLER_BRANCH,
            "Wrong publisher workflow context")
    controller = os.environ.get("GITHUB_SHA", "")
    require(re.fullmatch("[0-9a-f]{40}", controller)
            and os.environ.get("GITHUB_WORKFLOW_SHA") == controller,
            "Publisher controller identity differs")
    own_checkout = Path(__file__).resolve().parents[2]
    require(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=own_checkout, text=True).strip() == controller,
            "Publisher source checkout differs from its workflow commit")
    token = os.environ.get("GH_TOKEN", "")
    require(bool(token), "Publication token is unavailable")
    env = os.environ.copy()
    authorization = base64.b64encode(f"x-access-token:{token}".encode()).decode()
    env.update(PYTHONDONTWRITEBYTECODE="1", GIT_TERMINAL_PROMPT="0", GIT_CONFIG_COUNT="1",
               GIT_CONFIG_KEY_0="http.https://github.com/.extraheader",
               GIT_CONFIG_VALUE_0=f"AUTHORIZATION: basic {authorization}",
               GIT_AUTHOR_NAME="github-actions[bot]", GIT_COMMITTER_NAME="github-actions[bot]",
               GIT_AUTHOR_EMAIL="41898282+github-actions[bot]@users.noreply.github.com",
               GIT_COMMITTER_EMAIL="41898282+github-actions[bot]@users.noreply.github.com")

    def git(*command):
        result = subprocess.run(["git", *command], cwd=repo, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        require(result.returncode == 0, "Git operation failed; no automatic retry: " + command[0])
        return result.stdout

    def remote_head():
        ref = "refs/heads/" + TARGET_BRANCH
        lines = git("ls-remote", "--heads", "origin", ref).decode().splitlines()
        require(len(lines) == 1 and len(lines[0].split()) == 2
                and lines[0].split()[1] == ref, "Owned destination branch is absent or ambiguous")
        return lines[0].split()[0]

    require(git("remote", "get-url", "origin").decode().strip() == f"https://github.com/{REPOSITORY}",
            "Target checkout origin differs from the approved repository")
    require(git("rev-parse", "HEAD").decode().strip() == APPROVED_PARENT
            and remote_head() == APPROVED_PARENT, "Target is not the approved current parent")
    require(git("status", "--porcelain", "--untracked-files=all") == b"", "Target checkout is not clean")
    require(collect_inputs(repo, APPROVED_PARENT, check_materialized=True) == inventory,
            "Actual parent metadata no longer derives the reviewed sparse input inventory")
    for name, oid in {**inventory["input_git_blobs"], **inventory["root_git_blobs"]}.items():
        path = canonical_file(repo, name)
        require(git("hash-object", "--no-filters", "--", str(path)).decode().strip() == oid,
                "Required materialized builder input differs from approved parent: " + name)
    pinned = {name: canonical_file(repo, pin["path"]) for name, pin in PINS.items()}
    require(all(digest(pinned[name]) == pin["sha256"] for name, pin in PINS.items()),
            "A pinned helper/request/review/replay/packet input changed")
    require(digest(canonical_file(repo, BUILDER)) == BUILDER_SHA256, "Actual blueprint builder changed")
    report = read(pinned["accepted_report"])
    accepted(report)
    for revision in REQUIRED_COMMITS:
        git("fetch", "--filter=blob:none", "--no-tags", "--depth=1", "origin", revision)
    require(git("rev-parse", PROOF + "^{tree}").decode().strip() == PROOF_TREE,
            "Designated source tree differs")

    with tempfile.TemporaryDirectory(prefix="jain-6c82-blueprint-reviewed-") as temporary:
        work = Path(temporary)
        with gzip.open(pinned["source_closure"], "rb") as source:
            closure_bytes = source.read(32 * 1024 * 1024 + 1)
        require(len(closure_bytes) <= 32 * 1024 * 1024
                and hashlib.sha256(closure_bytes).hexdigest() == CLOSURE_DECODED_SHA256,
                "Original source closure decoded identity mismatch")
        closure = json.loads(closure_bytes, object_pairs_hook=no_duplicate_keys)
        require(len(closure) == 1799, "Original source closure is not exactly 1799 modules")
        closure_file = work / "source-closure.json"
        closure_file.write_bytes(closure_bytes)

        def unchanged_sources():
            expected = {}
            for module, row in closure.items():
                require(re.fullmatch(r"JainFirst(?:\.[A-Za-z_][A-Za-z_0-9']*)*", module), "Invalid closure module")
                expected[module.replace(".", "/") + ".lean"] = row["source_sha256"]
            for name in OWNED:
                value = report["source"]["source_sha256"][name]
                require(name not in expected or expected[name] == value, "Owned/closure source contradiction")
                expected[name] = value
            for name, value in report["source"]["source_sha256"].items():
                require(name.startswith("JainFirst/") or name in (
                    "lean-toolchain", "lakefile.toml", "lake-manifest.json", "tools/lean/ci.py",
                    "tools/lean/lean_gate.py", "ci/lean/contributions/autonomous-continuation-weights-6c82.json"
                ), "Unexpected accepted source/config path")
                expected[name] = value
            for name, value in expected.items():
                original = git("show", PROOF + ":" + name)
                require(hashlib.sha256(original).hexdigest() == value
                        and canonical_file(repo, name).read_bytes() == original,
                        "Publication source/config differs from accepted proof642: " + name)

        unchanged_sources()
        # Full durable replay occurs before changing the original graph record.
        # This command must be independently reviewed against the final replay
        # interface; it never uses preflight or argument-preview acceptance.
        replay_report = work / "replayed-acceptance.json"
        run([sys.executable, str(pinned["replay"]), "--repo", str(repo),
             "--output", str(work / "replayed-evidence"), "--report", str(replay_report),
             "--work-dir", str(work / "replay-work")], repo, env, work / "replay.log")
        repeated = read(replay_report)
        accepted(repeated)
        for field in ("producer", "artifact", "audit", "strict_order",
                      "actual_owned_output_companions_rehashed", "raw_direct_import_file_entries"):
            require(repeated[field] == report[field], "Durable replay differs from accepted evidence: " + field)
        require(repeated["source"]["source_sha256"] == report["source"]["source_sha256"],
                "Durable replay source inventory differs")
        require(git("status", "--porcelain", "--untracked-files=all") == b"", "Replay changed source checkout")
        helper = str(pinned["helper"])
        snapshot, overlay = work / "before", work / "overlay"
        run([sys.executable, helper, "snapshot", "--repo", str(repo), "--commit", APPROVED_PARENT,
             "--out", str(snapshot)], repo, env, work / "snapshot.log")
        run([sys.executable, helper, "prepare", "--repo", str(repo), "--inputs", str(snapshot),
             "--request", str(pinned["request"]), "--verification", str(pinned["accepted_report"]),
             "--source-closure", str(closure_file), "--packet-root", str(repo / BASE),
             "--out", str(overlay)], repo, env, work / "prepare.log")
        # Apply only explicit metadata/history/revision outputs, never a directory.
        for name in sorted(ALLOWLIST - set(GENERATED)):
            source = canonical_file(overlay, name)
            target = repo / name
            require(not target.is_symlink(), "Refusing a destination symlink")
            if name in HISTORY_FILES or name == REVISION:
                require(not target.exists(), "History/revision path already exists; overwrites forbidden")
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
        require(digest(repo / BUILDER) == BUILDER_SHA256, "Builder changed during metadata preparation")
        builder_log = work / "blueprint-build.log"
        run([sys.executable, BUILDER], repo, env, builder_log)
        builder_output = builder_log.read_bytes()
        require(len(builder_output) <= 16384, "Unexpectedly large normal builder transcript; inspect before publication")
        print("BLUEPRINT_BUILDER_STDOUT_BEGIN", flush=True)
        print(builder_output.decode("utf-8"), end="", flush=True)
        print("BLUEPRINT_BUILDER_STDOUT_END", flush=True)
        verification = work / "publication-verification.json"
        run([sys.executable, helper, "verify", "--repo", str(repo), "--inputs", str(snapshot),
             "--prepared", str(overlay), "--source-closure", str(closure_file),
             "--report", str(verification)], repo, env, work / "verify.log")
        verified = read(verification)
        # This explicit interface must be finalized with Gap's actual helper;
        # missing fields fail, and a generic success message is insufficient.
        require(verified.get("verified") is True and verified.get("action") == ACTION
                and verified.get("base_commit") == APPROVED_PARENT
                and set(verified.get("exact_changed_paths", [])) == ALLOWLIST,
                "Publication verification identity or exact write scope differs")
        for field in ("all_other_nodes_preserved", "original_assumptions_preserved",
                      "original_statement_preserved", "original_title_preserved",
                      "all_positions_preserved", "surviving_geometry_preserved", "builder_unchanged"):
            require(verified.get(field) is True, "Publication invariant is unverified: " + field)
        unchanged_sources()
        require(all(digest(pinned[name]) == pin["sha256"] for name, pin in PINS.items())
                and digest(repo / BUILDER) == BUILDER_SHA256,
                "Pinned publication inputs changed during build")
        changed = set(filter(None, git("diff", "--name-only", "HEAD").decode().splitlines()))
        changed |= set(filter(None, git("ls-files", "--others", "--exclude-standard").decode().splitlines()))
        require(changed == ALLOWLIST, "Actual worktree differs from the exact fourteen-path allowlist")
        git("add", "--", *sorted(ALLOWLIST))
        staged = set(filter(None, git("diff", "--cached", "--name-only").decode().splitlines()))
        require(staged == ALLOWLIST, "Staged publication scope differs")
        verified_blobs = {}
        for name in sorted(ALLOWLIST):
            expected_blob = git("hash-object", "--no-filters", "--", name).decode().strip()
            require(git("rev-parse", ":" + name).decode().strip() == expected_blob,
                    "Git staging transformed verified publication bytes: " + name)
            verified_blobs[name] = expected_blob
        require(remote_head() == APPROVED_PARENT, "Target advanced; stop without rebase or forced push")
        git("commit", "-m", "Publish checked autonomous continuation weights and exact proof dependency")
        commit = git("rev-parse", "HEAD").decode().strip()
        require(git("show", "-s", "--format=%P", commit).decode().strip() == APPROVED_PARENT,
                "Publication commit does not have exactly the approved parent")
        require(set(filter(None, git("diff-tree", "--no-commit-id", "--name-only", "-r", commit).decode().splitlines())) == ALLOWLIST,
                "Final commit scope differs")
        require(all(git("rev-parse", commit + ":" + name).decode().strip() == oid
                    for name, oid in verified_blobs.items()),
                "Final commit altered verified publication bytes")
        git("push", "origin", commit + ":refs/heads/" + TARGET_BRANCH)
        require(remote_head() == commit, "Push outcome is uncertain; inspect it before any retry")
        print(json.dumps({"publication_commit": commit,
                          "publication_tree": git("rev-parse", "HEAD^{tree}").decode().strip(),
                          "parent": APPROVED_PARENT, "branch": TARGET_BRANCH,
                          "proof_source": PROOF, "controller": controller,
                          "blueprint_builder_exit_code": 0,
                          "blueprint_builder_stdout_bytes": len(builder_output),
                          "blueprint_builder_stdout_sha256": hashlib.sha256(builder_output).hexdigest(),
                          "metadata_verification_sha256": digest(verification),
                          "generated_outputs": verified["generated_outputs"],
                          "paths": sorted(ALLOWLIST), "independent_roundtrip_review": "required"}, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as error:
        print(f"Blueprint publisher stopped: {type(error).__name__}: {error}", file=sys.stderr)
        raise SystemExit(1)
