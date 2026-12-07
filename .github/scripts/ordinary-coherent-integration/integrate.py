#!/usr/bin/env python3
"""Prepare and publish one isolated, create-only ordinary-coherent integration.

Reuse the authenticated independent review and the exact reviewed packer and
metadata helper. This runner does not run Lean or grant compiler acceptance.
It never updates main, the proof branch, or any existing result ref.
"""
from __future__ import annotations

import base64
import copy
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import runpy
import select
import shutil
import stat
import subprocess
import sys
import time
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
REPOSITORY_ID = 1477884363
HOST_BRANCH = "codex/stage-coherent-integration-runner-20261206-d525"
RESULT_BRANCH = "codex/stage-coherent-accepted-integration-20261206-d525"
REVIEW_RUN = 47717206526
REVIEW_ATTEMPT = 1
REVIEW_HEAD = "31da94d5da212b08ba49a208d95a679535f0d6d4"
REVIEW_BRANCH = "codex/stage-coherent-independent-review-20261206-d525"
REVIEW_WORKFLOW = ".github/workflows/ordinary-coherent-independent-review.yml"
REVIEW_ARTIFACT = "ordinary-coherent-independent-review-47717206526-1"
PROOF = "4de192e90a854c32f652008b43ccb5db56f8a55f"
COMPILER_HELPER = "f16c68258bd88121377700dcb0f79bd3bf326d54"
COMPILER_RUN = 47713617924
VERIFIER_SHA = "2af0c7273f5887a9e55d5a5bb26ac772a0ac3e4ba08740b27bd52cee83c726fb"
FREEZE_SHA = "6f118e227feb3311c9747c02217855ea7018fd504fe29c08c0bf1eb91b302024"
PACKER_BLOB = "a50b5afb65ca3a8a5e8da4efdea4929d6d41f4d4"
PACKER_SHA = "f3315aa6a5a3a1ac4e91832132a80d6db7971b6adec5aa2eb3be99e041f5e961"
TOOL_PINS = {
    "integrate_metadata.py": ("591c44fb3f516a99f300cac819d11ef2c90f6faa",
        "aa199cf54375ea1d54f46a0ef9ed5de390dae30651335cacf0926a0258ca7dac"),
    "baseline-contracts.json": ("9c7b3eef0efac5272c2ed631f5968d5a3c049b9d",
        "122a564d69585a69fe8cf57f4601c9cddd9a80eff23cbf554b3a883997d2ea0f"),
    "acceptance.example.json": ("c557bd91360b42df0e9101de23f133f599b6cfed",
        "b13782cf5a29b3acceaf1afd011d6e21748174a8c9af708d850726c5d78fd367"),
    "README.md": ("b599f93ee03896420029ca941978c4b360f775c3",
        "79752aa3fdf88af0fa600f5fe171effcc0af3fba3d736352f267c76f2e5bea09"),
}
DURABLE = "blueprint/evidence/ordinary-coherent-20261206-d525"
COORDINATION = "blueprint/coordination.md"
PAPER = "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex"
PAPER_BLOB = "68acd4b142acd2c3823588b93c57871e5c674363"
PROOF_NOTE = "blueprint/evidence/ordinary-coherent-continuity-index.md"
PROOF_NOTE_BLOB = "f6785b15888570fdd4b0c563217d71a763bfc670"
LOGICAL_ROOT = "/workspace/scratch/33b22a72589c/unit-vector-flows-lean"
META = ("blueprint/milestones.json", "blueprint/atomic/catalogue.json",
        "blueprint/evidence/complete-source-audit.json")
FROZEN = tuple("blueprint/" + name for name in
               ("frozen.json", "frozen.lock.json", "frozen_layout.json", "layout_areas.json"))
GENERATED = {"blueprint/index.html", "blueprint/dependency_graph.svg",
             "blueprint/archived.html", "blueprint/bundled.html"}
MAX_WAIT = 300 * 60
MAX_ZIP = 512 * 1024 * 1024
MAX_MEMBER = 512 * 1024 * 1024
MAX_EXPANDED = 4_000_000_000
WORK = None


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def json_value(raw):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            need(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    def invalid(value):
        raise ValueError("Non-finite JSON value: " + value)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=invalid)


def read_json(path):
    need(path.is_file() and path.stat().st_size <= 64 * 1024 * 1024, "Missing/oversized JSON: " + str(path))
    return json_value(path.read_bytes())


def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def file_record(path):
    return {"bytes": path.stat().st_size, "sha256": sha(path)}


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def safe_relative(name):
    need(isinstance(name, str) and 0 < len(name) <= 4096, "Invalid relative path type/length")
    p = PurePosixPath(name)
    need(not p.is_absolute() and name != "." and str(p) == name
         and ".." not in p.parts and "." not in p.parts and ".git" not in p.parts
         and "\\" not in name and all(32 <= ord(c) != 127 for c in name), "Unsafe relative path")
    return p


def clean_environment():
    env = dict(os.environ)
    for key in list(env):
        if key in {"GH_TOKEN", "GITHUB_TOKEN", "PYTHONOPTIMIZE"} or key.startswith(
                ("GIT_CONFIG_", "GIT_TRACE", "GIT_CURL_VERBOSE")):
            env.pop(key, None)
    env["GIT_TERMINAL_PROMPT"] = "0"
    return env


def api(path):
    result = subprocess.run(
        ["gh", "api", "--hostname", "github.com", "--method", "GET",
         "repos/" + REPOSITORY + "/" + path],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=120)
    need(result.returncode == 0, "GitHub provider request failed: " + path)
    need(len(result.stdout) <= 64 * 1024 * 1024, "Oversized GitHub provider JSON")
    return json_value(result.stdout)


def fetch_blob(blob, expected, destination):
    item = api("git/blobs/" + blob)
    need(item["sha"] == blob and item["encoding"] == "base64", "Git blob provider identity differs")
    raw = base64.b64decode(item["content"].replace("\n", ""), validate=True)
    need(0 < len(raw) == item["size"] <= 1024 * 1024, "Git blob size differs")
    need(hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == blob,
         "Git object bytes differ")
    need(hashlib.sha256(raw).hexdigest() == expected, "Reviewed code SHA256 differs")
    destination.write_bytes(raw)


def git(repo, *args, input_text=None, check=True, timeout=600, env=None):
    result = subprocess.run(
        ["git", "-c", "core.hooksPath=/dev/null", "-C", str(repo), *args],
        input=input_text, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        timeout=timeout, env=clean_environment() if env is None else env)
    if check:
        need(result.returncode == 0, "Git operation failed: " + " ".join(args[:3])
             + "\n" + result.stderr[-6000:])
    return result.stdout.strip() if check else result


def names(repo, *args):
    value = git(repo, *args, "-z")
    return {name for name in value.split("\0") if name}


def tree_entry(repo, commit, name):
    value = git(repo, "ls-tree", commit, "--", name)
    if not value:
        return None
    header, found = value.split("\t", 1)
    need(found == name, "Git path lookup differs")
    mode, kind, blob = header.split()
    return {"mode": mode, "type": kind, "blob": blob}


def regular_inventory(root):
    result = set()
    for directory, dirs, files in os.walk(root, followlinks=False):
        for name in dirs + files:
            item = Path(directory) / name
            mode = item.lstat().st_mode
            need(stat.S_ISDIR(mode) or stat.S_ISREG(mode), "Linked/special output file")
        for name in files:
            relative = (Path(directory) / name).relative_to(root).as_posix()
            safe_relative(relative)
            result.add(relative)
    return result


def wait_for_review(public):
    deadline = time.monotonic() + MAX_WAIT
    previous = None
    while True:
        run = api("actions/runs/" + str(REVIEW_RUN))
        need(run["id"] == REVIEW_RUN and run["run_attempt"] == REVIEW_ATTEMPT
             and run["head_sha"] == REVIEW_HEAD and run["head_branch"] == REVIEW_BRANCH
             and run["event"] == "pull_request" and run["path"] == REVIEW_WORKFLOW
             and run["repository"]["full_name"] == REPOSITORY
             and run["repository"]["id"] == run["head_repository"]["id"] == REPOSITORY_ID,
             "Pinned independent-review run identity differs")
        write_json(public / "independent-review-run.json", run)
        state = (run["status"], run.get("conclusion"))
        if state != previous:
            print(json.dumps({"review_run": REVIEW_RUN, "status": state[0], "conclusion": state[1]}), flush=True)
            previous = state
        if state[0] == "completed":
            need(state[1] == "success", "Pinned independent review did not succeed")
            return run
        need(time.monotonic() + 30 <= deadline, "Bounded wait for independent review expired")
        time.sleep(30)


def download_artifact(item, destination):
    expected, digest = item["size_in_bytes"], item["digest"]
    need(type(expected) is int and 0 < expected <= MAX_ZIP
         and re.fullmatch(r"sha256:[0-9a-f]{64}", digest), "Invalid outer artifact size/digest")
    command = ["gh", "api", "--hostname", "github.com", "--method", "GET",
               "repos/" + REPOSITORY + "/actions/artifacts/" + str(item["id"]) + "/zip"]
    deadline, count = time.monotonic() + 600, 0
    with destination.open("xb") as output:
        process = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        try:
            while True:
                left = deadline - time.monotonic()
                need(left > 0, "Outer artifact download exceeded time bound")
                ready, _, _ = select.select([process.stdout], [], [], min(30, left))
                if not ready:
                    continue
                block = os.read(process.stdout.fileno(), 1024 * 1024)
                if not block:
                    break
                count += len(block)
                need(count <= expected, "Outer artifact exceeded authenticated size")
                output.write(block)
            need(process.wait(timeout=30) == 0, "Outer artifact download failed")
        finally:
            if process.poll() is None:
                process.kill()
                process.wait(timeout=30)
    need(count == expected and sha(destination) == digest[7:],
         "Outer artifact does not match authenticated provider size/SHA256")


def extract_review(archive, target):
    target.mkdir()
    with zipfile.ZipFile(archive) as source:
        entries, files, seen, expanded = source.infolist(), {}, set(), 0
        need(0 < len(entries) <= 50000, "Outer ZIP member count differs")
        for entry in entries:
            name = entry.filename[:-1] if entry.is_dir() else entry.filename
            safe_relative(name)
            need(name not in seen and not entry.flag_bits & 1, "Duplicate/encrypted outer ZIP member")
            seen.add(name)
            mode = stat.S_IFMT(entry.external_attr >> 16)
            if entry.is_dir():
                need(mode in {0, stat.S_IFDIR}, "Special outer ZIP directory")
                continue
            need(mode in {0, stat.S_IFREG} and 0 <= entry.file_size <= MAX_MEMBER,
                 "Linked/special/oversized outer ZIP member")
            expanded += entry.file_size
            need(expanded <= MAX_EXPANDED, "Outer ZIP expansion exceeds bound")
            files[name] = entry
        for name in files:
            need(not any(str(p) in files for p in PurePosixPath(name).parents if str(p) != "."),
                 "Outer ZIP file/directory path collision")
        manifest_name = "review-materials-manifest.json"
        need(manifest_name in files and files[manifest_name].file_size <= 16 * 1024 * 1024,
             "Missing bounded independent-review manifest")
        manifest = json_value(source.read(manifest_name))
        need(manifest["schema"] == "ordinary-coherent-independent-review-materials/v1"
             and manifest["review_head"] == REVIEW_HEAD and manifest["proof_commit"] == PROOF
             and manifest["proof_run"] == COMPILER_RUN, "Independent-review manifest identity differs")
        inventory = manifest["files"]
        need(set(files) == set(inventory) | {manifest_name} and manifest_name not in inventory,
             "Independent-review manifest is not the complete regular-file set")
        for name, entry in files.items():
            if name != manifest_name:
                row = inventory[name]
                need(set(row) == {"bytes", "sha256"} and type(row["bytes"]) is int
                     and row["bytes"] == entry.file_size and re.fullmatch(r"[0-9a-f]{64}", row["sha256"]),
                     "Malformed independent-review file record")
            output = target / name
            output.parent.mkdir(parents=True, exist_ok=True)
            with source.open(entry) as incoming, output.open("xb") as outgoing:
                shutil.copyfileobj(incoming, outgoing, 1024 * 1024)
            if name != manifest_name:
                need(file_record(output) == inventory[name], "Independent-review bytes differ: " + name)
    need(regular_inventory(target) == set(files), "Extracted review inventory differs")
    context, review, freeze = (read_json(target / name) for name in ("review-context.json", "review.json", "freeze.json"))
    need(context["review_head"] == REVIEW_HEAD and context["review_run"] == str(REVIEW_RUN)
         and context["review_attempt"] == str(REVIEW_ATTEMPT)
         and context["proof_commit"] == PROOF and context["helper_commit"] == COMPILER_HELPER
         and context["proof_run"] == COMPILER_RUN and context["proof_run_attempt"] == 1,
         "Authenticated review-context invocation differs")
    need(sha(target / "verify-evidence.py") == VERIFIER_SHA and sha(target / "freeze.json") == FREEZE_SHA,
         "Independent verifier or trusted freeze bytes differ")
    need(review["schema"] == "ordinary-coherent-independent-review/v1" and review["status"] == "accepted"
         and review["proof_commit"] == PROOF and review["helper_commit"] == COMPILER_HELPER
         and review["run_id"] == COMPILER_RUN and review["run_attempt"] == 1
         and review["verifier_sha256"] == VERIFIER_SHA and review["trusted_freeze_sha256"] == FREEZE_SHA
         and review["provider_input_sha256"] == sha(target / "provider.json")
         and review["artifact_sha256"] == sha(target / "evidence.zip"),
         "Authenticated accepted-review report differs")
    need(freeze["proof_commit"] == PROOF and freeze["helper_commit"] == COMPILER_HELPER
         and freeze["run_id"] == COMPILER_RUN and freeze["run_attempt"] == 1,
         "Trusted freeze identity differs")
    return manifest, review, freeze


def source_snapshots(review_dir):
    with zipfile.ZipFile(review_dir / "evidence.zip") as source:
        manifest = json_value(source.read("manifest.json"))
        wanted = ("current-closure.json", "exact-import-closure.json",
                  "ci-bootstrap/source-config-before.json", "ci-bootstrap/source-config-after.json")
        result = {}
        for name in wanted:
            entry, row = source.getinfo(name), manifest["files"][name]
            need(entry.file_size <= 64 * 1024 * 1024 and entry.file_size == row["bytes"],
                 "Oversized or differing accepted snapshot")
            raw = source.read(name)
            need(hashlib.sha256(raw).hexdigest() == row["sha256"], "Accepted snapshot hash differs")
            result[name] = json_value(raw)
        need(result[wanted[2]] == result[wanted[3]], "Accepted source/configuration snapshots differ")
        return result, {name: manifest["files"][name] for name in wanted}


def verify_integrated_sources(repo, freeze, snapshots, snapshot_records, proof):
    spec = freeze["source_spec"]
    current = snapshots["current-closure.json"]
    parsed = snapshots["exact-import-closure.json"]
    snapshot = snapshots["ci-bootstrap/source-config-before.json"]
    need(set(current) == set(parsed["modules"]), "Accepted closure/parser module inventories differ")
    build_root = LOGICAL_ROOT.rsplit("/", 1)[0] + "/build/"
    auxiliary_expected = {
        build_root + "lean_build.py": freeze["helper_sha256"][".github/scripts/ordinary-coherent/lean_build.py"],
        build_root + "new-targets.txt": freeze["helper_sha256"][".github/scripts/ordinary-coherent/targets.txt"],
        build_root + "closure.json": snapshot_records["current-closure.json"]["sha256"],
        build_root + "current-closure.json": snapshot_records["current-closure.json"]["sha256"],
    }
    project, external, auxiliary = {}, {}, {}
    for absolute, expected in snapshot.items():
        need(re.fullmatch(r"[0-9a-f]{64}", expected), "Invalid accepted snapshot digest")
        if absolute in auxiliary_expected:
            need(expected == auxiliary_expected[absolute], "Accepted auxiliary build snapshot differs: " + absolute)
            auxiliary[absolute] = expected
            continue
        need(absolute.startswith(LOGICAL_ROOT + "/"), "Unexpected outside-project snapshot path")
        relative = absolute[len(LOGICAL_ROOT) + 1:]
        safe_relative(relative)
        if relative.startswith(".lake/packages/"):
            external[relative] = expected
            continue
        path = repo / relative
        need(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(repo),
             "Integrated project input missing or linked: " + relative)
        need(sha(path) == expected, "Accepted project source/configuration changed on main: " + relative)
        project[relative] = expected
    need(auxiliary == auxiliary_expected, "The exact four accepted auxiliary build inputs are required")
    for relative, expected in {**spec["files"], **spec["configuration_files"]}.items():
        need(project.get(relative) == expected, "Owned/root configuration input omitted from accepted snapshot")
    external_modules = set()
    for module, node in current.items():
        relative = module.replace(".", "/") + ".lean"
        if node["root"] == LOGICAL_ROOT:
            need(node["source"] == LOGICAL_ROOT + "/" + relative and relative in project,
                 "Accepted project closure node omitted from verified snapshot")
        else:
            need(node["root"].startswith(LOGICAL_ROOT + "/.lake/packages/"), "Unexpected external source root")
            external_modules.add(module)
    packages = read_json(repo / "lake-manifest.json")
    package_names = {row["name"] for row in packages["packages"]}
    need(packages["packagesDir"] == ".lake/packages"
         and all(row["type"] == "git" and row["subDir"] is None
                 and re.fullmatch(r"[0-9a-f]{40}", row["rev"]) for row in packages["packages"]),
         "External manifest pin shape changed")
    need(all(name.split("/")[2] in package_names for name in external), "Unknown inherited package snapshot")
    added = names(repo, "diff", "--name-only", "--no-renames", "--diff-filter=A", proof, "HEAD")
    for name in added:
        if not name.endswith(".lean"):
            continue
        module = name[:-5].replace("/", ".")
        need(module not in external_modules and module.split(".")[0] not in {"Init", "Lean", "Std", "Lake"},
             "New repository source shadows an accepted external/core module: " + name)
    return {
        "project_source_and_configuration_files_verified": len(project),
        "project_closure_nodes_verified": sum(node["root"] == LOGICAL_ROOT for node in current.values()),
        "owned_roots_verified": len(spec["files"]), "root_configurations_verified": len(spec["configuration_files"]),
        "inherited_external_source_and_configuration_records": len(external),
        "accepted_auxiliary_build_inputs_verified": auxiliary,
        "external_packages": {row["name"]: {"url": row["url"], "revision": row["rev"]} for row in packages["packages"]},
        "new_repository_paths_checked_for_shadowing": len(added),
        "boundary": "Every accepted project source/configuration snapshot was checked against integrated bytes. "
                    "External source snapshots remain inherited under the unchanged, hash-verified root package "
                    "manifest and configurations; external package files were not materialized or rebuilt."
    }


def prepare_merge(repo, main, owned):
    repo.mkdir()
    git(repo, "init", "--quiet")
    git(repo, "remote", "add", "origin", "https://github.com/" + REPOSITORY + ".git")
    git(repo, "config", "user.name", "github-actions[bot]")
    git(repo, "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    git(repo, "fetch", "--quiet", "--no-tags", "--filter=blob:none", "origin", main, PROOF, timeout=1200)
    git(repo, "checkout", "--quiet", "--detach", main, timeout=1200)
    bases = git(repo, "merge-base", "--all", main, PROOF).splitlines()
    need(len(bases) == 1 and main != PROOF, "Integration requires one unambiguous merge base and distinct parents")
    base = bases[0]
    changed_main = names(repo, "diff", "--name-only", "--no-renames", base, main)
    changed_proof = names(repo, "diff", "--name-only", "--no-renames", base, PROOF)
    overlaps = changed_main & changed_proof
    for name in overlaps - {COORDINATION}:
        need(tree_entry(repo, main, name) == tree_entry(repo, PROOF, name),
             "Overlapping peer/proof change requires review: " + name)
    merged = git(repo, "merge", "--no-commit", "--no-ff", PROOF, check=False, timeout=1200)
    unmerged = names(repo, "diff", "--name-only", "--diff-filter=U")
    need(unmerged <= {COORDINATION}, "Merge conflict outside the explicitly preserved coordination file")
    need(merged.returncode == 0 or (merged.returncode == 1 and unmerged == {COORDINATION}),
         "Exact proof/main merge failed")
    git(repo, "restore", "--source=" + main, "--staged", "--worktree", "--", COORDINATION)
    need(not names(repo, "diff", "--name-only", "--diff-filter=U"), "Unresolved merge index")
    tree = git(repo, "write-tree")
    temporary = git(repo, "commit-tree", tree, "-p", main, "-p", PROOF,
                    input_text="Prepare isolated ordinary-coherent integration from pinned main and accepted proof\n")
    git(repo, "reset", "--hard", temporary)
    need(names(repo, "diff", "--name-only", "--no-renames", main, temporary) <= set(owned) | {PROOF_NOTE},
         "Proof merge would introduce changes outside the 13 owned sources and fixed original proof note")
    need(tree_entry(repo, PROOF, PROOF_NOTE)["blob"] == PROOF_NOTE_BLOB
         and tree_entry(repo, temporary, PROOF_NOTE)["blob"] == PROOF_NOTE_BLOB,
         "Existing proof note differs from its exact published Git blob")
    need(tree_entry(repo, temporary, COORDINATION) == tree_entry(repo, main, COORDINATION),
         "Fresh-main coordination bytes were not preserved")
    need(git(repo, "rev-list", "--parents", "-n", "1", temporary).split()[1:] == [main, PROOF],
         "Temporary integration has unexpected parents")
    return temporary, {"merge_base": base, "fresh_main": main, "accepted_proof": PROOF,
                       "temporary_merge_head": temporary, "temporary_merge_tree": tree,
                       "identical_overlap_paths": sorted(overlaps - {COORDINATION}),
                       "coordination_policy": "Exact fresh-main bytes retained; claims are updated separately by the owner."}


def statement_review(repo, sources):
    need(tree_entry(repo, "HEAD", PAPER)["blob"] == PAPER_BLOB
         and tree_entry(repo, PROOF, PAPER)["blob"] == PAPER_BLOB, "Paper bytes changed since correspondence review")
    tick = chr(96)
    text = [
        "# Ordinary coherent continuity and index: source/paper correspondence",
        "",
        "This is a fresh correspondence record for the exact source bytes listed below, generated "
        + datetime.datetime.now(datetime.timezone.utc).isoformat() + ".",
        "",
        "Proof commit: " + tick + PROOF + tick + ". Paper Git blob: " + tick + PAPER_BLOB + tick + ".",
        "",
        "The joint theorem is JainFirst.Pairwise.NativeOrdinaryCoherentIndex."
        "exists_coherentFamily_with_continuity_and_fullDerivativeIndexTwo. It chooses one K from the "
        "published nonempty_stageCoherentCorrectionFamily constructor, then proves initial closed-ray "
        "continuity and one later common index-two neck for that same K.toGeneral.",
        "",
        "## Remaining mathematical inputs",
        "",
        "The input consists of finite vertex/edge types and the original graph/incidence data; the same "
        "ordinary stage family P and its original axes, perturbation/height family and Hilbert parameters; "
        "the same positive StageWeight hw at delta; OriginalLocalPacket at that delta; AllStripsRegular "
        "for P and hw; BaseModelWeightCap and delta below its supplied cap; the caller's original retained "
        "base product choices Q; and the supplied original AllStageTwistedSourceThreshold and compatible "
        "AllStagePhysicalPhaseSlices. These are the existing completed-correction construction inputs. "
        "They remain hypotheses of this theorem; this result does not close the entire conjecture.",
        "",
        "The actual coherent producer now supplies the required local continuity in the exact retained "
        "twisted source gauge. The continuity application adds no assumption of coordinate or physical-map "
        "continuity. Its target is the literal native strip map on the full compactified square with the "
        "compact-open topology, for every member of the complete broken-configuration carrier, including "
        "the base stage. Every later closed or open ray restricts that same family.",
        "",
        "The index application retains the caller's Q and the actual original derivative: the selected "
        "physical section at proper stages and fderiv of Q.chart.sectionMap at Q.center at the base. "
        "It adds no hRelative assumption or new index law. The packet already supplies finite-chain "
        "additivity when full polygon classes add. The fixed vertex projection sends original graph "
        "class addition to the literal local base factors; two copies of a stationary factor give its "
        "index zero at the same weight. Combining these with the original component index-one theorem "
        "and recovered class conservation gives 1 + 1 = 2 past one common neck.",
        "",
        "## Paper correspondence",
        "",
        "[Paper at the accepted proof commit](https://github.com/" + REPOSITORY + "/blob/" + PROOF + "/" + PAPER + ").",
        "",
        "- Section 3, labelled square classes and sewing: the full boundary-labelled polygon class "
        "records the original ordered chord paths; sewing adds those classes and stationary strips have "
        "zero class. This is the class invariant used by the projection and packet proofs.",
        "- Section 3, the relative index statement and the product discussion: the index belongs to the "
        "full map-variable linearization. Product factors supply the realized base derivative. The "
        "application does not add a neck-parameter direction to this index.",
        "- Section 3, rigid strips and broken boundaries: the two isolated component strips have index "
        "one, yielding an index-two glued recovery in the class-additive case.",
        "- Section 5, the vertex discussion of two commuting symmetries: the topology is explicitly the "
        "compact-open topology on maps of the compactified square; the phase argument uses uniform "
        "closeness there. This matches the full-square continuity theorem.",
        "- Section 5, the isolated-strip criterion: the existing isolated-strip index-one result is "
        "the component input used on the complete finite carrier.",
        "",
        "The completed source-level cross-reviews found no material mismatch in these two scoped "
        "consumer statements and no manuscript edit is indicated. Neck differentiability, injectivity, "
        "local fullness, collars, and the final compactification/parity theorem are separate obligations.",
        "",
        "## Verification and dependency boundary",
        "",
        "Original strict compiler run: " + str(COMPILER_RUN) + ", attempt 1. Independently accepted by "
        "reviewer run " + str(REVIEW_RUN) + ", attempt 1, at head " + REVIEW_HEAD + ". "
        "The preserved accepted report records all 13 strict roots, 11 implementation origins, 49 exact "
        "required public heads (43 theorems and 6 definitions), and exhaustive recursive origin/axiom "
        "checks including private/generated declarations. The only permitted axioms are propext, "
        "Classical.choice, and Quot.sound.",
        "",
        "The independent review rehashed the 78 owned compiled outputs and checked the recorded source "
        "and receipt dependencies. It did not freshly replay inherited project or external-cache kernels. "
        "The integration separately checks the full accepted project source/configuration snapshots; "
        "this note does not replace that evidence or grant additional compiler acceptance.",
        "",
        "Both blueprint actions retain their exact statements and complete prerequisite lists. An action "
        "remains Open while any recorded input, including ordinary coherent smooth recovery, is unfinished.",
        "",
        "## Exact owned source and audit SHA256 values",
        "",
        "| Source | SHA256 |",
        "| --- | --- |",
    ]
    text += ["| " + tick + path + tick + " | " + tick + digest + tick + " |"
             for path, digest in sorted(sources.items())]
    return "\n".join(text) + "\n"


def run_python(script, arguments, public, stem, timeout):
    with (public / (stem + ".stdout.log")).open("xb") as output, (public / (stem + ".stderr.log")).open("xb") as errors:
        result = subprocess.run([sys.executable, str(script), *arguments], stdout=output, stderr=errors,
                                env=clean_environment(), timeout=timeout)
    need(result.returncode == 0, "Pinned " + stem + " failed; inspect its preserved logs")


def changed_report(repo, main, head, owned):
    changed = names(repo, "diff", "--name-only", "--no-renames", main, head)
    allowed = set(owned) | set(META) | GENERATED | {PROOF_NOTE}
    result = {}
    for name in sorted(changed):
        safe_relative(name)
        need(name in allowed or name.startswith(DURABLE + "/"), "Result contains unowned path: " + name)
        before, after = tree_entry(repo, main, name), tree_entry(repo, head, name)
        need(after is not None and after["type"] == "blob" and after["mode"] in {"100644", "100755"},
             "Unexpected deletion/type/mode in result: " + name)
        if name == PROOF_NOTE:
            need(after["blob"] == PROOF_NOTE_BLOB, "Preserved proof note bytes changed")
        path = repo / name
        raw = path.read_bytes()
        need(hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == after["blob"],
             "Result working bytes differ from final Git tree")
        need(len(raw) < 95 * 1024 * 1024, "Result file exceeds conservative Git size bound: " + name)
        result[name] = {"before": before, "after": after, "bytes": len(raw),
                        "sha256": hashlib.sha256(raw).hexdigest()}
    return result


def main():
    global WORK
    need(sys.flags.optimize == 0 and os.environ.get("GITHUB_ACTIONS") == "true"
         and os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted" and os.environ.get("RUNNER_OS") == "Linux",
         "Use a nonoptimized Python process on an isolated GitHub-hosted Linux runner")
    need(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
         and os.environ.get("GITHUB_EVENT_NAME") in {"push", "workflow_dispatch"}
         and os.environ.get("GITHUB_REF") == "refs/heads/" + HOST_BRANCH,
         "Unexpected integration workflow repository/ref/event")
    need(os.environ.get("GH_TOKEN") and sha(Path(__file__)) == os.environ.get("ORDINARY_INTEGRATION_RUNNER_SHA256"),
         "Missing token or exact reviewed runner hash")
    for name in ("GIT_TRACE", "GIT_TRACE_CURL", "GIT_CURL_VERBOSE"):
        need(not os.environ.get(name), "Git diagnostic tracing must be disabled")
    WORK = Path(os.environ["RUNNER_TEMP"]).resolve() / "ordinary-coherent-integration"
    need(not WORK.exists(), "Refusing existing integration workspace")
    WORK.mkdir()
    public = WORK / "public"
    public.mkdir()
    host_checkout = Path(__file__).resolve().parents[3]
    need(git(host_checkout, "rev-parse", "HEAD") == os.environ["GITHUB_SHA"],
         "Integration host checkout differs from exact event SHA")
    run = wait_for_review(public)
    listing = api("actions/runs/" + str(REVIEW_RUN) + "/artifacts?per_page=100")
    need(listing["total_count"] <= 100, "Reviewer artifacts unexpectedly paginated")
    matches = [item for item in listing["artifacts"] if item["name"] == REVIEW_ARTIFACT]
    need(len(matches) == 1, "Exactly one named reviewer artifact is required")
    artifact = api("actions/artifacts/" + str(matches[0]["id"]))
    need(artifact["name"] == REVIEW_ARTIFACT and artifact["id"] == matches[0]["id"]
         and artifact["expired"] is False and artifact["workflow_run"]["id"] == REVIEW_RUN
         and artifact["workflow_run"]["head_sha"] == REVIEW_HEAD
         and artifact["workflow_run"]["repository_id"] == artifact["workflow_run"]["head_repository_id"] == REPOSITORY_ID,
         "Reviewer artifact provider identity differs")
    write_json(public / "independent-review-artifact.json", artifact)
    archive = WORK / "independent-review.zip"
    download_artifact(artifact, archive)
    review_dir = WORK / "authenticated-review"
    materials, review, freeze = extract_review(archive, review_dir)
    snapshots, snapshot_records = source_snapshots(review_dir)
    owned = freeze["source_spec"]["files"]
    need(len(owned) == 13 and len(freeze["source_spec"]["configuration_files"]) == 3,
         "Trusted source/root-configuration inventory differs")
    shutil.copyfile(review_dir / "review.json", public / "accepted-independent-review.json")
    shutil.copyfile(review_dir / "review-materials-manifest.json", public / "review-materials-manifest.json")
    tools_dir = WORK / "pinned-tools"
    tools_dir.mkdir()
    for name, (blob, expected) in TOOL_PINS.items():
        fetch_blob(blob, expected, tools_dir / name)
    packer = tools_dir / "pack-durable-evidence.py"
    fetch_blob(PACKER_BLOB, PACKER_SHA, packer)
    main_ref = api("git/ref/heads/main")
    main_sha = main_ref["object"]["sha"]
    need(main_ref["ref"] == "refs/heads/main" and main_ref["object"]["type"] == "commit"
         and re.fullmatch(r"[0-9a-f]{40}", main_sha), "Fresh-main identity differs")
    write_json(public / "fresh-main-at-integration-start.json", main_ref)
    repo = WORK / "integration-checkout"
    temporary, merge = prepare_merge(repo, main_sha, owned)
    need(not git(repo, "ls-remote", "--heads", "origin", "refs/heads/" + RESULT_BRANCH),
         "Result branch already exists; refusing to overwrite")
    verify_before = verify_integrated_sources(repo, freeze, snapshots, snapshot_records, PROOF)
    frozen = {name: sha(repo / name) for name in FROZEN}
    preserved = {name: tree_entry(repo, main_sha, name) for name in (COORDINATION, PAPER, "blueprint/build.py", "blueprint/template.html")}
    before_metadata = [read_json(repo / name) for name in META]
    durable = repo / DURABLE
    need(not durable.exists(), "Durable evidence destination already exists")
    durable.mkdir(parents=True)
    run_python(packer, ["--review-dir", str(review_dir), "--out", str(durable / "accepted")],
               public, "durable-evidence-packer", 1800)
    index = read_json(durable / "accepted/index.json")
    need(index["schema"] == "ordinary-coherent-durable-evidence/v1"
         and index["status"] == "preserved-accepted-review"
         and index["proof_commit"] == PROOF and index["source_files"] == owned,
         "Pinned packer output identity differs")
    need(regular_inventory(durable / "accepted") == set(index["files"]) | {"index.json"},
         "Durable packer file inventory differs")
    for name, expected in index["files"].items():
        safe_relative(name)
        need(file_record(durable / "accepted" / name) == expected, "Durable packer bytes changed")
    (durable / "statement-review.md").write_text(statement_review(repo, owned), encoding="utf-8")
    write_json(durable / "independent-review-provider.json", {
        "schema": "ordinary-coherent-integration-review-transport/v1",
        "run": run, "artifact": artifact, "outer_zip": file_record(archive),
        "materials_manifest": file_record(review_dir / "review-materials-manifest.json")})
    write_json(durable / "integration-provenance.json", {
        "schema": "ordinary-coherent-integration-inputs/v1",
        **merge, "source_snapshot_records": snapshot_records, "source_verification": verify_before,
        "review_run": REVIEW_RUN, "review_attempt": REVIEW_ATTEMPT, "review_head": REVIEW_HEAD,
        "compiler_run": COMPILER_RUN, "compiler_helper": COMPILER_HELPER,
        "integration_workflow_commit": os.environ["GITHUB_SHA"],
        "integration_run": os.environ["GITHUB_RUN_ID"], "integration_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "runner_sha256": sha(Path(__file__)), "packer_sha256": PACKER_SHA,
        "metadata_helper_sha256": TOOL_PINS["integrate_metadata.py"][1],
        "frozen_sha256": frozen, "result_branch": RESULT_BRANCH,
        "scope": "Source-checked metadata integration reusing the authenticated accepted review. "
                 "No new Lean/compiler acceptance and no blueprint prerequisite removal."})
    compiler = DURABLE + "/accepted/readable/review/review.json"
    audit = DURABLE + "/accepted/readable/evidence/audit-summary.json"
    statement = DURABLE + "/statement-review.md"
    extra = {"durable_index": DURABLE + "/accepted/index.json",
             "review_transport": DURABLE + "/independent-review-provider.json",
             "integration_provenance": DURABLE + "/integration-provenance.json"}
    evidence = {"compiler": compiler, "axiom_audit": audit, "statement_review": statement, **extra}
    acceptance = {
        "schema": "native-ordinary-coherent-metadata-acceptance/v1", "accepted": True,
        "proof_commit": PROOF, "run_id": COMPILER_RUN,
        "run_url": "https://github.com/" + REPOSITORY + "/actions/runs/" + str(COMPILER_RUN),
        "strict_roots": 13, "audit_summary": {"origins": 11, "public_heads": 49, "theorems": 43, "definitions": 6},
        "axioms": ["propext", "Classical.choice", "Quot.sound"], "source_sha256": owned,
        "evidence_files": {role: {"path": name, "sha256": sha(repo / name)} for role, name in evidence.items()},
        "acceptance_basis": "Authenticated successful independent-review run and unchanged accepted report; "
                            "the metadata helper does not itself grant compiler acceptance."}
    write_json(durable / "acceptance.json", acceptance)
    helper = tools_dir / "integrate_metadata.py"
    run_python(helper, ["--repo", str(repo), "--expected-head", temporary, "--base-main", main_sha,
                        "--acceptance", DURABLE + "/acceptance.json", "--apply"],
               public, "metadata-helper-and-actual-blueprint-build", 1800)
    need(sha(helper) == TOOL_PINS["integrate_metadata.py"][1] and sha(packer) == PACKER_SHA,
         "Pinned executable changed during integration")
    helper_api = runpy.run_path(str(helper), run_name="post_builder_owned_metadata_review")
    for before, name, kind in zip(before_metadata, META, ("milestones", "catalogue", "receipt")):
        helper_api["preserve_unowned"](before, read_json(repo / name), kind)
    need(all(sha(repo / name) == expected for name, expected in frozen.items()),
         "Frozen diagram changed after actual builder")
    for name, entry in preserved.items():
        need(entry == tree_entry(repo, temporary, name)
             and hashlib.sha1(b"blob " + str((repo / name).stat().st_size).encode() + b"\0"
                              + (repo / name).read_bytes()).hexdigest() == entry["blob"],
             "Fresh-main coordination/paper/builder/template bytes changed")
    verify_after = verify_integrated_sources(repo, freeze, snapshots, snapshot_records, PROOF)
    need(verify_after == verify_before, "Accepted source verification changed during build")
    for name, expected in index["files"].items():
        need(file_record(durable / "accepted" / name) == expected, "Durable accepted evidence changed during build")
    write_json(public / "source-snapshot-verification.json", verify_after)
    git(repo, "add", "--", *META, *sorted(GENERATED), DURABLE)
    need(not names(repo, "diff", "--name-only"), "Unstaged changes remain after exact allowed staging")
    need(not git(repo, "ls-files", "--others", "--exclude-standard"), "Unexpected untracked integration files")
    final_tree = git(repo, "write-tree")
    final = git(repo, "commit-tree", final_tree, "-p", temporary,
                input_text="Record accepted ordinary coherent continuity and index evidence\n\n"
                           "Preserve both original contracts and all prerequisite statuses; rebuild the actual blueprint.\n")
    git(repo, "reset", "--hard", final)
    need(git(repo, "rev-list", "--parents", "-n", "1", final).split()[1:] == [temporary]
         and git(repo, "rev-list", "--parents", "-n", "1", temporary).split()[1:] == [main_sha, PROOF],
         "Result must retain the recorded source merge HEAD with only fresh-main/proof ancestors")
    need(git(repo, "merge-base", "--is-ancestor", main_sha, final, check=False).returncode == 0,
         "Fresh main is not an ancestor of the result")
    changed = changed_report(repo, main_sha, final, owned)
    need(tree_entry(repo, final, COORDINATION) == tree_entry(repo, main_sha, COORDINATION),
         "Final coordination entry differs from fresh main")
    need(tree_entry(repo, final, PROOF_NOTE)["blob"] == PROOF_NOTE_BLOB,
         "Final proof note differs from the preserved published record")
    status_rows = {row["id"]: row for row in read_json(repo / META[0])["nodes"]}
    decisions = {action: {"status": status_rows[action]["status"], "needs": status_rows[action]["needs"],
                         "unfinished_inputs": [need_id for need_id in status_rows[action]["needs"]
                                               if status_rows[need_id]["status"] != "proved"]}
                 for action in helper_api["TARGETS"]}
    for row in decisions.values():
        need(row["status"] == ("open" if row["unfinished_inputs"] else "proved"),
             "Owned status differs from conservative prerequisite gate")
    main_before_publish = api("git/ref/heads/main")["object"]["sha"]
    result = {"schema": "ordinary-coherent-integration-result/v1", "status": "prepared",
              "repository": REPOSITORY, "result_branch": RESULT_BRANCH, "commit": final, "tree": final_tree,
              "parents": [temporary], "integration_head": temporary, "source_merge_parents": [main_sha, PROOF],
              "fresh_main": main_sha, "main_before_publish": main_before_publish,
              "review_run": REVIEW_RUN, "review_head": REVIEW_HEAD, "accepted_proof": PROOF,
              "source_verification": verify_after, "action_decisions": decisions,
              "changed_paths": changed, "runner_sha256": sha(Path(__file__)),
              "boundary": "New isolated result branch only; main/proof refs are never updated. "
                          "Moving main requires the owner's final integration review."}
    write_json(public / "result.json", result)
    need(not git(repo, "ls-remote", "--heads", "origin", "refs/heads/" + RESULT_BRANCH),
         "Result branch appeared before publication; refusing overwrite")
    push_env = clean_environment()
    credential = base64.b64encode(("x-access-token:" + os.environ["GH_TOKEN"]).encode()).decode()
    push_env.update({"GIT_CONFIG_COUNT": "1", "GIT_CONFIG_KEY_0": "http.https://github.com/.extraheader",
                     "GIT_CONFIG_VALUE_0": "AUTHORIZATION: basic " + credential})
    push = git(repo, "push", "--porcelain", "--force-with-lease=refs/heads/" + RESULT_BRANCH + ":",
               "origin", final + ":refs/heads/" + RESULT_BRANCH, check=False, env=push_env)
    need(push.returncode == 0 and any(line.startswith("*\t") and "[new branch]" in line
                                     for line in push.stdout.splitlines()),
         "Create-only result publication failed or did not create a new branch")
    published = api("git/ref/heads/" + RESULT_BRANCH)
    need(published["ref"] == "refs/heads/" + RESULT_BRANCH and published["object"]["sha"] == final,
         "Published result ref differs")
    result["status"] = "published-new-result-branch"
    result["main_after_publish"] = api("git/ref/heads/main")["object"]["sha"]
    write_json(public / "result.json", result)
    print(json.dumps({"status": result["status"], "commit": final, "tree": final_tree,
                      "fresh_main": main_sha, "main_after_publish": result["main_after_publish"],
                      "result_branch": RESULT_BRANCH, "changed_paths": len(changed),
                      "action_decisions": decisions}, sort_keys=True), flush=True)


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, KeyError, TypeError, ValueError, OSError, subprocess.SubprocessError, zipfile.BadZipFile) as error:
        failure = {"status": "failed", "reason": str(error), "scope": "No compiler acceptance or main/proof ref update."}
        if WORK is not None and (WORK / "public").is_dir():
            write_json(WORK / "public/failure.json", failure)
        print(json.dumps(failure, sort_keys=True), flush=True)
        sys.exit(1)
