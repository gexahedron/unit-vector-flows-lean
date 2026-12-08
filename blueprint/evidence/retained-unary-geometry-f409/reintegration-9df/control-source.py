#!/usr/bin/env python3
"""Run the unchanged accepted metadata helper and blueprint builder; export bytes only.

No Lean, cache adoption, new acceptance rule, commit, push, or reference mutation.
The output codec is lossless transport, never a substitute for either command.
"""
from __future__ import annotations
import argparse
import base64
import difflib
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys

REPOSITORY = "gexahedron/unit-vector-flows-lean"
HELPER_BRANCH = "codex/reintegrate-geometry-metadata-20261208-f409"
MAIN = "9df401e25f9ed065e8298a6f724fd90acf98836d"
MAIN_TREE = "e49d1b8a322dcc37abc3a5d0bd70eac22c1e2e31"
PACKAGE = "8bf6d8b0b6b11dd8619d830125db55b745bd0b60"
PROOF = "f1fcd301b87de447b7443ea20cfeda11ec55df67"
ACTION = "ordinary-low-dimensional-compactification--native-geometry"
BASE_ACTION = "ordinary-low-dimensional-compactification--base-index-two-breaking"
ORIGINAL_NODE_SHA = "756ce6ef28317790517303625162df638079c6bc406d420c70c918b52c5d8ec7"
EVIDENCE = "blueprint/evidence/retained-unary-geometry-f409"
HELPER = EVIDENCE + "/metadata-integration-helper.py"
HELPER_SHA = "f1d60b8ad1c4922d17816bb380c689226704164cf38d840e859d3940db255be7"
ACCEPTANCE = EVIDENCE + "/acceptance.json"
MANIFEST = "ci/lean/contributions/retained-unary-geometry-20261207-f409.json"
SOURCE_PREFIX = "JainFirst/Unconditional/NativeRetainedUnaryGeometry/"
OWNED = {SOURCE_PREFIX + x + ".lean" for x in ("Core", "Stage", "Trine", "Audit", "Consumer")}
TOP_EVIDENCE = {EVIDENCE + ".md", EVIDENCE + "-source-recovery.json"}
METADATA = {
    "blueprint/milestones.json", "blueprint/atomic/catalogue.json",
    "blueprint/atomic/decisions.json", "blueprint/atomic/manifest.json",
    "blueprint/evidence/complete-source-audit.json",
}
FROZEN = (
    "blueprint/frozen.lock.json", "blueprint/frozen.json",
    "blueprint/frozen_layout.json", "blueprint/layout_areas.json",
)
GENERATED = {
    "blueprint/index.html", "blueprint/dependency_graph.svg",
    "blueprint/archived.html", "blueprint/bundled.html",
}
COORDINATION = "blueprint/coordination.md"
HISTORY = "blueprint/atomic/history/retainedUnaryGeometryF409_20261208-before.json"
RUN_PREFIX = EVIDENCE + "/reintegration-9df/"
CONTROL_SCRIPT = "ci/reintegration/reintegrate_geometry_f409.py"
CONTROL_WORKFLOW = ".github/workflows/jain-f409-geometry-metadata-reintegration.yml"
EXPORT_LIMIT = 2 * 1024**2
CHUNK_BYTES = 24576  # base64 payload at most 32 KiB per numbered line


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def unique(pairs):
    out = {}
    for key, value in pairs:
        require(key not in out, "Duplicate JSON key: " + key)
        out[key] = value
    return out


def decode(data):
    return json.loads(data, object_pairs_hook=unique)


def encoded(value):
    return (json.dumps(value, ensure_ascii=True, sort_keys=True, indent=2) + "\n").encode()


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], stderr=subprocess.PIPE)


def file_path(repo, name):
    p = PurePosixPath(name)
    require(name and not p.is_absolute() and ".." not in p.parts
            and "\\" not in name and p.as_posix() == name
            and p.parts[0] != ".git", "Unsafe path: " + name)
    result = repo / name
    require(result.resolve().is_relative_to(repo), "Path escapes checkout")
    require(not any(x.is_symlink() for x in (result, *result.parents)
                    if x != repo.parent), "Symlink in path: " + name)
    return result


def tree(repo, commit):
    rows = {}
    for raw in git(repo, "ls-tree", "-r", "-z", commit).split(b"\0"):
        if not raw:
            continue
        meta, path = raw.split(b"\t", 1)
        mode, kind, sha = meta.decode().split(" ")
        name = path.decode("utf-8")
        require(name not in rows, "Duplicate Git path")
        rows[name] = {"mode": mode, "kind": kind, "git_blob": sha}
    return rows


def committed(repo, commit, name):
    return git(repo, "show", commit + ":" + name)


def write(repo, name, data, mode="100644"):
    path = file_path(repo, name)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    path.chmod(0o755 if mode == "100755" else 0o644)


def snapshot_nodes(repo, name):
    data = decode(file_path(repo, name).read_bytes())
    nodes = data["nodes"]
    result = {n["id"]: n for n in nodes}
    require(len(result) == len(nodes), "Duplicate action ID")
    return result


def node_digest(node):
    generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    value = {k: v for k, v in node.items() if k not in generated}
    return digest(json.dumps(value, ensure_ascii=False, sort_keys=True).encode())


def guard(repo, package, control):
    require(os.environ.get("GITHUB_ACTIONS") == "true", "Hosted Actions required")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong repository")
    require(os.environ.get("GITHUB_EVENT_NAME") == "pull_request", "Wrong trigger")
    event = decode(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    pr = event["pull_request"]
    require(pr["head"]["repo"]["full_name"] == REPOSITORY
            and pr["base"]["repo"]["full_name"] == REPOSITORY
            and pr["head"]["ref"] == HELPER_BRANCH, "Wrong helper PR")
    require(git(control, "rev-parse", "HEAD").decode().strip() == pr["head"]["sha"],
            "Executed control checkout is not the PR head")
    for root, commit in ((repo, MAIN), (package, PACKAGE)):
        require(git(root, "rev-parse", "HEAD").decode().strip() == commit,
                "Checkout has the wrong immutable commit")
        require(not git(root, "status", "--porcelain=v1", "-z"), "Dirty checkout")
    require(git(repo, "rev-parse", "HEAD^{tree}").decode().strip() == MAIN_TREE,
            "Wrong current-main tree")
    return pr["head"]["sha"]


def run_checked(command, cwd, output, label):
    result = subprocess.run(command, cwd=cwd, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, check=False)
    (output / (label + ".txt")).write_bytes(result.stdout)
    print("F409_COMMAND " + json.dumps({"label": label, "exit_code": result.returncode,
          "output_bytes": len(result.stdout), "output_sha256": digest(result.stdout)}), flush=True)
    if result.stdout:
        sys.stdout.write(result.stdout.decode("utf-8", errors="replace"))
        sys.stdout.flush()
    require(result.returncode == 0, label + " failed")
    return result.stdout


def utf16_size(text):
    # Equivalent to len(prefix.encode("utf-16-le")) // 2 at each boundary.
    return len(text.encode("utf-16-le")) // 2


def tokens(text):
    # Preserve entire JSON strings and every delimiter. This also partitions
    # non-JSON text exactly; token meanings play no role in byte reconstruction.
    values = re.findall(r'"(?:\\.|[^"\\])*"|[^"\[\]{},:\n]+|.', text, flags=re.DOTALL)
    require("".join(values) == text, "Tokenization lost text")
    return values


def transport(before, after):
    old = before.decode("utf-8")
    new = after.decode("utf-8")
    # Strict UTF-8 decoding rejects encoded surrogate code points.
    old_lines, new_lines = old.splitlines(keepends=True), new.splitlines(keepends=True)
    line_offsets = [0]
    for line in old_lines:
        line_offsets.append(line_offsets[-1] + utf16_size(line))
    operations = []
    for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(
            None, old_lines, new_lines).get_opcodes():
        if tag == "equal":
            operations.append({"copy": [i1, i2]})
        elif tag != "delete":
            left, right = "".join(old_lines[i1:i2]), "".join(new_lines[j1:j2])
            if max(len(left), len(right)) <= 65536:
                operations.append({"insert": new_lines[j1:j2]})
                continue
            a, b = tokens(left), tokens(right)
            offsets = [line_offsets[i1]]
            for token in a:
                offsets.append(offsets[-1] + utf16_size(token))
            for kind, x1, x2, y1, y2 in difflib.SequenceMatcher(None, a, b).get_opcodes():
                if kind == "equal":
                    operations.append({"copy16": [offsets[x1], offsets[x2]]})
                elif kind != "delete":
                    operations.append({"insert": ["".join(b[y1:y2])]})
    # Independently reconstruct every operation locally before logging it.
    old16 = old.encode("utf-16-le")
    rebuilt = []
    for op in operations:
        if "copy" in op:
            start, end = op["copy"]
            rebuilt.append("".join(old_lines[start:end]))
        elif "copy16" in op:
            start, end = op["copy16"]
            # Strict decoding rejects an offset that splits a surrogate pair.
            rebuilt.append(old16[2 * start:2 * end].decode("utf-16-le"))
        else:
            rebuilt.extend(op["insert"])
    require("".join(rebuilt).encode("utf-8") == after, "Lossless export reconstruction differs")
    return operations


def prepare(repo, package, output, control):
    control_head = guard(repo, package, control)
    require(not output.exists(), "Output directory must be new")
    require(not output.is_relative_to(repo) and not output.is_relative_to(package),
            "Output directory must be outside both checkouts")
    output.mkdir(parents=True)
    old_tree, package_tree = tree(repo, MAIN), tree(package, PACKAGE)
    # New peer Lean additions cannot alter the existing accepted dependency sources.
    retained_sources = [p for p in package_tree if p.endswith(".lean") and p not in OWNED]
    for name in retained_sources:
        require(old_tree.get(name) == package_tree[name], "Existing Lean source changed: " + name)
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        require(old_tree.get(name) == package_tree[name], "Compiler/package configuration changed")
    for name in package_tree:
        if name.startswith("paper/"):
            require(old_tree.get(name) == package_tree[name], "Manuscript changed: " + name)
    before_nodes = {p: snapshot_nodes(repo, p) for p in
                    ("blueprint/milestones.json", "blueprint/atomic/catalogue.json")}
    before_frozen = {p: file_path(repo, p).read_bytes() for p in FROZEN}
    original = before_nodes["blueprint/milestones.json"][ACTION]
    require(original["status"] == "open" and node_digest(original) == ORIGINAL_NODE_SHA,
            "Original Open action differs")
    require(before_nodes["blueprint/milestones.json"][BASE_ACTION]["status"] == "open",
            "Unexpected BASE status")
    copied = sorted(p for p in package_tree if p in OWNED or p == MANIFEST
                    or p in TOP_EVIDENCE or p.startswith(EVIDENCE + "/"))
    require(set(OWNED | TOP_EVIDENCE | {MANIFEST, ACCEPTANCE, HELPER}) <= set(copied),
            "Incomplete accepted package")
    for name in copied:
        entry = package_tree[name]
        require(name not in old_tree and not file_path(repo, name).exists(),
                "Package would overwrite a current-main path: " + name)
        require(entry["kind"] == "blob" and entry["mode"] in ("100644", "100755"),
                "Nonregular package file")
        data = committed(package, PACKAGE, name)
        require(git_blob(data) == entry["git_blob"], "Accepted package blob differs")
        write(repo, name, data, entry["mode"])
    acceptance = decode(file_path(repo, ACCEPTANCE).read_bytes())
    require(acceptance["accepted"] is True and acceptance["action"] == ACTION
            and acceptance["proofSourceCommit"] == PROOF
            and acceptance["originalNodeSha256"] == ORIGINAL_NODE_SHA,
            "Accepted mathematical envelope changed")
    require(digest(file_path(repo, HELPER).read_bytes()) == HELPER_SHA,
            "Reviewed metadata helper changed")
    require(decode(file_path(repo, MANIFEST).read_bytes())["action"] == ACTION,
            "Wrong single-action manifest")

    before_coord = file_path(repo, COORDINATION).read_bytes().decode("utf-8")
    accepted_coord = committed(package, PACKAGE, COORDINATION).decode("utf-8")
    old_claims = [p for p in before_coord.split("\n\n")
                  if p.startswith("Active Codex retained unary-geometry lane")]
    done_claims = [p for p in accepted_coord.split("\n\n")
                   if p.startswith("Completed Codex retained unary-geometry lane")]
    require(len(old_claims) == len(done_claims) == 1
            and ACTION in old_claims[0] and ACTION in done_claims[0], "Ambiguous own claim")
    after_coord = before_coord.replace(old_claims[0], done_claims[0], 1)
    require(after_coord.replace(done_claims[0], old_claims[0], 1) == before_coord,
            "Peer coordination changed")
    file_path(repo, COORDINATION).write_bytes(after_coord.encode("utf-8"))

    helper_output = run_checked(
        [sys.executable, "-B", str(file_path(repo, HELPER)), "--repo", str(repo),
         "--expected-head", MAIN, "--evidence", ACCEPTANCE,
         "--accept-reviewed-evidence", "--apply"], repo, output, "metadata-helper")
    helper_review = decode(helper_output)
    require(helper_review["metadataBaseCommit"] == MAIN
            and helper_review["proofSourceCommit"] == PROOF
            and helper_review["action"] == ACTION
            and helper_review["mode"] == "applied-locally-not-built-or-published",
            "Unexpected accepted-helper result")
    builder_output = run_checked([sys.executable, "-B", "blueprint/build.py"],
                                 repo, output, "blueprint-build")

    for name, prior in before_nodes.items():
        current = snapshot_nodes(repo, name)
        require(list(current) == list(prior), "Active action inventory changed")
        require([k for k in prior if prior[k] != current[k]] == [ACTION],
                "Another action record changed")
        require({k: v for k, v in current[ACTION].items() if k not in {"status", "files", "evidence"}}
                == {k: v for k, v in prior[ACTION].items() if k not in {"status", "files", "evidence"}},
                "Original mathematical contract changed")
        require(current[ACTION]["status"] == "proved" and current[BASE_ACTION]["status"] == "open",
                "Unexpected owned statuses")
    for name, prior in before_frozen.items():
        require(file_path(repo, name).read_bytes() == prior, "Frozen graph/layout changed: " + name)
    require(file_path(repo, COORDINATION).read_bytes() == after_coord.encode("utf-8"), "Coordination drifted")
    for name in copied:
        require(git_blob(file_path(repo, name).read_bytes()) == package_tree[name]["git_blob"],
                "Accepted copied evidence/source changed")

    write(repo, RUN_PREFIX + "metadata-helper-output.json", helper_output)
    write(repo, RUN_PREFIX + "blueprint-build-output.txt", builder_output)
    controls = {}
    for name in (CONTROL_SCRIPT, CONTROL_WORKFLOW):
        data = file_path(control, name).read_bytes()
        controls[name] = {"sha256": digest(data), "git_blob": git_blob(data), "bytes": len(data)}
    review = {
        "schema": "jain-f409.metadata-reintegration-review.v1",
        "status": "actual-metadata-helper-and-blueprint-builder-passed",
        "metadataBaseCommit": MAIN, "metadataBaseTree": MAIN_TREE,
        "acceptedPackageCommit": PACKAGE, "proofSourceCommit": PROOF,
        "controlHead": control_head, "controls": controls,
        "provider": {"repository": REPOSITORY, "run": int(os.environ["GITHUB_RUN_ID"]),
                     "attempt": int(os.environ["GITHUB_RUN_ATTEMPT"])},
        "action": ACTION, "originalNodeSha256": ORIGINAL_NODE_SHA,
        "metadataHelperSha256": HELPER_SHA,
        "existing_lean_sources_unchanged": len(retained_sources),
        "other_action_records_unchanged": True, "peer_coordination_preserved": True,
        "all_four_frozen_files_unchanged": {p: digest(v) for p, v in before_frozen.items()},
        "actualBuilderCommand": [sys.executable, "-B", "blueprint/build.py"],
        "actualBuilderExitCode": 0, "actualBuilderLogSha256": digest(builder_output),
        "relayout": False, "base_action_status": "open",
        "verificationBoundary": "Bookkeeping integration and an actual blueprint build only. "
            "Compiler provenance remains the accepted immutable f1 proof and packet; no new Lean run.",
        "changedFileManifest": "The complete F409_EXPORT envelope contains every changed path, "
            "exact bytes/SHA256/Git blob/mode and lossless transport, including this review itself.",
    }
    write(repo, RUN_PREFIX + "review.json", encoded(review))
    extra = {RUN_PREFIX + x for x in
             ("metadata-helper-output.json", "blueprint-build-output.txt", "review.json")}
    changed = set(x.decode() for x in git(repo, "diff", "--name-only", "-z", MAIN).split(b"\0") if x)
    changed |= set(x.decode() for x in git(repo, "ls-files", "--others", "-z").split(b"\0") if x)
    allowed = set(copied) | METADATA | {HISTORY, COORDINATION} | GENERATED | extra
    required_changes = set(copied) | METADATA | {HISTORY, COORDINATION} | extra | {
        "blueprint/index.html", "blueprint/dependency_graph.svg"}
    require(changed <= allowed and required_changes <= changed,
            "Unexpected or missing changed files")
    rows = []
    for name in sorted(changed):
        path = file_path(repo, name)
        require(path.is_file() and not path.is_symlink(), "Deleted or nonregular result")
        data = path.read_bytes()
        mode = "100755" if stat.S_IMODE(path.stat().st_mode) & 0o111 else "100644"
        before = old_tree.get(name)
        require(before is None or (before["kind"] == "blob" and before["mode"] == mode),
                "Changed existing mode")
        row = {"path": name, "beforeGitBlob": before["git_blob"] if before else None,
               "afterBytes": len(data), "afterSha256": digest(data),
               "afterGitBlob": git_blob(data), "mode": mode}
        accepted = package_tree.get(name)
        if accepted and accepted["git_blob"] == row["afterGitBlob"] and accepted["mode"] == mode:
            row["reuse"] = {"commit": PACKAGE, "gitBlob": accepted["git_blob"]}
        else:
            prior = committed(repo, MAIN, name) if before else b""
            if before:
                require(git_blob(prior) == before["git_blob"], "Before blob differs")
            row["operations"] = transport(prior, data)
        rows.append(row)
    require(git(repo, "rev-parse", "HEAD").decode().strip() == MAIN, "Checkout HEAD changed")
    export = {"schema": "jain-f409.metadata-reintegration-export.v1",
              "codec": "python-splitlines-keepends-and-utf16-spans-v1",
              "metadataBaseCommit": MAIN, "metadataBaseTree": MAIN_TREE,
              "acceptedPackageCommit": PACKAGE, "proofSourceCommit": PROOF,
              "controlHead": control_head, "action": ACTION,
              "originalNodeSha256": ORIGINAL_NODE_SHA, "review": review,
              "files": rows, "frozenSha256": review["all_four_frozen_files_unchanged"],
              "no_ref_writes": True, "no_new_compiler_acceptance": True}
    raw = json.dumps(export, ensure_ascii=True, sort_keys=True, separators=(",", ":")).encode("ascii")
    require(len(raw) <= EXPORT_LIMIT, "Complete export exceeds the reviewed 2 MiB bound")
    (output / "export.json").write_bytes(raw)
    (output / "export-manifest.json").write_bytes(encoded({
        "bytes": len(raw), "sha256": digest(raw), "files": len(rows),
        "codec": export["codec"], "metadataBaseCommit": MAIN,
        "acceptedPackageCommit": PACKAGE, "proofSourceCommit": PROOF}))
    chunks = [raw[i:i + CHUNK_BYTES] for i in range(0, len(raw), CHUNK_BYTES)]
    print("F409_EXPORT_BEGIN " + json.dumps(
        {"schema": export["schema"], "bytes": len(raw), "sha256": digest(raw),
         "chunks": len(chunks), "chunkBytes": CHUNK_BYTES}, separators=(",", ":")), flush=True)
    for i, chunk in enumerate(chunks):
        print("F409_EXPORT_CHUNK %06d/%06d " % (i + 1, len(chunks))
              + base64.b64encode(chunk).decode("ascii"), flush=True)
    print("F409_EXPORT_END " + digest(raw), flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", required=True, type=Path)
    p.add_argument("--package", required=True, type=Path)
    p.add_argument("--output", required=True, type=Path)
    args = p.parse_args()
    control = Path(__file__).resolve().parents[2]
    try:
        prepare(args.repo.resolve(), args.package.resolve(), args.output.resolve(), control)
    except Exception as error:
        print("F409_FAILURE " + json.dumps({"type": type(error).__name__, "message": str(error)}), flush=True)
        raise
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
