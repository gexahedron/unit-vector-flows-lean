#!/usr/bin/env python3
"""Stage the exact reviewed payload; retain controls for connector cleanup."""
from __future__ import annotations
import base64
from collections import Counter
from datetime import datetime, timezone
import hashlib
import io
import json
import lzma
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tarfile
import tempfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/proof-reduction-980c-publish"
REF = "refs/heads/" + BRANCH
BASE = "567539c1d72b10e93004a23382ee1da85a505e61"
PREFIX = ".github/proof-reduction-980c-publication/"
HELPER = PREFIX + "materialize.py"
WORKFLOW = ".github/workflows/proof-reduction-980c-publication.yml"
MANIFEST = PREFIX + "manifest.json"
MANIFEST_SHA = "5b0f6ed0e68e0c8b58e80d3a333ded0b29893fbdc0937e9ec0f3cefcada491b2"
EXACT_ALLOWED = {
    "blueprint/archived.html", "blueprint/atomic/catalogue.json",
    "blueprint/atomic/decisions.json", "blueprint/atomic/manifest.json",
    "blueprint/dependency_graph.svg", "blueprint/evidence/complete-source-audit.json",
    "blueprint/frozen.json", "blueprint/frozen.lock.json", "blueprint/frozen_layout.json",
    "blueprint/index.html", "blueprint/layout-audit.json", "blueprint/layout_areas.json",
    "blueprint/math-references.json", "blueprint/milestones.json",
    "blueprint/atomic/history/proof-reduction-980c-before.json",
    "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex",
    "paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf",
}

def need(condition, message):
    if not condition:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def oid(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()

def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def parse(raw):
    return json.loads(raw, object_pairs_hook=unique)

def safe(name):
    need(isinstance(name, str) and name and "\\" not in name and "\0" not in name, "Unsafe path")
    path = PurePosixPath(name)
    need(path.as_posix() == name and not path.is_absolute() and ".." not in path.parts, "Unsafe path")
    return name

def allowed(name):
    safe(name)
    return name in EXACT_ALLOWED or name.startswith("blueprint/evidence/proof-reduction-980c/")

def git(repo, *args):
    result = subprocess.run(["git", *args], cwd=repo, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    need(result.returncode == 0, "Git operation failed: " + args[0])
    return result.stdout

def textgit(repo, *args):
    return git(repo, *args).decode().strip()

def paths(repo, *args):
    return {name.decode() for name in git(repo, *args).split(b"\0") if name}

def tree_entry(repo, tree, name):
    value = git(repo, "ls-tree", "-z", tree, "--", safe(name))
    if not value:
        return None
    rows = value.split(b"\0")
    need(len(rows) == 2 and not rows[1], "Ambiguous tree entry")
    header, actual = rows[0].split(b"\t", 1)
    mode, kind, blob = header.decode().split()
    need(actual.decode() == name and mode == "100644" and kind == "blob", "Nonregular tree entry")
    return blob

def plain(root, name):
    path = root / safe(name)
    need(path.resolve().is_relative_to(root), "Destination escapes root")
    for entry in (path, *path.parents):
        if entry == root:
            break
        need(not entry.is_symlink(), "Linked destination or parent")
    return path

def checked(root, head, name):
    path = plain(root, name)
    need(path.is_file(), "Missing tracked transport file")
    raw = path.read_bytes()
    need(oid(raw) == tree_entry(root, head, name), "Transport bytes differ from workflow head")
    return raw

def protected(root, manifest):
    for name, expected in manifest["protected"].items():
        raw = plain(root, name).read_bytes()
        need(sha(raw) == expected["sha256"] and oid(raw) == expected["git_blob"],
             "Protected source/control changed: " + name)

def write_files(root, bodies):
    for name, raw in bodies.items():
        target = plain(root, name)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
        target.chmod(0o644)

def decode(root, head):
    raw = checked(root, head, MANIFEST)
    need(sha(raw) == MANIFEST_SHA, "Transport manifest changed")
    manifest = parse(raw)
    need(manifest["schema"] == "reviewed-proof-reduction-980c-transport/v1"
         and manifest["repository"] == REPOSITORY and manifest["branch"] == BRANCH
         and manifest["base"] == BASE, "Transport scope differs")
    files = manifest["files"]
    need(isinstance(files, dict) and 0 < len(files) <= 256 and all(allowed(n) for n in files), "Payload scope differs")
    need({"blueprint/index.html", "blueprint/milestones.json"} <= files.keys(), "Missing graph artifacts")
    need(all(0 <= row["bytes"] <= 32 * 1024**2 and row["mode"] == "100644" for row in files.values())
         and sum(row["bytes"] for row in files.values()) <= 128 * 1024**2, "Payload size exceeds scope")
    need(0 < manifest["archive_bytes"] <= 32 * 1024**2
         and 0 < manifest["tar_bytes"] <= 130 * 1024**2, "Archive size exceeds scope")
    need(0 < len(manifest["parts"]) <= 683, "Unexpected chunk count")
    chunks = []
    controls = {HELPER, WORKFLOW, MANIFEST}
    for number, row in enumerate(manifest["parts"]):
        name = PREFIX + f"part-{number:04d}.b64"
        need(row["path"] == name, "Chunk sequence differs")
        body = checked(root, head, name)
        need(len(body) == row["encoded_bytes"] <= 65536 and sha(body) == row["encoded_sha256"]
             and oid(body) == row["git_blob"], "Encoded chunk differs")
        chunk = base64.b64decode(body, validate=True)
        need(len(chunk) == row["bytes"] <= 48 * 1024 and sha(chunk) == row["sha256"], "Decoded chunk differs")
        chunks.append(chunk)
        controls.add(name)
    need(sorted(controls) == manifest["controls"], "Unexpected controller inventory")
    xz = b"".join(chunks)
    need(len(xz) == manifest["archive_bytes"] and sha(xz) == manifest["archive_sha256"], "Archive differs")
    decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=128 * 1024**2)
    tar = decoder.decompress(xz, max_length=manifest["tar_bytes"] + 1)
    need(len(tar) == manifest["tar_bytes"] and decoder.eof and not decoder.unused_data,
         "Archive expansion differs or contains another stream")
    bodies = {}
    with tarfile.open(fileobj=io.BytesIO(tar), mode="r:") as archive:
        for member in archive:
            need(member.name in files and member.name not in bodies and member.isfile()
                 and member.mode == 0o644 and not member.pax_headers, "Archive member scope/kind differs")
            expected = files[member.name]
            need(member.size == expected["bytes"], "Archive member size differs")
            source = archive.extractfile(member)
            need(source is not None, "Missing archive member body")
            body = source.read(expected["bytes"] + 1)
            need(len(body) == expected["bytes"] and sha(body) == expected["sha256"]
                 and oid(body) == expected["git_blob"], "Reviewed file bytes differ")
            bodies[member.name] = body
    need(bodies.keys() == files.keys(), "Archive inventory incomplete")
    return manifest, bodies

def normalize_timestamp(raw):
    text = raw.decode()
    marker = "const data = "
    need(text.count(marker) == 1, "Rendered data delimiter differs")
    start = text.index(marker) + len(marker)
    data, end = json.JSONDecoder(object_pairs_hook=unique).raw_decode(text[start:])
    need(text[start + end:start + end + 1] == ";", "Rendered JSON termination differs")
    stamp = data["meta"]["generated"]
    instant = datetime.fromisoformat(stamp)
    need(instant.tzinfo is not None, "Rendered generation time lacks timezone")
    token = json.dumps(stamp).encode()
    need(raw.count(token) == 1, "Generation timestamp is not unique")
    return raw.replace(token, b'"<actual-build-time>"', 1), instant

def verify_build(repo, head, manifest, bodies, logdir):
    with tempfile.TemporaryDirectory(prefix="proof-reduction-verify-980c-") as temp:
        work = Path(temp) / "checkout"
        git(repo, "worktree", "add", "--detach", str(work), head)
        try:
            write_files(work, bodies)
            protected(work, manifest)
            before = datetime.now(timezone.utc)
            env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
            for key in ("GH_TOKEN", "GITHUB_TOKEN", "GH_ENTERPRISE_TOKEN", "GITHUB_ENTERPRISE_TOKEN"):
                env.pop(key, None)
            result = subprocess.run([sys.executable, "-B", "blueprint/build.py"], cwd=work,
                                    env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=600)
            after = datetime.now(timezone.utc)
            (logdir / "builder.stdout").write_bytes(result.stdout)
            (logdir / "builder.stderr").write_bytes(result.stderr)
            need(result.returncode == 0, "Unchanged blueprint builder failed")
            protected(work, manifest)
            for name, raw in bodies.items():
                actual = plain(work, name).read_bytes()
                if name == "blueprint/index.html":
                    left, _ = normalize_timestamp(raw)
                    right, actual_time = normalize_timestamp(actual)
                    need(left == right and before <= actual_time <= after,
                         "Rendered page differs beyond its actual generation timestamp")
                else:
                    need(actual == raw, "Builder changed reviewed bytes: " + name)
            changed = paths(work, "diff", "--name-only", "-z", "HEAD")
            changed |= paths(work, "ls-files", "--others", "--exclude-standard", "-z")
            need(changed <= bodies.keys(), "Builder changed an unreviewed path")
            graph = parse(plain(work, "blueprint/milestones.json").read_bytes())
            need(len(graph["nodes"]) == manifest["nodes"]
                 and dict(Counter(n["status"] for n in graph["nodes"])) == manifest["counts"]
                 and sum(len(n["needs"]) for n in graph["nodes"]) == manifest["edges"], "Graph counts differ")
            return {"exit_code": result.returncode, "started": before.isoformat(), "ended": after.isoformat(),
                    "stdout_sha256": sha(result.stdout), "stderr_sha256": sha(result.stderr),
                    "comparison": manifest["builder_comparison"], "original_bytes_published": True}
        finally:
            git(repo, "worktree", "remove", "--force", str(work))

def remote_head(repo, expected):
    need(textgit(repo, "ls-remote", "origin", REF) == expected + "\t" + REF,
         "Publication branch moved; stop without pushing")

def main():
    repo = Path.cwd().resolve()
    need(os.environ.get("GITHUB_ACTIONS") == "true" and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and os.environ.get("GITHUB_REF") == REF,
         "Wrong workflow repository/event/branch")
    head = os.environ.get("GITHUB_SHA", "")
    need(re.fullmatch(r"[0-9a-f]{40}", head) and textgit(repo, "rev-parse", "HEAD") == head,
         "Checkout differs from the exact workflow head")
    need(os.environ.get("GITHUB_WORKFLOW_SHA") == head
         and os.environ.get("GITHUB_WORKFLOW_REF") == REPOSITORY + "/" + WORKFLOW + "@" + REF,
         "Workflow source differs from this exact branch commit")
    event = parse(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    need(event["repository"]["full_name"] == REPOSITORY and event["ref"] == REF
         and event["after"] == head and not event.get("deleted"), "Push event differs")
    need(Path(__file__).resolve() == repo / HELPER, "Unexpected materializer path")
    need(textgit(repo, "rev-list", "--parents", "-n", "1", head).split() == [head, BASE],
         "Bootstrap is not one commit on the reviewed parent")
    need(not git(repo, "status", "--porcelain=v1", "-z", "--untracked-files=all"), "Checkout is not clean")
    manifest, bodies = decode(repo, head)
    controls = set(manifest["controls"])
    need(paths(repo, "diff", "--name-only", "--no-renames", "-z", BASE, head) == controls,
         "Bootstrap commit changes unreviewed paths")
    for name in controls:
        need(tree_entry(repo, BASE, name) is None, "Temporary control already exists in baseline")
        checked(repo, head, name)
    for name, row in manifest["files"].items():
        need(tree_entry(repo, BASE, name) == row["old_git_blob"]
             and tree_entry(repo, head, name) == row["old_git_blob"], "Destination changed since review")
    protected(repo, manifest)
    remote_head(repo, head)
    logdir = Path(os.environ["RUNNER_TEMP"]) / "proof-reduction-980c-publication"
    logdir.mkdir(parents=True, exist_ok=True)
    builder = verify_build(repo, head, manifest, bodies, logdir)
    write_files(repo, bodies)
    protected(repo, manifest)
    git(repo, "add", "--force", "--", *sorted(bodies))
    tree = textgit(repo, "write-tree")
    need(paths(repo, "diff", "--name-only", "--no-renames", "-z", BASE, tree) == controls | bodies.keys(),
         "Staged complete tree changes more than controls and reviewed payload")
    need(paths(repo, "diff", "--name-only", "--no-renames", "-z", head, tree) == bodies.keys(),
         "Hosted child commit changes more than the reviewed payload")
    for name, row in manifest["files"].items():
        need(tree_entry(repo, tree, name) == row["git_blob"] and sha(plain(repo, name).read_bytes()) == row["sha256"],
             "Staged final bytes differ")
    need(all(tree_entry(repo, tree, name) == tree_entry(repo, head, name) for name in controls),
         "Hosted publication must preserve every temporary control byte-for-byte")
    remote_head(repo, head)
    with tempfile.TemporaryDirectory(prefix="publication-hooks-980c-") as directory:
        hooks = Path(directory)
        git(repo, "-c", "core.hooksPath=" + str(hooks), "-c", "user.name=github-actions[bot]",
            "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
            "commit", "--quiet", "--no-gpg-sign", "-m", "Stage reviewed proof reduction and paper for connector cleanup")
        published = textgit(repo, "rev-parse", "HEAD")
        need(textgit(repo, "rev-list", "--parents", "-n", "1", published).split() == [published, head]
             and textgit(repo, "rev-parse", "HEAD^{tree}") == tree, "Staged commit identity differs")
        receipt = {"schema": "proof-reduction-980c-publication/v1", "status": "verified-before-push",
                   "base": BASE, "bootstrap": head, "commit": published, "tree": tree,
                   "manifest_sha256": MANIFEST_SHA, "files": manifest["files"], "builder": builder,
                   "nodes": manifest["nodes"], "counts": manifest["counts"], "edges": manifest["edges"],
                   "temporary_controls_removed": False, "temporary_controls_preserved": sorted(controls),
                   "pending_connector_cleanup": True, "ordinary_push": True, "main_updated": False}
        (logdir / "receipt.json").write_bytes(encoded(receipt))
        hook = hooks / "pre-push"
        hook.write_text("#!/usr/bin/env python3\nimport sys\n"
            "rows=[line.split() for line in sys.stdin if line.strip()]\n"
            f"ok=(len(rows)==1 and len(rows[0])==4 and rows[0][1]=={published!r}"
            f" and rows[0][2]=={REF!r} and rows[0][3]=={head!r})\n"
            "sys.exit(0 if ok else 1)\n")
        hook.chmod(0o755)
        git(repo, "-c", "core.hooksPath=" + str(hooks), "-c", "push.followTags=false",
            "push", "--porcelain", "--no-follow-tags", "origin", published + ":" + REF)
    remote_head(repo, published)
    receipt["status"] = "staged-exact-reviewed-bytes-pending-connector-cleanup"
    (logdir / "receipt.json").write_bytes(encoded(receipt))
    print(json.dumps({"status": receipt["status"], "commit": published, "tree": tree,
                      "files": len(bodies), "nodes": manifest["nodes"], "counts": manifest["counts"],
                      "temporary_controls_removed": False, "pending_connector_cleanup": True}))

if __name__ == "__main__":
    main()
