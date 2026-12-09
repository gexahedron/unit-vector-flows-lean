#!/usr/bin/env python3
"""Publish six already-reviewed metadata files to one isolated branch."""
import base64
import hashlib
import io
import json
import lzma
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/continuation-finite-energy-metadata-20261209-4210"
REF = "refs/heads/" + BRANCH
BASE = "cc24ccbddfb4105c4ca4f4b47522d4d12f88023d"
SEED = "17a0bb03579b83b15a97c3affda61238a89ab600"
PREFIX = "docs/validation/continuation-finite-energy-4210/"
PAYLOAD = PREFIX + "publication-payload/"
MANIFEST_SHA = "a21654338fe78ac0d040fafba9cb1dd333907ebb0a801548ecf27ff0a1f34b19"
ARCHIVE_SHA = "757f1f454b340f0b12e8b778b8f0029eaa16a5d74576161718e4f5888bd6ef5b"
HELPER = "tools/lean/continuation_finite_energy_metadata_publish_4210.py"
WORKFLOW = ".github/workflows/continuation-finite-energy-metadata-publish-4210.yml"
TARGETS = (
    "blueprint/atomic/catalogue.json", "blueprint/coordination.md",
    "blueprint/dependency_graph.svg", "blueprint/evidence/complete-source-audit.json",
    "blueprint/index.html", "blueprint/milestones.json",
)
OWNED_EVIDENCE = "blueprint/evidence/continuation-finite-energy-4210/"


def need(test, message):
    if not test:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def git(*args):
    # Credentials remain in actions/checkout's scoped Git configuration.
    # Capture output so errors cannot print configuration or authentication data.
    result = subprocess.run(["git", *args], check=False, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE)
    need(result.returncode == 0, "Git operation failed: " + args[0])
    return result.stdout


def textgit(*args):
    return git(*args).decode("utf-8").strip()


def entries(tree, paths):
    result = {}
    for raw in git("ls-tree", "-z", tree, "--", *paths).split(b"\0"):
        if not raw:
            continue
        header, path = raw.split(b"\t", 1)
        mode, kind, oid = header.decode("ascii").split()
        result[path.decode("utf-8")] = (mode, kind, oid)
    need(set(result) == set(paths), "Tracked file inventory differs")
    return result


def changes(old, new):
    fields = git("diff", "--name-status", "--no-renames", "-z", old, new, "--").split(b"\0")
    need(fields[-1] == b"" and (len(fields) - 1) % 2 == 0, "Malformed Git change inventory")
    return [(fields[i].decode("ascii"), fields[i + 1].decode("utf-8"))
            for i in range(0, len(fields) - 1, 2)]


def allowed(path):
    return path in (HELPER, WORKFLOW) or path.startswith(PREFIX) or path.startswith(OWNED_EVIDENCE)


def checked_file(repo, head, path):
    info = entries(head, [path])[path]
    need(info[:2] == ("100644", "blob"), "Control/payload must be a regular tracked file")
    target = repo / path
    need(target.is_file() and not target.is_symlink(), "Missing or linked checked file")
    raw = target.read_bytes()
    need(blob(raw) == info[2], "Checked bytes differ from the exact workflow head: " + path)
    return raw


def decode_payload(repo, head):
    raw = checked_file(repo, head, PAYLOAD + "manifest.json")
    need(sha(raw) == MANIFEST_SHA, "Reviewed transport manifest changed")
    manifest = json.loads(raw)
    need(manifest["schema"] == "continuation-finite-energy-reviewed-metadata-transport-4210/v1"
         and manifest["repository"] == REPOSITORY and manifest["branch"] == BRANCH
         and manifest["base_commit"] == BASE and set(manifest["files"]) == set(TARGETS)
         and manifest["archive_bytes"] == 1328268 and manifest["archive_sha256"] == ARCHIVE_SHA
         and manifest["tar_bytes"] == 15912960 and len(manifest["parts"]) == 6,
         "Transport manifest scope differs")
    chunks = []
    for number, row in enumerate(manifest["parts"]):
        need(row["path"] == PAYLOAD + f"part-{number:04d}.b64", "Unexpected part sequence")
        encoded = checked_file(repo, head, row["path"])
        need(len(encoded) == row["encoded_bytes"] and sha(encoded) == row["encoded_sha256"]
             and blob(encoded) == row["git_blob"], "Encoded part identity differs")
        decoded = base64.b64decode(encoded.strip(), validate=True)
        need(len(decoded) == row["bytes"] <= 262144 and sha(decoded) == row["sha256"],
             "Decoded part identity differs")
        chunks.append(decoded)
    archive = b"".join(chunks)
    need(len(archive) == 1328268 and sha(archive) == ARCHIVE_SHA, "Original reviewed archive differs")
    decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=128 * 1024**2)
    raw_tar = decoder.decompress(archive, max_length=15912961)
    need(len(raw_tar) == 15912960 and decoder.eof and not decoder.unused_data,
         "XZ expansion differs, exceeds its bound or contains another stream")
    bodies = {}
    with tarfile.open(fileobj=io.BytesIO(raw_tar), mode="r:") as tar:
        for member in tar:
            need(member.name in TARGETS and member.name not in bodies
                 and member.isfile() and member.mode == 0o644 and not member.pax_headers,
                 "Archive must contain only the six unique regular reviewed paths")
            row = manifest["files"][member.name]
            need(member.size == row["bytes"], "Archive member size differs")
            source = tar.extractfile(member)
            need(source is not None, "Missing archive member")
            body = source.read()
            need(len(body) == row["bytes"] and sha(body) == row["sha256"]
                 and blob(body) == row["git_blob"], "Reviewed metadata bytes differ")
            bodies[member.name] = body
    need(set(bodies) == set(TARGETS), "Missing reviewed metadata destination")
    return manifest, bodies


def main():
    repo = Path.cwd().resolve()
    need(os.environ.get("GITHUB_ACTIONS") == "true"
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
         and os.environ.get("GITHUB_REF") == REF, "Wrong repository, event or publication branch")
    head = os.environ.get("GITHUB_SHA", "")
    need(re.fullmatch(r"[0-9a-f]{40}", head) and textgit("rev-parse", "HEAD") == head,
         "Checkout differs from the exact push-event commit")
    need(os.environ.get("GITHUB_WORKFLOW_SHA") == head
         and os.environ.get("GITHUB_WORKFLOW_REF") == REPOSITORY + "/" + WORKFLOW + "@" + REF,
         "Executed workflow does not belong to this exact branch head")
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    need(event["repository"]["full_name"] == REPOSITORY and event["ref"] == REF
         and event["after"] == head and not event.get("deleted"), "Push event identity differs")
    need(Path(__file__).resolve() == repo / HELPER, "Unexpected publisher helper location")
    git("merge-base", "--is-ancestor", BASE, head)
    git("merge-base", "--is-ancestor", SEED, head)
    need(not git("status", "--porcelain", "-z", "--untracked-files=all"),
         "Publication starts only from the clean sparse checkout")
    checked_file(repo, head, HELPER)
    checked_file(repo, head, WORKFLOW)
    manifest, bodies = decode_payload(repo, head)
    base_files, current_files = entries(BASE, TARGETS), entries(head, TARGETS)
    expected = {path: ("100644", "blob", manifest["files"][path]["git_blob"]) for path in TARGETS}
    need(all(row[:2] == ("100644", "blob") for row in base_files.values()),
         "Base destinations are not the reviewed regular files")
    need(current_files == base_files or current_files == expected,
         "Intervening or partial destination edits must not be overwritten")
    for old in (BASE, SEED):
        for status, path in changes(old, head):
            need(status in ("A", "M") and (allowed(path) or path in TARGETS),
                 "Unexpected proof/control/deletion change before publication: " + path)
            need(entries(head, [path])[path][:2] == ("100644", "blob"),
                 "Changed entry is not a regular file")
            if path in TARGETS:
                need(current_files == expected, "Unreviewed destination change")
            elif old == SEED and path not in (HELPER, WORKFLOW):
                need(status == "A", "Existing seeded evidence must be preserved unchanged")
    if current_files == expected:
        print(json.dumps({"result": "already-published-exact-reviewed-metadata",
                          "commit": head, "branch": BRANCH, "manifest_sha256": MANIFEST_SHA}))
        return
    original_tree = textgit("rev-parse", head + "^{tree}")
    for path, body in bodies.items():
        destination = repo / path
        for parent in destination.parents:
            if parent == repo:
                break
            need(not parent.is_symlink(), "Linked destination parent")
        need(not destination.is_symlink(), "Linked destination")
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(body)
        need(sha(destination.read_bytes()) == manifest["files"][path]["sha256"], "Written bytes differ")
    git("add", "--", *TARGETS)
    proposed_tree = textgit("write-tree")
    need(changes(original_tree, proposed_tree) == [("M", path) for path in sorted(TARGETS)]
         and entries(proposed_tree, TARGETS) == expected,
         "Proposed full Git tree changes more than the exact six reviewed blobs")
    with tempfile.TemporaryDirectory(prefix="metadata-publisher-4210-") as directory:
        hooks = Path(directory)
        git("-c", "core.hooksPath=" + str(hooks), "-c", "user.name=github-actions[bot]",
            "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
            "commit", "--quiet", "--no-gpg-sign", "-m",
            "Publish reviewed continuation finite-energy metadata (4210)")
        published = textgit("rev-parse", "HEAD")
        need(textgit("rev-list", "--parents", "-n", "1", published).split() == [published, head]
             and textgit("rev-parse", published + "^{tree}") == proposed_tree,
             "Publication commit is not the expected single-parent fast-forward")
        # A normal push supplies this advertised old ID to receive-pack, which
        # atomically rejects a ref changed after the hook. No force flag is used.
        hook = hooks / "pre-push"
        hook.write_text(
            "#!/usr/bin/env python3\nimport sys\n"
            "rows=[line.split() for line in sys.stdin if line.strip()]\n"
            f"ok=(len(rows)==1 and len(rows[0])==4 and rows[0][1]=={published!r}"
            f" and rows[0][2]=={REF!r} and rows[0][3]=={head!r})\n"
            "sys.exit(0 if ok else 1)\n")
        hook.chmod(0o755)
        git("-c", "core.hooksPath=" + str(hooks), "-c", "push.followTags=false",
            "push", "--porcelain", "--no-follow-tags", "origin", published + ":" + REF)
    print(json.dumps({"result": "published-exact-reviewed-metadata", "previous_head": head,
                      "commit": published, "tree": proposed_tree, "branch": BRANCH,
                      "manifest_sha256": MANIFEST_SHA, "destinations": list(TARGETS),
                      "all_other_tree_entries_preserved": True,
                      "transport_only": True, "compiler_or_acceptance_gate_changed": False}))


if __name__ == "__main__":
    main()
