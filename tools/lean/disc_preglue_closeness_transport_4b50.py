#!/usr/bin/env python3
"""Transport six exact reviewed blobs to one leased branch; never run proof acceptance."""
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
BRANCH = "codex/disc-preglue-closeness-20261209-4b50"
REF = "refs/heads/" + BRANCH
BASE = "f8779befa0c7cc301fd3b7066b2db58af613dbd9"
PROOF = "b17191a65c516f34c11684f1329f93f4f46d1468"
SEED = "06100d8911f3b65b1de1cb51e262a25080c892d8"
PREFIX = "docs/validation/disc-preglue-closeness-4b50/"
PAYLOAD = PREFIX + "publication-transport/"
INDEX_SHA = "5f1c8e5745653872408acbeb89108ccf95cf889fe2e06858fa45c31dcb874430"
ARCHIVE_SHA = "fa31e47a9e2a0d2e1d5176e386c7a4a48dbfcb4dd30c143e3efce57800595634"
ACCEPTANCE_SHA = "8e981f5717699371b8e70bbca326eae3a4d04a2585fc89f1b740ec5134c6a453"
HELPER = "tools/lean/disc_preglue_closeness_transport_4b50.py"
WORKFLOW = ".github/workflows/disc-preglue-closeness-publish-4b50.yml"
PUBLISHER = "tools/lean/disc_preglue_closeness_metadata_4b50.py"
REPORT = "blueprint/evidence/disc-preglue-closeness-4b50/publication.json"
TARGETS = ("blueprint/milestones.json", "blueprint/atomic/catalogue.json",
           "blueprint/evidence/complete-source-audit.json", "blueprint/index.html",
           "blueprint/dependency_graph.svg", REPORT)


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def git(*args, data=None):
    result = subprocess.run(["git", *args], input=data, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, check=False)
    need(result.returncode == 0, "Git operation failed: " + args[0])
    return result.stdout


def textgit(*args):
    return git(*args).decode().strip()


def tree(commit):
    rows = {}
    for row in git("ls-tree", "-rz", "--full-tree", commit).split(b"\0"):
        if row:
            header, path = row.split(b"\t", 1)
            rows[path.decode()] = tuple(header.decode().split())
    return rows


def checked(repo, snapshot, path):
    target = repo / path
    need(snapshot.get(path, ())[:2] == ("100644", "blob")
         and target.is_file() and not target.is_symlink(), "Nonregular checked file: " + path)
    raw = target.read_bytes()
    need(blob(raw) == snapshot[path][2], "Checkout bytes differ: " + path)
    return raw


def check_hashes(repo, snapshot, expected):
    for path, digest in expected.items():
        need(sha(checked(repo, snapshot, path)) == digest, "Reviewed input changed: " + path)


def payload(repo, snapshot):
    raw = checked(repo, snapshot, PAYLOAD + "index.json")
    need(sha(raw) == INDEX_SHA, "Reviewed payload index changed")
    index = json.loads(raw)
    need(index["schema"] == "disc-preglue-reviewed-transport-4b50/v1"
         and index["repository"] == REPOSITORY and index["branch"] == BRANCH
         and index["metadata_base"] == BASE and index["proof_head"] == PROOF
         and index["checked_integration"] == index["seed_commit"] == SEED
         and index["acceptance_sha256"] == ACCEPTANCE_SHA
         and set(index["files"]) == set(TARGETS) and len(index["parts"]) == 4,
         "Payload scope differs")
    chunks = []
    for number, row in enumerate(index["parts"]):
        need(row["path"] == f"payload.tar.xz.part-{number:03d}", "Wrong ordered part")
        raw = checked(repo, snapshot, PAYLOAD + row["path"])
        need(len(raw) == row["bytes"] <= 524288 and sha(raw) == row["sha256"]
             and blob(raw) == row["git_blob"], "Payload part differs")
        chunks.append(raw)
    archive = b"".join(chunks)
    need(len(archive) == index["archive_bytes"] == 1875368
         and sha(archive) == index["archive_sha256"] == ARCHIVE_SHA, "Reviewed archive differs")
    decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=128 * 1024**2)
    raw_tar = decoder.decompress(archive, max_length=15964161)
    need(len(raw_tar) == index["tar_bytes"] == 15964160 and decoder.eof
         and not decoder.unused_data, "Unexpected XZ expansion or trailing stream")
    bodies = {}
    with tarfile.open(fileobj=io.BytesIO(raw_tar), mode="r:") as source:
        for member in source:
            need(member.name in TARGETS and member.name not in bodies
                 and member.type == tarfile.REGTYPE and member.mode == 0o644
                 and member.uid == member.gid == member.mtime == 0
                 and not member.pax_headers and not member.linkname, "Unsafe archive member")
            row = index["files"][member.name]
            need(member.size == row["bytes"], "Archive member size differs")
            body = source.extractfile(member).read()
            need(len(body) == row["bytes"] and sha(body) == row["sha256"]
                 and blob(body) == row["git_blob"], "Reviewed output differs")
            bodies[member.name] = body
    need(set(bodies) == set(TARGETS), "Missing reviewed output")
    return index, bodies


def main():
    repo = Path.cwd().resolve()
    need(os.environ.get("GITHUB_ACTIONS") == "true"
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
         and os.environ.get("GITHUB_REF") == REF, "Wrong publication context")
    head = os.environ.get("GITHUB_SHA", "")
    need(re.fullmatch(r"[0-9a-f]{40}", head) and textgit("rev-parse", "HEAD") == head
         and os.environ.get("GITHUB_WORKFLOW_SHA") == head
         and os.environ.get("GITHUB_WORKFLOW_REF") == REPOSITORY + "/" + WORKFLOW + "@" + REF,
         "Checkout/workflow differs from the exact push head")
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    need(event["repository"]["full_name"] == REPOSITORY and event["ref"] == REF
         and event["after"] == head and not event.get("deleted"), "Push event differs")
    need(Path(__file__).resolve() == repo / HELPER, "Unexpected helper location")
    need(not git("status", "--porcelain", "-z", "--untracked-files=all"), "Unclean checkout")
    need(textgit("remote", "get-url", "origin") in
         ("https://github.com/" + REPOSITORY, "https://github.com/" + REPOSITORY + ".git"),
         "Unexpected publication remote")
    for ancestor in (BASE, PROOF, SEED):
        git("merge-base", "--is-ancestor", ancestor, head)
    snapshot, seed, base = tree(head), tree(SEED), tree(BASE)
    for path in set(snapshot) | set(seed):
        if snapshot.get(path) != seed.get(path):
            need(snapshot.get(path, ())[:2] == ("100644", "blob")
                 and (path in (HELPER, WORKFLOW) or path.startswith(PREFIX)),
                 "Unexpected activation change: " + path)
    checked(repo, snapshot, HELPER)
    checked(repo, snapshot, WORKFLOW)
    index, bodies = payload(repo, snapshot)
    expected = {p: ("100644", "blob", index["files"][p]["git_blob"]) for p in TARGETS}
    for path in TARGETS:
        oid = index["files"][path]["input_git_blob"]
        old = None if path == REPORT else ("100644", "blob", oid)
        need((oid is None) == (path == REPORT) and snapshot.get(path) == seed.get(path) ==
             base.get(path) == old, "Reviewed destination baseline changed: " + path)
    report = json.loads(bodies[REPORT])
    compatibility = report["compatibility"]
    need(compatibility["metadata_base_commit"] == BASE and compatibility["tested_integration"] == SEED
         and report["result"] == "target-only-proved-update-verified", "Reviewed report scope differs")
    accepted = checked(repo, snapshot, PREFIX + "contract-acceptance.json")
    need(sha(accepted) == ACCEPTANCE_SHA, "Independent acceptance record changed")
    acceptance = json.loads(accepted)
    need(acceptance["result"] == "accepted" and acceptance["source_commit"] == SEED
         and acceptance["proof_head"] == PROOF, "Accepted source identity differs")
    closure = compatibility["project_source_closure"]
    need(len(closure) == compatibility["project_source_closure_count"] == 2531
         and sha(json.dumps(closure, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode())
         == compatibility["project_source_closure_sha256"], "Reviewed source closure differs")
    hashes = {name.replace(".", "/") + ".lean": digest for name, digest in closure.items()}
    hashes.update(compatibility["controls_sha256"])
    hashes.update(report["files_before_sha256"])
    hashes[PUBLISHER] = report["publisher_sha256"]
    for key in ("acceptance", "verification", "source_review"):
        hashes[report[key]["path"]] = report[key]["sha256"]
    check_hashes(repo, snapshot, hashes)
    need(textgit("ls-remote", "--exit-code", "--refs", "origin", REF).split() == [head, REF],
         "Isolated branch advanced before publication")
    for path, body in bodies.items():
        destination = repo / path
        need(not any(p.is_symlink() for p in [destination, *destination.parents]), "Linked destination")
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(body)
    git("add", "--force", "--", *TARGETS)
    proposed = textgit("write-tree")
    result = tree(proposed)
    need({p for p in set(snapshot) | set(result) if snapshot.get(p) != result.get(p)} == set(TARGETS)
         and all(result[p] == expected[p] for p in TARGETS)
         and not git("diff", "--name-only"), "Proposed tree differs outside the exact six reviewed blobs")
    with tempfile.TemporaryDirectory(prefix="disc-preglue-transport-4b50-") as temporary:
        hooks = Path(temporary)
        git("-c", "core.hooksPath=" + temporary, "-c", "user.name=github-actions[bot]",
            "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
            "commit", "--quiet", "--no-gpg-sign", "-m", "Publish reviewed disc preglue closeness metadata (4b50)")
        published = textgit("rev-parse", "HEAD")
        need(textgit("rev-list", "--parents", "-n", "1", published).split() == [published, head]
             and textgit("rev-parse", published + "^{tree}") == proposed, "Unexpected publication commit")
        hook = hooks / "pre-push"
        hook.write_text("#!/usr/bin/env python3\nimport sys\nrows=[line.split() for line in sys.stdin if line.strip()]\n"
                        f"ok=(len(rows)==1 and len(rows[0])==4 and rows[0][1]=={published!r}"
                        f" and rows[0][2]=={REF!r} and rows[0][3]=={head!r})\nsys.exit(0 if ok else 1)\n")
        hook.chmod(0o755)
        git("-c", "core.hooksPath=" + temporary, "-c", "push.followTags=false", "push",
            "--porcelain", "--no-follow-tags", "origin", published + ":" + REF)
    print(json.dumps({"result": "transported-exact-reviewed-blobs", "previous_head": head,
                      "commit": published, "tree": proposed, "branch": BRANCH,
                      "index_sha256": INDEX_SHA, "destinations": list(TARGETS), "transport_only": True}))


if __name__ == "__main__":
    main()
