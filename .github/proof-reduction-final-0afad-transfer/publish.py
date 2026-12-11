#!/usr/bin/env python3
"""Publish a reviewed-tree transport anchor on one branch; no proof acceptance."""

from __future__ import annotations

import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/proof-reduction-final-20261211-0afad"
REF = "refs/heads/" + BRANCH
BASELINE = "87902d293203e075fdf8d377aa7db3c0acc51da7"
BUNDLE_REF = "refs/heads/reviewed-proof-reduction-final-0afad"
LOCAL_REF = "refs/transfer/reviewed-proof-reduction-final-0afad"
PREFIX = ".github/proof-reduction-final-0afad-transfer"
MANIFEST_PATH = PREFIX + "/manifest.json"
PUBLISHER_PATH = PREFIX + "/publish.py"
WORKFLOW_PATH = ".github/workflows/publish-proof-reduction-final-0afad.yml"
SCHEMA = "proof-reduction-final-0afad-bundle-v1"
MAX_PART_CHARS = 180000
MAX_MANIFEST_BYTES = 180000
MAX_BUNDLE_BYTES = 128 * 1024 * 1024
MAX_PARTS = 1000
CANONICAL_URLS = {
    "https://github.com/" + REPOSITORY,
    "https://github.com/" + REPOSITORY + ".git",
}
PROTECTED = {
    "blueprint/build.py", "blueprint/template.html",
    "blueprint/route_layout.py", "blueprint/geometry.py",
}
OLD_EVIDENCE = "blueprint/evidence/proof-reduction-0afad"


class Rejected(RuntimeError):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise Rejected(message)


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def oid(value: str, label: str) -> str:
    require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value) is not None,
            "Invalid or unfilled " + label)
    return value


def digest(value: str, label: str) -> str:
    require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None,
            "Invalid or unfilled " + label)
    return value


def git(repo: Path, *args: str, data: bytes | None = None,
        configs: tuple[str, ...] = (), index_file: Path | None = None) -> bytes:
    environment = os.environ.copy()
    # Keep checkout's ordinary persisted authentication. Never inspect or print it.
    for key in list(environment):
        if key.startswith("GIT_TRACE") or key in {
            "GIT_CURL_VERBOSE", "GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR",
            "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES",
            "GIT_INDEX_FILE", "GIT_CONFIG_PARAMETERS", "GIT_CONFIG_COUNT",
        }:
            environment.pop(key, None)
    environment.update(GIT_TERMINAL_PROMPT="0", GIT_NO_REPLACE_OBJECTS="1")
    if index_file is not None:
        environment["GIT_INDEX_FILE"] = str(index_file)
    command = ["git", "-c", "core.hooksPath=/dev/null",
               "-c", "http.followRedirects=false"]
    for config in configs:
        command.extend(["-c", config])
    result = subprocess.run(command + list(args), cwd=repo, env=environment,
                            input=data, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=600)
    # In particular, do not echo credential configuration or transport diagnostics.
    require(result.returncode == 0, "Git operation failed: " + (args[0] if args else "unknown"))
    return result.stdout


def json_without_duplicates(raw: bytes) -> dict:
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate manifest key")
            result[key] = value
        return result
    result = json.loads(raw.decode("utf-8"), object_pairs_hook=pairs)
    require(type(result) is dict, "Manifest is not an object")
    return result


def read_blob(repo: Path, commit: str, path: str) -> bytes:
    entries = git(repo, "ls-tree", "-z", commit, "--", path).split(b"\0")
    require(len(entries) == 2 and entries[1] == b"", "Missing or ambiguous transfer file")
    info, name = entries[0].split(b"\t", 1)
    mode, kind, object_id = info.split()
    require(name == path.encode() and mode == b"100644" and kind == b"blob",
            "Transfer file is not the expected regular Git blob")
    return git(repo, "cat-file", "blob", object_id.decode())


def validate_manifest(raw: bytes, *, expected_manifest: str, expected_commit: str,
                      expected_tree: str, expected_publisher: str) -> dict:
    require(len(raw) <= MAX_MANIFEST_BYTES, "Manifest exceeds transfer bound")
    require(sha256(raw) == digest(expected_manifest, "manifest SHA256"), "Manifest hash mismatch")
    value = json_without_duplicates(raw)
    require(set(value) == {
        "schema", "repository", "target_ref", "baseline_commit", "candidate_commit",
        "candidate_tree", "bundle_ref", "bundle_bytes", "bundle_sha256",
        "base64_chars", "publisher_sha256", "parts",
    }, "Unexpected manifest schema")
    require(value["schema"] == SCHEMA and value["repository"] == REPOSITORY
            and value["target_ref"] == REF and value["baseline_commit"] == BASELINE,
            "Manifest changes the fixed publication scope")
    require(value["candidate_commit"] == oid(expected_commit, "reviewed candidate commit")
            and value["candidate_tree"] == oid(expected_tree, "reviewed tree")
            and value["bundle_ref"] == BUNDLE_REF,
            "Manifest differs from the independently pinned candidate")
    require(value["publisher_sha256"] == digest(expected_publisher, "publisher SHA256"),
            "Manifest changes the publisher")
    digest(value["bundle_sha256"], "bundle SHA256")
    require(type(value["bundle_bytes"]) is int and 0 < value["bundle_bytes"] <= MAX_BUNDLE_BYTES,
            "Bundle size outside the permitted bound")
    parts = value["parts"]
    require(type(parts) is list and 0 < len(parts) <= MAX_PARTS, "Invalid part count")
    total = 0
    for index, part in enumerate(parts):
        require(type(part) is dict and set(part) == {"name", "chars", "sha256"},
                "Invalid part schema")
        require(part["name"] == f"part-{index:06d}.b64", "Noncanonical part path or order")
        require(type(part["chars"]) is int and 0 < part["chars"] <= MAX_PART_CHARS
                and part["chars"] % 4 == 0, "Invalid encoded part length")
        if index + 1 < len(parts):
            require(part["chars"] == MAX_PART_CHARS, "Short nonfinal part")
        digest(part["sha256"], "part SHA256")
        total += part["chars"]
    require(type(value["base64_chars"]) is int and value["base64_chars"] == total
            and total == 4 * ((value["bundle_bytes"] + 2) // 3),
            "Inconsistent encoded bundle length")
    return value


def reconstruct_bundle(value: dict, read_part, output: Path) -> None:
    hasher = hashlib.sha256()
    length = 0
    with output.open("xb") as stream:
        for index, part in enumerate(value["parts"]):
            raw = read_part(part["name"])
            require(len(raw) == part["chars"] and sha256(raw) == part["sha256"],
                    "Encoded part hash or size mismatch")
            if index + 1 < len(value["parts"]):
                require(b"=" not in raw, "Premature base64 padding")
            decoded = base64.b64decode(raw, validate=True)
            require(base64.b64encode(decoded) == raw, "Noncanonical base64 part")
            length += len(decoded)
            require(length <= value["bundle_bytes"], "Decoded bundle exceeds its bound")
            hasher.update(decoded)
            stream.write(decoded)
    require(length == value["bundle_bytes"] and hasher.hexdigest() == value["bundle_sha256"],
            "Decoded bundle hash or size mismatch")


def changed_paths(repo: Path, before: str, after: str) -> list[str]:
    raw = git(repo, "diff", "--no-ext-diff", "--no-renames", "--name-only", "-z", before, after)
    return [path.decode("utf-8") for path in raw.split(b"\0") if path]


def require_sole_parent(repo: Path, commit: str, parent: str) -> None:
    header = git(repo, "cat-file", "commit", commit).split(b"\n\n", 1)[0].splitlines()
    require([line for line in header if line.startswith(b"parent ")]
            == [("parent " + parent).encode()], "Commit is not a single direct child of the fixed baseline")


def validate_bundle_header(bundle: Path, candidate: str) -> None:
    with bundle.open("rb") as stream:
        require(stream.readline(100) == b"# v2 git bundle\n", "Bundle is not the fixed v2 format")
        prerequisites = []
        heads = []
        total = 0
        while True:
            line = stream.readline(4097)
            total += len(line)
            require(line and len(line) <= 4096 and total <= 16384, "Invalid bundle header")
            if line == b"\n":
                break
            if line.startswith(b"-"):
                prerequisites.append(line[1:].split(b" ", 1)[0].rstrip(b"\n").decode("ascii"))
            else:
                heads.append(line.rstrip(b"\n").decode("ascii"))
    require(prerequisites == [BASELINE] and heads == [candidate + " " + BUNDLE_REF],
            "Bundle needs more than the exact baseline or advertises another head")


def validate_candidate_scope(repo: Path, baseline: str, candidate: str,
                             expected_tree: str) -> list[str]:
    require_sole_parent(repo, candidate, baseline)
    git(repo, "merge-base", "--is-ancestor", baseline, candidate)
    require(git(repo, "rev-parse", candidate + "^{tree}").decode().strip() == expected_tree,
            "Candidate does not have the literal reviewed tree")
    paths = changed_paths(repo, baseline, candidate)
    require(paths, "Candidate has no reviewed changes")
    for path in paths:
        require(path.startswith("blueprint/") or path.startswith("paper/v2_simplified_main/"),
                "Candidate changes a path outside the allowed proof/report scope")
        require(path not in PROTECTED and path != OLD_EVIDENCE
                and not path.startswith(OLD_EVIDENCE + "/"),
                "Candidate changes a protected validator or old evidence")
        # All existing top-level blueprint implementation modules stay unchanged.
        require(not (path.startswith("blueprint/") and path.count("/") == 1
                     and path.endswith(".py")), "Candidate changes blueprint implementation code")
    require(not git(repo, "ls-tree", "-r", "-z", candidate, "--", PREFIX, WORKFLOW_PATH),
            "Transfer files or temporary workflow occur in the reviewed tree")
    return paths


def validate_bootstrap(repo: Path, bootstrap: str, value: dict) -> None:
    require_sole_parent(repo, bootstrap, BASELINE)
    git(repo, "merge-base", "--is-ancestor", BASELINE, bootstrap)
    expected = {WORKFLOW_PATH, MANIFEST_PATH, PUBLISHER_PATH}
    expected.update(PREFIX + "/" + part["name"] for part in value["parts"])
    raw = git(repo, "diff", "--no-ext-diff", "--no-renames", "--name-status", "-z", BASELINE, bootstrap)
    fields = raw.split(b"\0")
    require(fields[-1] == b"" and len(fields) % 2 == 1, "Invalid bootstrap delta")
    actual = set()
    for status, path in zip(fields[:-1:2], fields[1:-1:2]):
        require(status == b"A", "Bootstrap overwrites an existing file")
        actual.add(path.decode("utf-8"))
    require(actual == expected, "Bootstrap contains more than the exact temporary transfer files")
    for path in expected:
        read_blob(repo, bootstrap, path)  # Reject symlinks, submodules and executable files.


def install_push_guard(directory: Path, *, bootstrap: str, published: str,
                       remote_url: str, marker: Path) -> Path:
    """Check the advertised old OID inside this ordinary push, without --force."""
    directory.mkdir()
    hook = directory / "pre-push"
    expected = {"bootstrap": bootstrap, "published": published, "ref": REF,
                "url": remote_url, "marker": str(marker)}
    source = """#!/usr/bin/env python3
import json
from pathlib import Path
import sys
EXPECTED = __EXPECTED__
def reject():
    print('Rejected publication: remote advertisement or update scope changed', file=sys.stderr)
    raise SystemExit(1)
if sys.argv[1:] != ['origin', EXPECTED['url']]:
    reject()
raw = sys.stdin.buffer.read(8193)
lines = raw.splitlines()
if len(raw) > 8192 or len(lines) != 1:
    reject()
fields = lines[0].decode('ascii').split()
if (len(fields) != 4 or fields[0] != EXPECTED['published']
    or fields[1] != EXPECTED['published'] or fields[2] != EXPECTED['ref']
    or fields[3] != EXPECTED['bootstrap']):
    reject()
with Path(EXPECTED['marker']).open('x') as out:
    json.dump({'advertised_old': fields[3], 'new': fields[1], 'ref': fields[2]}, out, sort_keys=True)
""".replace("__EXPECTED__", repr(expected))
    hook.write_text(source)
    hook.chmod(0o700)
    return hook


def assert_remote_head(repo: Path, expected: str) -> None:
    require(git(repo, "ls-remote", "--heads", "origin", REF)
            == (expected + "\t" + REF + "\n").encode(),
            "Owned branch no longer has the expected head")


def build_anchor_tree(repo: Path, bootstrap: str, candidate_tree: str, index_file: Path) -> str:
    """Keep the identical temporary workflow so the token changes no workflow path."""
    require(not index_file.exists(), "Anchor index already exists")
    workflow_blob = git(repo, "rev-parse", bootstrap + ":" + WORKFLOW_PATH).decode().strip()
    oid(workflow_blob, "bootstrap workflow blob")
    read_blob(repo, bootstrap, WORKFLOW_PATH)
    require(not git(repo, "ls-tree", "-r", "-z", candidate_tree, "--", WORKFLOW_PATH),
            "Reviewed candidate already contains the temporary workflow")
    git(repo, "read-tree", candidate_tree, index_file=index_file)
    git(repo, "update-index", "--add", "--cacheinfo",
        "100644," + workflow_blob + "," + WORKFLOW_PATH, index_file=index_file)
    anchor_tree = git(repo, "write-tree", index_file=index_file).decode().strip()
    oid(anchor_tree, "transport anchor tree")
    require(git(repo, "diff", "--no-ext-diff", "--no-renames", "--name-status", "-z",
                candidate_tree, anchor_tree) == b"A\0" + WORKFLOW_PATH.encode() + b"\0",
            "Anchor is not exactly the reviewed tree plus one workflow")
    require(git(repo, "rev-parse", anchor_tree + ":" + WORKFLOW_PATH).decode().strip() == workflow_blob,
            "Anchor workflow blob differs from bootstrap")
    require(not git(repo, "diff", "--no-ext-diff", "--no-renames", "--name-only", "-z",
                    bootstrap, anchor_tree, "--", ".github/workflows"),
            "Token publication would change a workflow path")
    require(not git(repo, "ls-tree", "-r", "-z", anchor_tree, "--", PREFIX),
            "Transfer payload remains in anchor tree")
    return anchor_tree


def main() -> None:
    require(os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_REF") == REF
            and os.environ.get("GITHUB_EVENT_NAME") == "push",
            "Publisher may run only for the exact isolated branch push")
    bootstrap = oid(os.environ.get("GITHUB_SHA", ""), "immutable bootstrap event SHA")
    expected_commit = oid(os.environ.get("REVIEWED_CANDIDATE_COMMIT", ""), "reviewed commit")
    expected_tree = oid(os.environ.get("REVIEWED_TREE", ""), "reviewed tree")
    expected_manifest = digest(os.environ.get("MANIFEST_SHA256", ""), "manifest SHA256")
    expected_publisher = digest(os.environ.get("PUBLISHER_SHA256", ""), "publisher SHA256")
    repo = Path.cwd().resolve()
    require(repo == Path(os.environ["GITHUB_WORKSPACE"]).resolve(), "Unexpected checkout directory")
    require(git(repo, "rev-parse", "HEAD").decode().strip() == bootstrap,
            "Checkout is not the immutable bootstrap commit")
    require(sha256(Path(__file__).read_bytes()) == expected_publisher,
            "Running publisher differs from the reviewed bytes")
    require(sha256(read_blob(repo, bootstrap, PUBLISHER_PATH)) == expected_publisher,
            "Bootstrap publisher source differs")
    urls = git(repo, "remote", "get-url", "--push", "--all", "origin").decode().splitlines()
    require(len(urls) == 1 and urls[0] in CANONICAL_URLS, "Unexpected publication remote")
    remote_url = urls[0]
    raw = read_blob(repo, bootstrap, MANIFEST_PATH)
    value = validate_manifest(raw, expected_manifest=expected_manifest,
                              expected_commit=expected_commit, expected_tree=expected_tree,
                              expected_publisher=expected_publisher)
    validate_bootstrap(repo, bootstrap, value)

    with tempfile.TemporaryDirectory(prefix="publish-proof-reduction-0afad-",
                                     dir=os.environ.get("RUNNER_TEMP")) as temporary:
        stage = Path(temporary)
        bundle = stage / "reviewed.bundle"
        reconstruct_bundle(value, lambda name: read_blob(repo, bootstrap, PREFIX + "/" + name), bundle)
        validate_bundle_header(bundle, expected_commit)
        git(repo, "bundle", "verify", str(bundle))
        require(git(repo, "bundle", "list-heads", str(bundle))
                == (expected_commit + " " + BUNDLE_REF + "\n").encode(),
                "Bundle advertises an unexpected commit or reference")
        git(repo, "fetch", "--no-tags", "--no-write-fetch-head", "--no-recurse-submodules",
            str(bundle), BUNDLE_REF + ":" + LOCAL_REF,
            configs=("protocol.file.allow=always",))
        require(git(repo, "rev-parse", LOCAL_REF).decode().strip() == expected_commit,
                "Fetched candidate differs from the reviewed commit")
        paths = validate_candidate_scope(repo, BASELINE, expected_commit, expected_tree)
        assert_remote_head(repo, bootstrap)
        anchor_tree = build_anchor_tree(repo, bootstrap, expected_tree, stage / "anchor.index")

        message = ("Publish transport anchor for reviewed proof reduction\n\n"
                   f"Reviewed candidate: {expected_commit}\n"
                   f"Reviewed tree: {expected_tree}\n"
                   f"Transport anchor tree: {anchor_tree}\n"
                   f"Baseline: {BASELINE}\n"
                   f"Transfer manifest SHA256: {expected_manifest}\n"
                   "Transport only; retain the identical workflow for separate exact-tree cleanup.\n"
                   "No new Lean acceptance claim.\n")
        published = git(repo, "commit-tree", anchor_tree, "-p", bootstrap,
                        data=message.encode(), configs=(
                            "user.name=github-actions[bot]",
                            "user.email=41898282+github-actions[bot]@users.noreply.github.com",
                            "commit.gpgsign=false",
                        )).decode().strip()
        oid(published, "publication commit")
        header = git(repo, "cat-file", "commit", published).split(b"\n\n", 1)[0].splitlines()
        require([line for line in header if line.startswith(b"tree ")]
                == [("tree " + anchor_tree).encode()]
                and [line for line in header if line.startswith(b"parent ")]
                == [("parent " + bootstrap).encode()],
                "Publication commit does not have the exact anchor tree and sole bootstrap parent")
        git(repo, "merge-base", "--is-ancestor", bootstrap, published)

        marker = stage / "advertisement-checked.json"
        hooks = stage / "hooks"
        install_push_guard(hooks, bootstrap=bootstrap, published=published,
                           remote_url=remote_url, marker=marker)
        git(repo, "push", "--porcelain", "--no-follow-tags", "--recurse-submodules=no",
            "origin", published + ":" + REF, configs=(
                "core.hooksPath=" + str(hooks), "remote.origin.mirror=false",
                "push.followTags=false", "push.recurseSubmodules=no",
            ))
        require(marker.is_file(), "The exact-advertisement pre-push guard did not run")
        assert_remote_head(repo, published)
        receipt = {
            "scope": "reviewed-tree-transport-anchor-only", "repository": REPOSITORY,
            "target_ref": REF, "bootstrap": bootstrap, "baseline": BASELINE,
            "reviewed_candidate": expected_commit, "reviewed_candidate_tree": expected_tree,
            "transport_anchor_tree": anchor_tree,
            "manifest_sha256": expected_manifest, "bundle_sha256": value["bundle_sha256"],
            "transport_anchor_commit": published, "changed_candidate_paths": len(paths),
            "workflow_pending_connector_cleanup": WORKFLOW_PATH,
            "force_used": False, "main_updated": False,
        }
        print(json.dumps(receipt, sort_keys=True))
        summary = os.environ.get("GITHUB_STEP_SUMMARY")
        if summary:
            with Path(summary).open("a") as out:
                out.write("## Published the reviewed transport anchor\n\n")
                out.write(f"Branch: `{BRANCH}`\n\nCommit: `{published}`\n\n")
                out.write(f"Reviewed candidate tree: `{expected_tree}`\n\n")
                out.write(f"Transport anchor tree: `{anchor_tree}`\n\n")
                out.write("Ordinary fast-forward publication from the exact bootstrap. "
                          "Payload files are absent; the identical bootstrap workflow remains "
                          "for separate connector cleanup to the reviewed candidate tree. "
                          "No new Lean acceptance claim; main was not updated.\n")


if __name__ == "__main__":
    try:
        main()
    except (Rejected, ValueError, OSError, subprocess.TimeoutExpired) as error:
        # The exception text never includes subprocess output or authentication.
        print("Publisher rejected or failed: " + str(error), file=sys.stderr)
        raise SystemExit(1)
