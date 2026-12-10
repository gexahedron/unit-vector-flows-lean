#!/usr/bin/env python3
"""Assemble or publish one hash-sealed arc metadata tree; never run Lean."""
import argparse
import base64
import datetime as dt
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

REPO = "gexahedron/unit-vector-flows-lean"
TOOLS_BRANCH = "codex/compact-path-arcs-metadata-publisher-e964"
TARGET_BRANCH = "codex/compact-path-arcs-metadata-e964"
PREFIX = "tools/publication/compact-path-arcs-e964/"
WORKFLOW = ".github/workflows/compact-path-arcs-metadata-publisher-e964.yml"
BASE = "95d1e5e249c084461e946c0e86252306ee8b9422"
EVIDENCE = "ed18074cd2e3a05989641c40ef531eb3f5d6cae3"
INDEX = "blueprint/index.html"
CORE = {
    "README.md", "blueprint/README.md", "blueprint/milestones.json",
    "blueprint/atomic/catalogue.json", "blueprint/evidence/complete-source-audit.json",
    "blueprint/math-references.json", INDEX, "blueprint/dependency_graph.svg",
}
OWNED = ("blueprint/evidence/compact-path-arcs-e964/",
         "docs/validation/compact-path-arcs-e964/")
EVIDENCE_SOURCE_MAP = {
    "blueprint/evidence/compact-path-arcs-e964/verification.json":
        "docs/validation/compact-path-arcs-e964/local-standard-1796901497855466864/verification.json",
}
PINNED = {
    "compact-path-arcs-accepted-update.json": "0906ea1d5c6b58d684c2414f86004eac8477157bf392457b904ad28e150d36a9",
    "compact-path-arcs-metadata-assembly-spec.json": "f6f4088d0d1f2a8ffac3f432e2cea8ad764e59f679acc05dab08e1810c04d26f",
    "update-compact-path-arcs-metadata.py": "1f0a45079d4dca8392c501aea385bada63d46007a48ff057ed49aa89928cec0a",
    "prepare-compact-path-arcs-ancillary.py": "d7db8a49ab6d38700d1e2c2d8e1a3979ce9eeba931ba70ba427743ce151417d9",
    "review-compact-path-arcs-integration.py": "47ae77cfd5ff1bdea057a47aa1206438e43ce5bbac137286cc1007f37ef0820b",
}
BUILDER_SHA = "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3"


def need(value, message):
    if not value:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def record(raw):
    return {"bytes": len(raw), "sha256": sha(raw), "git_blob": blob(raw)}


def safe_path(root, name):
    part = PurePosixPath(name)
    need(isinstance(name, str) and name and not part.is_absolute()
         and all(p not in ("", ".", "..", ".git") for p in name.split("/"))
         and "\n" not in name and "\r" not in name and "\\" not in name,
         "Invalid repository-relative path")
    path = root / name
    need(path.resolve().is_relative_to(root), "Path leaves its checkout")
    for parent in (path, *path.parents):
        if parent == root:
            break
        need(not parent.is_symlink(), "Symlink in reviewed path: " + name)
    return path


def run(command, cwd, *, data=None, env=None):
    result = subprocess.run(command, cwd=cwd, input=data, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, env=env, check=False)
    need(result.returncode == 0, "Operation failed: " + Path(command[0]).name
         + " " + (command[1] if len(command) > 1 else ""))
    return result.stdout


def git(root, *args, data=None, env=None):
    return run(["git", "--no-optional-locks", *args], root, data=data, env=env)


def textgit(root, *args):
    return git(root, *args).decode().strip()


def normalized_index(raw):
    text = raw.decode("utf-8")
    marker = "const data = "
    need(text.count(marker) == 1, "Expected one embedded data block")
    start = text.index(marker) + len(marker)
    data, length = json.JSONDecoder().raw_decode(text[start:])
    canonical = json.dumps(data, ensure_ascii=False).replace("<", "\\u003c")
    need(text[start:start + length] == canonical, "Noncanonical rendered JSON bytes")
    stamp = data["meta"]["generated"]
    parsed = dt.datetime.fromisoformat(stamp)
    need(parsed.tzinfo is not None and parsed.utcoffset() == dt.timedelta(0),
         "Builder timestamp must be timezone-aware UTC")
    data["meta"]["generated"] = "NORMALIZED_GENERATED_TIMESTAMP"
    normalized = json.dumps(data, ensure_ascii=False).replace("<", "\\u003c")
    return (text[:start] + normalized + text[start + length:]).encode(), parsed, stamp


def changed_paths(root):
    tracked = git(root, "diff", "--name-only", "--no-renames", "-z", BASE, "--")
    untracked = git(root, "ls-files", "--others", "--exclude-standard", "-z")
    # This repository ignores new validation evidence. Inventory it explicitly
    # only in the two already approved ownership prefixes; never alter ignores.
    ignored_owned = git(root, "ls-files", "--others", "--ignored", "--exclude-standard",
                        "-z", "--", *OWNED)
    return set(x.decode() for x in (tracked + untracked + ignored_owned).split(b"\0") if x)


def allowed(name):
    return name in CORE or name.startswith(OWNED)


def verify_outputs(root, request):
    expected = request["expected_files"]
    need(changed_paths(root) == set(expected), "Complete changed-path inventory differs")
    actual = {}
    for name, row in expected.items():
        need(allowed(name), "Nonpublication destination: " + name)
        path = safe_path(root, name)
        need(path.is_file() and not path.stat().st_mode & 0o111,
             "Publication destination must be a nonexecutable regular file")
        raw = path.read_bytes()
        checked = normalized_index(raw)[0] if name == INDEX else raw
        need(record(checked) == row, "Expected final bytes differ: " + name)
        actual[name] = record(raw)
    return actual


def checked_inputs(home, tools, request):
    rows = request["input_files"]
    need(set(PINNED) <= set(rows), "Missing fixed reviewed inputs")
    for name, row in rows.items():
        raw = safe_path(home / "inputs", name).read_bytes()
        need(record(raw) == row, "Sealed publisher input differs: " + name)
        need(textgit(tools, "rev-parse", "HEAD:" + PREFIX + "inputs/" + name)
             == row["git_blob"], "Input differs from immutable tools commit")
    for name, digest in PINNED.items():
        need(rows[name]["sha256"] == digest, "Reviewed fixed input identity differs")
    need(record(Path(__file__).read_bytes()) == request["publisher"],
         "Publisher source differs from sealed source")


def environment_guard(tools, request):
    need(os.environ.get("GITHUB_ACTIONS") == "true"
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_REPOSITORY") == REPO
         and os.environ.get("GITHUB_REF") == "refs/heads/" + TOOLS_BRANCH,
         "Wrong repository, event or tools branch")
    event_head = os.environ.get("GITHUB_SHA", "")
    need(re.fullmatch(r"[0-9a-f]{40}", event_head)
         and os.environ.get("GITHUB_WORKFLOW_SHA") == event_head
         and os.environ.get("GITHUB_WORKFLOW_REF") == REPO + "/" + WORKFLOW
             + "@refs/heads/" + TOOLS_BRANCH, "Wrong workflow identity")
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    need(event["repository"]["full_name"] == REPO and event["ref"] == "refs/heads/" + TOOLS_BRANCH
         and event["after"] == event_head and not event.get("deleted"), "Push payload differs")
    pinned_tools = os.environ.get("ARC_TOOLS_COMMIT", "")
    need(re.fullmatch(r"[0-9a-f]{40}", pinned_tools)
         and textgit(tools, "rev-parse", "HEAD") == pinned_tools,
         "Tools checkout differs from reviewed immutable payload commit")
    need(request["base_commit"] == BASE and request["evidence_commit"] == EVIDENCE
         and request["target_branch"] == TARGET_BRANCH,
         "Request source/evidence/publication scope differs")
    return pinned_tools


def execute(home, root, state, filename, arguments, label):
    env = {k: v for k, v in os.environ.items()
           if k not in ("GH_TOKEN", "GITHUB_TOKEN", "GH_ENTERPRISE_TOKEN", "GITHUB_ENTERPRISE_TOKEN")}
    command = [sys.executable, "-B", str(home / "inputs" / filename), *map(str, arguments)]
    result = subprocess.run(command, cwd=root, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, check=False)
    (state / (label + ".stdout")).write_bytes(result.stdout)
    (state / (label + ".stderr")).write_bytes(result.stderr)
    need(result.returncode == 0, "Reviewed operation failed: " + label)


def prepare(home, root, state, request, tools_head):
    need(not state.exists(), "Preparation state already exists; use a fresh run")
    need(not git(root, "status", "--porcelain", "-z", "--untracked-files=all"),
         "Candidate checkout is not clean")
    state.mkdir(parents=True)
    encoded = (home / "inputs/checkout-paths.txt.gz.b64").read_bytes()
    packed = base64.b64decode(encoded.strip(), validate=True)
    need(len(packed) <= 131072, "Sparse inventory exceeds its reviewed bound")
    import io
    with gzip.GzipFile(fileobj=io.BytesIO(packed)) as stream:
        raw_paths = stream.read(1024 * 1024 + 1)
        need(len(raw_paths) <= 1024 * 1024 and not stream.read(1), "Sparse inventory expansion exceeds bound")
    paths = raw_paths.decode().splitlines()
    need(paths == sorted(set(paths)) and len(paths) < 10000, "Sparse inventory is not unique/sorted")
    for name in paths:
        safe_path(root, name)
        need(not any(c in name for c in "*?[!]"), "Sparse entries must be literal paths")
    git(root, "sparse-checkout", "set", "--no-cone", "--stdin",
        data="".join("/" + p + "\n" for p in paths).encode())
    git(root, "fetch", "--no-tags", "--depth=1", "--filter=blob:none", "origin", EVIDENCE)
    for name, row in request["evidence_overlays"].items():
        need(name.startswith(OWNED), "Evidence overlay is outside the owned scope")
        source = row["source_path"]
        need(source == EVIDENCE_SOURCE_MAP.get(name, name) and source.startswith(OWNED),
             "Evidence source is not the exact permitted owned path")
        raw = git(root, "show", EVIDENCE + ":" + source)
        need(record(raw) == {key: value for key, value in row.items() if key != "source_path"},
             "Pinned evidence overlay bytes differ: " + name)
        dest = safe_path(root, name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
    for name, input_name in request["small_overlays"].items():
        need(name.startswith(OWNED), "Small overlay is outside owned scope")
        raw = safe_path(home / "inputs", input_name).read_bytes()
        need(len(raw) <= 65536, "Small overlay exceeds bounded connector payload")
        dest = safe_path(root, name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
    ancillary = state / "ancillary"
    execute(home, root, state, "prepare-compact-path-arcs-ancillary.py",
            ["--repo", root, "--base", BASE, "--inputs", home / "inputs", "--out", ancillary], "ancillary")
    for row in json.loads((ancillary / "manifest.json").read_text())["files"]:
        name = row["path"]
        need(allowed(name), "Ancillary destination is outside publication scope")
        raw = safe_path(ancillary / "files", name).read_bytes()
        need(sha(raw) == row["after_sha256"], "Ancillary staging bytes differ")
        dest = safe_path(root, name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
    payload = home / "inputs/compact-path-arcs-accepted-update.json"
    execute(home, root, state, "update-compact-path-arcs-metadata.py", [root, payload], "publisher-dry-run")
    execute(home, root, state, "update-compact-path-arcs-metadata.py", [root, payload, "--apply"], "publisher-apply")
    need(sha((root / "blueprint/build.py").read_bytes()) == BUILDER_SHA, "Unchanged builder hash differs")
    started = dt.datetime.now(dt.timezone.utc)
    result = subprocess.run([sys.executable, "-B", "blueprint/build.py"], cwd=root,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    ended = dt.datetime.now(dt.timezone.utc)
    (state / "builder.stdout").write_bytes(result.stdout)
    (state / "builder.stderr").write_bytes(result.stderr)
    need(result.returncode == 0, "Unchanged blueprint builder failed")
    _, generated, stamp = normalized_index((root / INDEX).read_bytes())
    need(started.replace(microsecond=0) <= generated <= ended, "Timestamp is outside this builder run")
    execute(home, root, state, "review-compact-path-arcs-integration.py",
            ["--repo", root, "--base", BASE, "--accepted-update", payload,
             "--output", state / "independent-comparison.json"], "independent-comparison")
    review = json.loads((state / "independent-comparison.json").read_text())
    need(review["status"] == "verified" and review["baseline_commit"] == BASE,
         "Independent comparison did not accept the exact base")
    actual = verify_outputs(root, request)
    receipt = {"status": "prepared-and-verified-not-pushed", "base": BASE,
               "tools_commit": tools_head, "request_sha256": os.environ["ARC_REQUEST_SHA256"],
               "generated": stamp, "builder_started": started.isoformat(), "builder_ended": ended.isoformat(),
               "files": actual, "independent_comparison": record((state / "independent-comparison.json").read_bytes())}
    (state / "prepared.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))


def publish(root, state, request, tools_head):
    prepared = json.loads((state / "prepared.json").read_text())
    need(prepared["base"] == BASE and prepared["tools_commit"] == tools_head
         and prepared["request_sha256"] == os.environ["ARC_REQUEST_SHA256"],
         "Preparation identity differs")
    actual = verify_outputs(root, request)
    need(actual == prepared["files"], "Candidate changed after independent comparison")
    need(record((state / "independent-comparison.json").read_bytes()) == prepared["independent_comparison"],
         "Independent comparison receipt changed")
    git(root, "add", "--force", "--", *sorted(actual))
    tree = textgit(root, "write-tree")
    changes = git(root, "diff", "--name-status", "--no-renames", "-z", BASE, tree, "--").split(b"\0")
    need(changes[-1] == b"" and len(changes) % 2 == 1
         and {changes[i + 1].decode() for i in range(0, len(changes) - 1, 2)} == set(actual)
         and all(changes[i] in (b"A", b"M") for i in range(0, len(changes) - 1, 2)),
         "Proposed Git tree contains extra changes/deletions")
    for name, row in actual.items():
        entry = git(root, "ls-tree", "-z", tree, "--", name).split(b"\t")[0].decode().split()
        need(entry == ["100644", "blob", row["git_blob"]], "Proposed Git entry differs")
    hooks = state / "hooks"
    hooks.mkdir()
    git(root, "-c", "core.hooksPath=" + str(hooks), "-c", "user.name=github-actions[bot]",
        "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
        "commit", "--quiet", "--no-gpg-sign", "-m", "Formalize compact-path arc blueprint action (e964)")
    commit = textgit(root, "rev-parse", "HEAD")
    need(textgit(root, "rev-list", "--parents", "-n", "1", commit).split() == [commit, BASE]
         and textgit(root, "rev-parse", commit + "^{tree}") == tree, "Unexpected publication commit")
    ref = "refs/heads/" + TARGET_BRANCH
    hook = hooks / "pre-push"
    hook.write_text("#!/usr/bin/env python3\nimport sys\nrows=[x.split() for x in sys.stdin if x.strip()]\n"
                    f"ok=(len(rows)==1 and rows[0][1:]==[{commit!r},{ref!r},{'0' * 40!r}])\n"
                    "sys.exit(0 if ok else 1)\n")
    hook.chmod(0o755)
    token = os.environ.get("GITHUB_TOKEN", "")
    need(token, "Standard workflow token is required only for the final normal push")
    need(textgit(root, "remote", "get-url", "--push", "origin") in
         ("https://github.com/" + REPO, "https://github.com/" + REPO + ".git"), "Unexpected push destination")
    # Supply the explicit workflow token to Git only in memory. Never print,
    # persist, discover or extract authentication from another configuration.
    env = dict(os.environ, GIT_CONFIG_COUNT="2", GIT_CONFIG_KEY_0="http.https://github.com/.extraheader",
               GIT_CONFIG_VALUE_0="AUTHORIZATION: basic " + base64.b64encode(("x-access-token:" + token).encode()).decode(),
               GIT_CONFIG_KEY_1="credential.helper", GIT_CONFIG_VALUE_1="")
    git(root, "-c", "core.hooksPath=" + str(hooks), "-c", "push.followTags=false",
        "push", "--porcelain", "--no-follow-tags", "origin", commit + ":" + ref, env=env)
    receipt = {"status": "published-new-metadata-branch", "commit": commit, "parent": BASE, "tree": tree,
               "branch": TARGET_BRANCH, "files": actual, "request_sha256": os.environ["ARC_REQUEST_SHA256"],
               "normal_push_only": True, "required_advertised_old_id": "0" * 40,
               "source_and_workflows_unchanged": True, "new_Lean_build_or_acceptance_claim": False}
    (state / "publication.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as summary:
        summary.write(f"Published `{commit}` to `{TARGET_BRANCH}` from reviewed base `{BASE}`.\n\n"
                      "Exact metadata bytes passed comparison; only the actual builder UTC timestamp varies. "
                      "No Lean source, controller or workflow was changed. Root review is required before merge.\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("prepare", "publish"))
    parser.add_argument("--tools", required=True, type=Path)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--state", required=True, type=Path)
    args = parser.parse_args()
    tools, root, state = args.tools.resolve(), args.repo.resolve(), args.state.resolve()
    home = tools / PREFIX
    need(not tools.is_relative_to(root) and not state.is_relative_to(root)
         and Path(__file__).resolve() == home / "publish.py", "Publisher must remain outside candidate tree")
    raw = (home / "request.json").read_bytes()
    need(sha(raw) == os.environ.get("ARC_REQUEST_SHA256"), "Reviewed sealed request hash differs")
    request = json.loads(raw)
    need(request["schema"] == "compact-path-arcs-metadata-publication-request/v1"
         and request["enabled"] is True, "Request is not explicitly enabled")
    tools_head = environment_guard(tools, request)
    checked_inputs(home, tools, request)
    need(textgit(root, "rev-parse", "HEAD") == BASE, "Candidate does not start from the pinned merged base")
    if args.mode == "prepare":
        prepare(home, root, state, request, tools_head)
    else:
        publish(root, state, request, tools_head)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, json.JSONDecodeError) as error:
        print(json.dumps({"status": "rejected", "reason": str(error)}), file=sys.stderr)
        raise SystemExit(1)
