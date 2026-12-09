"""Publish exactly five reviewed UTF-8 blueprint blobs; never modify a ref."""

import base64
import hashlib
import json
import os
import pathlib
import urllib.request

from reconstruct_blueprint_text_delta_ba51 import load_package, reconstruct_file

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH_REF = "refs/heads/codex/native-limit-verify-20261209-ba51"
PACKAGE_SHA256 = "ff8d3ec147b6f7fff438f3c50360fcd15d638cf1d7c1b72d0837261891e186fa"
TARGETS = {
    "blueprint/atomic/catalogue.json": (3109503, "6c633f22ecf1c98c82fbea9727096a2ae13bdf986cd07b796922846dd9b5771a", "985189d210dfd0c40a108be9fc593b0c290500f7"),
    "blueprint/evidence/complete-source-audit.json": (4011127, "0a9e7997395b9da8c1ff906a50dd79ff1c0c2fbb12a2e488088e17d4509da3ac", "3c331e5f159898a3a908ce4f3d201ef776d3532c"),
    "blueprint/dependency_graph.svg": (1784752, "0c4c4f18fde2c1049cd192bdda0185acdf93ff0dba610a2a4e7986025e3386c7", "c6a89bce0a543b6ee4e7582438eb96be94eb84c7"),
    "blueprint/index.html": (4544239, "29e07fed1c7a5778008415dfe00a170f42be89d2817c78b922bfc3b59048f4da", "57a73d49e447f603ba8d4e379f52f34981c9729d"),
    "blueprint/frozen_layout.json": (5871945, "72ecff169eb02a82e2b6055683e5246293bb5f9bc527c28cf815910944e5692c", "23b90a1a4d1413a479777b4bc623ce9b6a59f2ca"),
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def api(method, suffix, payload=None):
    require(method in ("GET", "POST"), "Unexpected API method")
    require(suffix == "" or (len(suffix) == 41 and suffix.startswith("/")
            and all(c in "0123456789abcdef" for c in suffix[1:])), "Unexpected API suffix")
    require(method == "GET" or suffix == "", "Only blob creation is authorized")
    data = None if payload is None else json.dumps(payload, ensure_ascii=False).encode("utf-8")
    request = urllib.request.Request(
        "https://api.github.com/repos/" + REPOSITORY + "/git/blobs" + suffix,
        data=data,
        method=method,
        headers={
            "Authorization": "Bearer " + os.environ["GH_TOKEN"],
            "Accept": "application/vnd.github+json",
            "Content-Type": "application/json",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "jain-ba51-reviewed-blueprint-text-publication",
        },
    )
    with urllib.request.urlopen(request, timeout=120) as response:
        return json.load(response)


def main():
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong repository")
    require(os.environ.get("GITHUB_REF") == BRANCH_REF, "Wrong controller branch")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "Unexpected trigger")
    raw = pathlib.Path(__file__).with_name("approved-blueprint-text-delta-ba51.json").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == PACKAGE_SHA256, "Delta package hash mismatch")
    package = load_package(raw)
    records = package["files"]
    require(len(records) == 5 and {record["path"] for record in records} == set(TARGETS),
            "Only the exact five approved readable paths may be published")
    prepared = []
    for record in records:
        path = record["path"]
        expected = TARGETS[path]
        require((record["target_bytes"], record["target_sha256"], record["target_git_blob"]) == expected,
                "Target differs from independently reviewed file: " + path)
        source = api("GET", "/" + record["base_git_blob"])
        require(source["encoding"] == "base64", "Unexpected GitHub blob encoding")
        base = base64.b64decode("".join(source["content"].split()), validate=True)
        require(source["sha"] == record["base_git_blob"] and git_blob(base) == record["base_git_blob"],
                "Provider base blob identity mismatch: " + path)
        target = reconstruct_file(record, base)
        require((len(target), hashlib.sha256(target).hexdigest(), git_blob(target)) == expected,
                "Reconstructed target identity mismatch: " + path)
        text = target.decode("utf-8", errors="strict")
        require("\0" not in text, "A readable text file may not contain NUL bytes")
        prepared.append((path, expected, text))
    # Validate all five texts before the first immutable Git object is created.
    receipts = []
    for path, expected, text in prepared:
        result = api("POST", "", {"content": text, "encoding": "utf-8"})
        require(result["sha"] == expected[2], "Published blob identity mismatch: " + path)
        record = {"path": path, "bytes": expected[0], "sha256": expected[1], "git_blob": result["sha"]}
        receipts.append(record)
        print(json.dumps(record, sort_keys=True), flush=True)
    report = {
        "schema": "jain-ba51-approved-blueprint-text-publication-v1",
        "repository": REPOSITORY,
        "controller_commit": os.environ["GITHUB_SHA"],
        "run": os.environ["GITHUB_RUN_ID"],
        "attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "package_sha256": PACKAGE_SHA256,
        "expected_integration_tree": "521c2164b696da76f9e816f93feeba1c108fc052",
        "files": receipts,
        "ref_mutations": False,
        "binary_artifacts_included": False,
        "scope": "Only the five pinned existing blueprint UTF-8 files; integration tree and ref checks remain with the maintainer.",
    }
    output = pathlib.Path(".lean-ci/native-limit-readable-publication-ba51")
    output.mkdir(parents=True, exist_ok=True)
    (output / "publication.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("All five reviewed readable blobs published; no branch ref modified.", flush=True)


if __name__ == "__main__":
    main()
