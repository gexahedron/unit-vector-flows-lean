#!/usr/bin/env python3
"""Replay the accepted D032 metadata and create five unreferenced Git blobs.

This runner neither changes a remote tree/ref nor changes mathematical acceptance.
The ordinary builder and preservation verifier run unchanged. Only the generated
page's timestamp is restored to the accepted snapshot time, before exact hashes
and the preservation verifier are checked. No Lean compilation is claimed.
"""
from __future__ import annotations

import base64
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

REPO = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/native-interior-publication-d032"
BASE = "50c24c40ff53e54f04e15dab9b662c443c7c693a"
HELPER = "tools/lean/native_interior_metadata_blobs_d032.py"
WORKFLOW = ".github/workflows/native-interior-metadata-blobs-d032.yml"
REQUEST = "ci/lean/native-interior-metadata-blobs-d032.json"
DOCS = "docs/validation/native-interior-charts-d032/"
ACCEPTANCE = "blueprint/evidence/native-interior-charts-d032/acceptance.json"
OUTPUTS = frozenset(("blueprint/milestones.json", "blueprint/atomic/catalogue.json",
    "blueprint/evidence/complete-source-audit.json", "blueprint/index.html",
    "blueprint/dependency_graph.svg"))
DOCUMENTS = frozenset(DOCS + name for name in (
    "README.md", "actual-audit-observation-d032.json", "actual-audit-recount-d032.py",
    "actual-mathematical-review-d032.md", "actual-original-contract-acceptance-d032.json",
    "actual-original-contract-acceptance-d032.md", "actual-original-contract-review-d032.json",
    "actual-original-contract-review-d032.md", "prepare-conditional-publication-d032.py",
    "publication-preservation-independent-d032.json", "publication-diff-independent-review-d032.json",
    "conditional-candidate-metadata-scope-review-d032.json"))
CONTROLS = frozenset((HELPER, WORKFLOW, REQUEST))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def git(repo, *args, data=None):
    return subprocess.check_output(["git", *args], cwd=repo, input=data)


def relative(name):
    p = PurePosixPath(name)
    require(isinstance(name, str) and name and str(p) == name and not p.is_absolute()
            and ".." not in p.parts and not re.search(r"[\\\n\r*?\[\]!]", name), "Unsafe path")
    return name


def plain(root, name):
    path = root / relative(name)
    require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(root),
            "Missing or nonregular file: " + name)
    return path.read_bytes()


def write_json(path, value):
    temp = path.with_suffix(path.suffix + ".tmp")
    temp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temp.replace(path)


def tree(repo, source):
    result = {}
    for row in git(repo, "ls-tree", "-r", "-z", source).split(b"\0"):
        if row:
            metadata, name = row.split(b"\t", 1)
            mode, kind, oid = metadata.decode().split()
            result[name.decode()] = (mode, kind, oid)
    return result


def source_json(repo, source, name):
    return json.loads(git(repo, "show", source + ":" + relative(name)))


def context(repo):
    source = git(repo, "rev-parse", "HEAD").decode().strip()
    expected = {"GITHUB_ACTIONS": "true", "GITHUB_REPOSITORY": REPO,
        "GITHUB_EVENT_NAME": "push", "GITHUB_REF": "refs/heads/" + BRANCH,
        "GITHUB_SHA": source, "GITHUB_WORKFLOW_SHA": source,
        "GITHUB_WORKFLOW_REF": REPO + "/" + WORKFLOW + "@refs/heads/" + BRANCH}
    require(all(os.environ.get(k) == v for k, v in expected.items()),
            "Not the exact authorized producer push context")
    require(Path(__file__).resolve() == repo / HELPER, "Unexpected runner path")
    require(all(re.fullmatch(r"[1-9][0-9]*", os.environ.get(k, ""))
                for k in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")), "Missing run identity")
    require(git(repo, "show", "-s", "--format=%P", source).decode().strip() == BASE,
            "Producer must have the exact single baseline parent")
    changed = set(git(repo, "diff-tree", "--no-commit-id", "--name-only", "-r", BASE, source)
                  .decode().splitlines())
    require(changed == DOCUMENTS | {ACCEPTANCE} | CONTROLS,
            "Producer contains changes outside the reviewed small inputs and controls")
    entries = tree(repo, source)
    for name in changed:
        require(entries[name][:2] == ("100644", "blob"), "Nonordinary producer input: " + name)
        require(plain(repo, name) == git(repo, "show", source + ":" + name),
                "Producer input differs from exact Git source: " + name)
    pins = json.loads(plain(repo, REQUEST))
    require(pins["schema"] == "native-interior-exact-metadata-blobs-d032/v1"
            and pins["baseline"] == BASE and pins["repository"] == REPO
            and pins["producer_branch"] == BRANCH, "Wrong pinned publication request")
    files = {e["path"]: e for e in pins["files"]}
    require(len(files) == len(pins["files"]) == 18
            and set(files) == OUTPUTS | DOCUMENTS | {ACCEPTANCE}, "Wrong exact file inventory")
    for name in DOCUMENTS | {ACCEPTANCE}:
        raw = plain(repo, name)
        require((len(raw), sha(raw), blob(raw)) ==
                (files[name]["bytes"], files[name]["sha256"], files[name]["git_sha"]),
                "Accepted controller input differs: " + name)
    return source, pins, files


def needed_inputs(repo, pins, entries):
    # Include the entire non-evidence blueprint, plus every actual source,
    # preserved snapshot and review file required by the unchanged validators.
    names = {p for p in entries if p.startswith("blueprint/")
             and not p.startswith("blueprint/evidence/")}
    receipt = source_json(repo, BASE, "blueprint/evidence/complete-source-audit.json")
    names.add("blueprint/evidence/complete-source-audit.json")
    names.update(receipt["sourceSha256"])
    names.update(p if p.startswith("blueprint/") else "blueprint/" + p
                 for p in receipt.get("reviewFiles", {}))
    for filename in ("blueprint/milestones.json", "blueprint/atomic/catalogue.json",
                     "blueprint/atomic/before-milestones.json", "blueprint/archived.json",
                     "blueprint/pruning/catalogue.json", "blueprint/pruning/before-milestones.json"):
        document = source_json(repo, BASE, filename)
        for node in document["nodes"]:
            names.update(node.get("files", []))
        for packet in document.get("sourceEvidence", {}).values():
            names.update(record["path"] for record in packet.get("records", []))
    for filename, prefix in (("blueprint/atomic/manifest.json", "blueprint/"),
                             ("blueprint/pruning/manifest.json", "blueprint/pruning/")):
        manifest = source_json(repo, BASE, filename)
        names.update(prefix + p for p in manifest.get("preserved", {}))
    for record in source_json(repo, BASE, "blueprint/math-references.json")["sources"].values():
        names.update(record[k] for k in ("path", "tex") if record.get(k))
    acceptance = json.loads(plain(repo, DOCS + "actual-original-contract-acceptance-d032.json"))
    names.update(acceptance["accepted_evidence_records"])
    names.update(pins["unchanged_controls"])
    names.update(DOCS + p for p in ("pr151-selected-packet-interface-review-d032.md",
        "disc-norm-applicability-d032.md", "base-chain-disc-norm-applicability-d032.md"))
    contribution = "ci/lean/contributions/native-interior-charts-d032.json"
    names.add(contribution)
    spec = source_json(repo, BASE, contribution)
    names.update(m.replace(".", "/") + ".lean" for m in spec["roots"] + spec["audits"])
    names -= DOCUMENTS | {ACCEPTANCE}
    # README is an existing file; preserve its baseline bytes before overlay.
    names.update(p for p in DOCUMENTS if p in entries)
    require(len(names) <= pins["limits"]["maximum_input_files"], "Input count exceeds bound")
    for name in names:
        relative(name)
        require(name in entries and entries[name][0] in ("100644", "100755")
                and entries[name][1] == "blob", "Required input is not a baseline regular blob: " + name)
    return sorted(names)


def materialize(repo, destination, names, entries, limits):
    git(repo, "worktree", "add", "--detach", "--no-checkout", str(destination), BASE)
    git(destination, "sparse-checkout", "init", "--no-cone")
    git(destination, "sparse-checkout", "set", "--no-cone", "--stdin",
        data=("\n".join("/" + p for p in names) + "\n").encode())
    git(destination, "checkout", "--detach", BASE)
    total = 0
    inventory = []
    for name in names:
        raw = plain(destination, name)
        require(len(raw) <= limits["maximum_single_input_bytes"], "Input exceeds file bound")
        total += len(raw)
        require(total <= limits["maximum_input_bytes"], "Inputs exceed total byte bound")
        require(blob(raw) == entries[name][2], "Materialized bytes differ from baseline: " + name)
        inventory.append([name, len(raw), sha(raw), entries[name][2]])
    return {"files": len(inventory), "bytes": total,
        "canonical_inventory_sha256": sha(json.dumps(inventory, separators=(",", ":")).encode())}


def normalize_timestamp(candidate, expected):
    path = candidate / "blueprint/index.html"
    html = path.read_text()
    marker = "const data = "
    require(html.count(marker) == 1, "Ambiguous generated payload")
    start = html.index(marker) + len(marker)
    payload, end = json.JSONDecoder().raw_decode(html[start:])
    require(html[start + end:start + end + 1] == ";", "Unexpected payload delimiter")
    original = json.dumps(payload, ensure_ascii=False).replace("<", "\\u003c")
    require(html[start:start + end] == original, "Builder payload serialization changed")
    observed = payload["meta"]["generated"]
    for stamp in (observed, expected):
        require(datetime.datetime.fromisoformat(stamp).tzinfo is not None, "Missing timestamp timezone")
    payload["meta"]["generated"] = expected
    replacement = json.dumps(payload, ensure_ascii=False).replace("<", "\\u003c")
    path.write_text(html[:start] + replacement + html[start + end:])
    return {"only_field": "meta.generated", "builder_run_time": observed,
            "accepted_snapshot_time": expected}


def replay(repo, output, pins, files):
    entries = tree(repo, BASE)
    names = needed_inputs(repo, pins, entries)
    baseline, candidate = output / "baseline", output / "candidate"
    a = materialize(repo, baseline, names, entries, pins["limits"])
    b = materialize(repo, candidate, names, entries, pins["limits"])
    require(a == b, "Baseline snapshots differ")
    for name in DOCUMENTS:
        path = candidate / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(plain(repo, name))
    require(not (candidate / ACCEPTANCE).exists(), "Acceptance must be regenerated freshly")
    for name, expected in pins["unchanged_controls"].items():
        require(sha(plain(candidate, name)) == expected and sha(plain(baseline, name)) == expected,
                "Original builder or verifier changed: " + name)
    subprocess.run([sys.executable, str(candidate / pins["replay"]), str(candidate)], check=True,
                   cwd=candidate, stdout=subprocess.PIPE)
    require(plain(candidate, ACCEPTANCE) == plain(repo, ACCEPTANCE), "Regenerated acceptance differs")
    built = subprocess.run([sys.executable, "blueprint/build.py"], cwd=candidate, check=True,
                           stdout=subprocess.PIPE)
    stamp = normalize_timestamp(candidate, pins["generated_timestamp"])
    subprocess.run([sys.executable, str(candidate / DOCS / "verify-publication.py"),
        "--baseline", str(baseline), "--candidate", str(candidate),
        "--expected-status", "conditional", "--output", str(output / "preservation.json")],
        cwd=candidate, check=True, stdout=subprocess.PIPE)
    total = 0
    for name in OUTPUTS | DOCUMENTS | {ACCEPTANCE}:
        raw = plain(candidate, name)
        expected = files[name]
        require((len(raw), sha(raw), blob(raw)) ==
                (expected["bytes"], expected["sha256"], expected["git_sha"]),
                "Replayed file differs from accepted bytes: " + name)
        if name in OUTPUTS:
            total += len(raw)
    require(total <= pins["limits"]["maximum_output_bytes"], "Output exceeds explicit bound")
    return candidate, {"inputs": a, "timestamp_normalization": stamp,
        "ordinary_builder": built.stdout.decode().strip(),
        "preservation_sha256": sha((output / "preservation.json").read_bytes()),
        "all_18_reviewed_file_identities_match": True, "output_bytes": total}


def publish(candidate, output, files, receipt):
    # All replay/validation work and all hashes above finish before the first POST.
    endpoint = "repos/" + REPO + "/git/blobs"
    for name in sorted(OUTPUTS):
        raw = plain(candidate, name)
        expected = files[name]
        require((len(raw), sha(raw), blob(raw)) ==
                (expected["bytes"], expected["sha256"], expected["git_sha"]),
                "Output changed after validation: " + name)
        request = output / "blob-request.json"
        request.write_text(json.dumps({"encoding": "base64", "content": base64.b64encode(raw).decode()}))
        result = subprocess.run(["gh", "api", "--method", "POST", endpoint, "--input", str(request)],
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        request.unlink()
        require(result.returncode == 0, "GitHub blob API failed with exit code " + str(result.returncode))
        response = json.loads(result.stdout)
        require(response.get("sha") == expected["git_sha"], "Provider returned a different Git blob")
        receipt["blobs"].append(expected)
        write_json(output / "receipt.json", receipt)


def main():
    require(__debug__, "Run without Python -O")
    repo = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    source, pins, files = context(repo)
    output = Path(os.environ["RUNNER_TEMP"]) / "native-interior-metadata-blobs-d032"
    require(not output.exists(), "Refusing an existing publication workspace")
    output.mkdir()
    receipt = {"schema": pins["schema"], "controller_commit": source,
        "baseline": BASE, "accepted_tree": pins["accepted_tree"],
        "run_id": int(os.environ["GITHUB_RUN_ID"]), "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
        "request_sha256": sha(plain(repo, REQUEST)), "blobs": [], "complete": False,
        "writes": "Only five content-addressed, unreferenced Git blobs; no trees, commits, refs, PRs or statuses.",
        "new_compiler_or_mathematical_acceptance": False}
    write_json(output / "receipt.json", receipt)
    candidate, validation = replay(repo, output, pins, files)
    receipt["validation"] = validation
    write_json(output / "receipt.json", receipt)
    publish(candidate, output, files, receipt)
    receipt["complete"] = True
    write_json(output / "receipt.json", receipt)
    print(json.dumps({"complete": True, "blob_count": len(receipt["blobs"]),
                      "controller_commit": source, "accepted_tree": pins["accepted_tree"]}))


if __name__ == "__main__":
    main()
