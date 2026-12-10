#!/usr/bin/env python3
"""Read-only comparison of a rebuilt, unchanged blueprint with the pinned main1d8-equivalent source checkpoint.

This checks an integration boundary only. It does not run Lean, run build.py,
change a blueprint status, or grant proof acceptance. The sole permitted
normalization is the generated page's meta.generated timestamp.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


BASELINE = "1a364a2291b9badf252ec05d8c4b79f1e5ff901c"
BASELINE_BLUEPRINT_TREE = "ca26b314eca97a92e277ab8b9c2cd244d43f3620"
TARGET = "continuation-maps--breaking-injectivity"
SOURCE_FILES = (
    "AGENTS.md",
    "blueprint/build.py",
    "blueprint/template.html",
    "blueprint/archive_template.html",
    "blueprint/organized_layout.py",
    "blueprint/milestones.json",
    "blueprint/math-references.json",
    "blueprint/archived.json",
    "blueprint/frozen.json",
    "blueprint/frozen.lock.json",
    "blueprint/frozen_layout.json",
    "blueprint/layout_areas.json",
    "blueprint/atomic/manifest.json",
    "blueprint/atomic/catalogue.json",
    "blueprint/atomic/coverage.json",
    "blueprint/atomic/decisions.json",
    "blueprint/atomic/before-milestones.json",
    "blueprint/atomic/before-math-references.json",
    "blueprint/pruning/manifest.json",
    "blueprint/pruning/catalogue.json",
    "blueprint/pruning/decisions.json",
    "blueprint/pruning/before-milestones.json",
    "blueprint/evidence/complete-source-audit.json",
)
EXACT_OUTPUTS = (
    "blueprint/dependency_graph.svg",
    "blueprint/archived.html",
    "blueprint/bundled.html",
)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def git_blob(data: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"Duplicate JSON key: {key}")
        result[key] = value
    return result


def git(objects: Path, *arguments: str) -> bytes:
    env = dict(os.environ, GIT_OPTIONAL_LOCKS="0", GIT_NO_REPLACE_OBJECTS="1")
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-C", str(objects), *arguments],
        env=env,
        stderr=subprocess.PIPE,
    )


def baseline_bytes(objects: Path, name: str) -> bytes:
    return git(objects, "show", f"{BASELINE}:{name}")


def working_bytes(repository: Path, name: str) -> bytes:
    path = repository / name
    require(path.is_file() and not path.is_symlink(), f"Missing/nonregular input: {name}")
    require(path.resolve().is_relative_to(repository), f"Input leaves checkout: {name}")
    return path.read_bytes()


def embedded_payload(page: bytes):
    text = page.decode("utf-8")
    marker = "const data = "
    require(text.count(marker) == 1, "Expected one embedded blueprint payload")
    start = text.index(marker) + len(marker)
    decoder = json.JSONDecoder(object_pairs_hook=unique_object)
    payload, length = decoder.raw_decode(text[start:])
    require(text[start + length:].startswith(";\nconst nodes = "), "Unexpected payload boundary")
    require(isinstance(payload, dict) and isinstance(payload.get("meta"), dict), "Invalid payload")
    generated = payload["meta"].get("generated")
    require(isinstance(generated, str), "Missing build timestamp")
    parsed = datetime.datetime.fromisoformat(generated)
    require(parsed.tzinfo is not None and parsed.utcoffset() == datetime.timedelta(0),
            "Build timestamp must be an explicit UTC instant")
    # Match the generator's single literal field. Do not normalize any other
    # metadata, ordering, whitespace, markup, source digest, or action field.
    needle = '"generated": ' + json.dumps(generated, ensure_ascii=False)
    payload_text = text[start:start + length]
    require(payload_text.count(needle) == 1 and text.count(needle) == 1,
            "Timestamp normalization is not uniquely bounded")
    normalized_page = text.replace(needle, '"generated": "<BUILD_TIMESTAMP>"', 1).encode("utf-8")
    normalized_payload = dict(payload)
    normalized_payload["meta"] = dict(payload["meta"])
    normalized_payload["meta"]["generated"] = "<BUILD_TIMESTAMP>"
    return payload, normalized_payload, normalized_page


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--git-objects", type=Path, required=True)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    repository = args.repository.resolve()
    objects = args.git_objects.resolve()
    script = Path(__file__).resolve()
    script_before = sha(script.read_bytes())
    require(repository.is_dir() and objects.is_dir(), "Missing comparison checkout")
    tree = git(objects, "rev-parse", f"{BASELINE}:blueprint").decode().strip()
    require(tree == BASELINE_BLUEPRINT_TREE, "Pinned main blueprint tree differs")
    report = {
        "schema": "continuation-injectivity-ea06-blueprint-baseline-v1",
        "baseline_commit": BASELINE,
        "baseline_blueprint_equal_to_main": "1d8a17ec916043f8c7684540c8d99a6339b47725",
        "baseline_blueprint_tree": tree,
        "repository": "gexahedron/unit-vector-flows-lean",
        "compared_checkout_commit": git(repository, "rev-parse", "HEAD").decode().strip(),
        "comparison_script_sha256": script_before,
        "sole_normalization": "blueprint/index.html embedded data.meta.generated",
        "proof_acceptance": False,
        "build_execution_claimed": False,
        "status_mutation_performed": False,
        "files": {},
    }
    for name in (*SOURCE_FILES, *EXACT_OUTPUTS):
        before = baseline_bytes(objects, name)
        after = working_bytes(repository, name)
        require(before == after, f"Unexpected baseline difference: {name}")
        report["files"][name] = {
            "bytes": len(after), "sha256": sha(after), "git_blob": git_blob(before),
            "comparison": "exact bytes",
        }
    old_page = baseline_bytes(objects, "blueprint/index.html")
    new_page = working_bytes(repository, "blueprint/index.html")
    old_data, old_normal, old_normal_page = embedded_payload(old_page)
    new_data, new_normal, new_normal_page = embedded_payload(new_page)
    require(old_normal == new_normal, "Entire generated payload differs beyond timestamp")
    require(old_normal_page == new_normal_page, "Generated index markup differs beyond timestamp")
    for page in (old_page, new_page):
        require(page.count(b"<header>") == page.count(b"</header>") == 1,
                "Expected a single exact header")
    def header(page):
        start = page.index(b"<header>")
        return page[start:page.index(b"</header>", start) + len(b"</header>")]
    require(header(old_page) == header(new_page), "Main blueprint header differs")
    nodes = new_data.get("nodes")
    require(isinstance(nodes, list), "Missing generated node array")
    by_id = {node["id"]: node for node in nodes}
    require(len(by_id) == len(nodes) and TARGET in by_id, "Duplicate/missing action")
    require(by_id[TARGET]["status"] == "open", "Baseline target status is no longer Open")
    milestones = working_bytes(repository, "blueprint/milestones.json")
    require(new_data["meta"]["source_digest"] == sha(milestones), "Wrong rendered source digest")
    report["files"]["blueprint/index.html"] = {
        "baseline_bytes": len(old_page), "current_bytes": len(new_page),
        "baseline_sha256": sha(old_page), "current_sha256": sha(new_page),
        "baseline_git_blob": git_blob(old_page),
        "normalized_sha256": sha(new_normal_page),
        "baseline_generated": old_data["meta"]["generated"],
        "current_generated": new_data["meta"]["generated"],
        "comparison": "entire payload and entire page; only timestamp replaced",
    }
    canonical = json.dumps(new_normal, ensure_ascii=False, sort_keys=True,
                           separators=(",", ":")).encode()
    report["payload"] = {
        "normalized_sha256": sha(canonical),
        "nodes": len(nodes), "arrows": sum(len(node["needs"]) for node in nodes),
        "statuses": {status: sum(node["status"] == status for node in nodes)
                     for status in sorted({node["status"] for node in nodes})},
        "all_metadata_and_action_fields_equal": True,
        "header_sha256": sha(header(new_page)),
        "target_status": by_id[TARGET]["status"],
    }
    # Detect a concurrent rebuild or source/control edit during the comparison.
    for name, record in report["files"].items():
        expected = record.get("sha256", record.get("current_sha256"))
        require(sha(working_bytes(repository, name)) == expected,
                f"Compared file changed during read: {name}")
    require(sha(script.read_bytes()) == script_before, "Comparator source changed during read")
    report["result"] = "unchanged baseline generated payload and geometry verified"
    encoded = (json.dumps(report, indent=2, ensure_ascii=False) + "\n").encode()
    if args.output:
        output = args.output.resolve()
        require(not output.is_relative_to(repository), "Receipt must not alter comparison checkout")
        require(not output.exists(), "Refusing to overwrite an earlier comparison receipt")
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_bytes(encoded)
        print(json.dumps({"output": str(output), "sha256": sha(encoded), "result": report["result"]}))
    else:
        sys.stdout.buffer.write(encoded)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
