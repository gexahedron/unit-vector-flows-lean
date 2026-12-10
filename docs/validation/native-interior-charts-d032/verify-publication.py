#!/usr/bin/env python3
"""Verify the target-only native interior-stratum blueprint publication.

Run against BASELINE and CANDIDATE repository trees after the ordinary blueprint
builder has run on CANDIDATE. Builder inputs must be materialized; existing
review files may remain sparse only when their unchanged tracked Git blobs can
be authenticated. This checker reads both trees, never runs Lean, never updates
metadata, and never grants mathematical acceptance. Its optional output is a new
preservation report, not a publisher.

Example:
  python verify-publication.py --baseline /path/to/main-snapshot \
      --candidate /path/to/reviewed-publication --expected-status conditional
"""

import argparse
from collections import Counter
import copy
import datetime
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

ACTION = "ordinary-low-dimensional-compactification--boundary-interior-charts"
NEEDS = [
    "ordinary-low-dimensional-compactification--native-geometry",
    "mixed-regularity--native-quotient-coverage",
    "mixed-regularity--base-native-quotient-coverage",
    "varying-vertex-data--native-quotient-coverage",
    "local-index-gluing--proper-stage",
    "local-index-gluing--base-stage",
    "ordinary-low-dimensional-compactification--trine-compactness-selection",
]
ORIGINAL_STATEMENT = (
    "For every required Q and integral class B, the retained unary quotient "
    "identification carries exactly the class-B nonstationary strips whose original "
    "full derivative has index two onto D_Q.OneDimensionalPolygons of class B, "
    "with its original subspace topology."
)
ORIGINAL_ASSUMPTIONS = (
    "Use the same P, S, original weight, base product choices and source charts as "
    "the other children. At proper stages the index is that of selectedSection, "
    "at empty the shared retained product derivative, and at S the certified "
    "native derivative at the common retained weight. Prove both directions of "
    "the stratum identification and class constancy in the local chart; equality "
    "of indices within a class alone does not identify the native one-dimensional "
    "stratum. Interval neighbourhoods in the forward direction come from the "
    "regular zero coordinates on those same realized slice charts."
)
PREFIX = "JainFirst/Unconditional/NativeInteriorCharts/"
EVIDENCE = "blueprint/evidence/native-interior-charts-d032/"
DOCS = "docs/validation/native-interior-charts-d032/"
CONTRIBUTION = "ci/lean/contributions/native-interior-charts-d032.json"
RECORD = "nativeInteriorChartsD032"
MILESTONES = "blueprint/milestones.json"
CATALOGUE = "blueprint/atomic/catalogue.json"
SOURCE_AUDIT = "blueprint/evidence/complete-source-audit.json"
FROZEN = (
    "blueprint/frozen.json", "blueprint/frozen_layout.json",
    "blueprint/layout_areas.json", "blueprint/frozen.lock.json",
    "blueprint/template.html", "blueprint/archive_template.html",
    "blueprint/build.py", "blueprint/organized_layout.py",
)
GENERATED = {"blueprint/index.html", "blueprint/dependency_graph.svg"}
TARGET_FIELDS = {"status", "evidence", "files", "conditionalOn"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def contained_path(root, name):
    require(isinstance(name, str) and name and "\\" not in name, "Invalid path")
    rel = PurePosixPath(name)
    require(not rel.is_absolute() and ".." not in rel.parts and str(rel) == name,
            "Unsafe path: " + name)
    path = root.joinpath(*rel.parts).resolve()
    require(path.is_relative_to(root), "Path leaves repository: " + name)
    return path


def safe(root, name):
    path = contained_path(root, name)
    require(path.is_file(), "Missing required file: " + name)
    return path


def read(root, name):
    return json.loads(safe(root, name).read_bytes())


def existing_review_bytes(root, name, sparse_reads):
    """Read actual review bytes, or authenticate an intentionally sparse blob.

    A missing ordinary tracked file is a deletion, not a cache miss. Sparse
    fallback requires skip-worktree, one regular stage-zero index entry, and
    equality with the same repository's pinned HEAD tree entry. Materialized
    bytes always take precedence, so worktree edits cannot be hidden by Git.
    """
    path = contained_path(root, name)
    if path.is_file():
        return path.read_bytes()
    require(not path.exists() and not (root / name).is_symlink(),
            "Existing review is not a regular file: " + name)

    def git(*args):
        try:
            return subprocess.check_output(
                ["git", "--literal-pathspecs", "-C", str(root), *args],
                stderr=subprocess.PIPE)
        except subprocess.CalledProcessError as error:
            raise ValueError("Cannot authenticate missing sparse review: " + name) from error

    top = Path(git("rev-parse", "--show-toplevel").decode().strip()).resolve()
    require(top == root, "Sparse review fallback is not rooted at its snapshot: " + name)
    commit = git("rev-parse", "--verify", "HEAD^{commit}").decode().strip()
    entries = git("ls-files", "-v", "--stage", "-z", "--", name).split(b"\0")
    require(len(entries) == 2 and entries[1] == b"",
            "Missing or ambiguous tracked sparse review: " + name)
    header, separator, recorded_name = entries[0].partition(b"\t")
    fields = header.split()
    require(separator and recorded_name == name.encode() and len(fields) == 4,
            "Unexpected sparse review index entry: " + name)
    tag, mode, blob, stage = fields
    require(tag == b"S" and stage == b"0" and mode in (b"100644", b"100755"),
            "Missing review is not an unambiguous sparse regular file: " + name)
    tree = git("ls-tree", "-z", commit, "--", name)
    expected = mode + b" blob " + blob + b"\t" + name.encode() + b"\0"
    require(tree == expected, "Sparse review index differs from its pinned commit: " + name)
    root_record = sparse_reads.setdefault(str(root), {"commit": commit, "files": {}})
    require(root_record["commit"] == commit,
            "Snapshot commit changed during sparse review checks: " + str(root))
    root_record["files"][name] = blob.decode()
    return git("cat-file", "blob", blob.decode())


def without(value, keys):
    return {key: item for key, item in value.items() if key not in keys}


def nodes(document, label):
    result = {node["id"]: node for node in document["nodes"]}
    require(len(result) == len(document["nodes"]), "Duplicate node in " + label)
    require(ACTION in result, "Target missing from " + label)
    return result


def owned_path(path):
    return path.startswith((PREFIX, EVIDENCE, DOCS)) or path == CONTRIBUTION


def compare_nodes(before, after, label, expected_status):
    old, new = nodes(before, label + " baseline"), nodes(after, label + " candidate")
    require(list(old) == list(new), "Node inventory/order changed in " + label)
    require(without(before, {"nodes"}) == without(after, {"nodes"}),
            "Non-node metadata changed in " + label)
    require(all(old[key] == new[key] for key in old if key != ACTION),
            "A peer node changed in " + label)
    a, b = old[ACTION], new[ACTION]
    for node in (a, b):
        require(node["statement"] == ORIGINAL_STATEMENT, "Original statement changed")
        require(node["assumptions"] == ORIGINAL_ASSUMPTIONS, "Original assumptions changed")
        require(node["needs"] == NEEDS, "Original ordered seven prerequisites changed")
    require(without(a, TARGET_FIELDS) == without(b, TARGET_FIELDS),
            "Forbidden target field changed in " + label)
    require(a["status"] == "open", "Publication baseline target is not Open")
    require(b["status"] == expected_status, "Candidate target has unexpected status")
    require(isinstance(b.get("evidence"), str) and b["evidence"].strip(),
            "Candidate target lacks evidence")
    require(b["evidence"] != a.get("evidence"), "Candidate evidence was not updated")
    old_files, new_files = a["files"], b["files"]
    require(len(new_files) == len(set(new_files)), "Duplicate target source citation")
    require(new_files[:len(old_files)] == old_files, "Original source citations changed")
    require(all(path.startswith(PREFIX) for path in new_files[len(old_files):]),
            "Target gained a source outside its reviewed implementation scope")
    if expected_status == "proved":
        require(not b.get("conditionalOn"), "Formalized target carries conditional premises")
        require(all(new[key]["status"] == "proved" for key in NEEDS),
                "Formalized target still has an unfinished original input")
    else:
        conditions = b.get("conditionalOn")
        require(isinstance(conditions, list) and conditions,
                "Conditional target lacks explicit original prerequisite premises")
        conditional_ids = [entry["node"] for entry in conditions]
        require(len(conditional_ids) == len(set(conditional_ids)), "Duplicate conditional input")
        require(set(conditional_ids) <= set(NEEDS), "Added conditional prerequisite")
        require(any(new[key]["status"] != "proved" for key in conditional_ids),
                "Conditional target has no unfinished conditional input")
        require(all(isinstance(entry.get("hypothesis"), str) and entry["hypothesis"].strip()
                    for entry in conditions), "Conditional premise lacks mathematical meaning")
    return old, new


def check_source_audit(baseline, candidate, before, after):
    old, new = read(baseline, SOURCE_AUDIT), read(candidate, SOURCE_AUDIT)
    allowed = {"activeContracts", "sourceSha256", "statusCounts", "reviewFiles", RECORD}
    require(without(old, allowed) == without(new, allowed), "Peer/global source-audit record changed")
    require(RECORD not in old and RECORD in new, "Acceptance record is missing or not additive")
    record = new[RECORD]
    require(record.get("action") == ACTION or record.get("actions") == [ACTION],
            "Owned receipt record concerns another action")
    old_contracts, new_contracts = old["activeContracts"], new["activeContracts"]
    require(set(old_contracts) == set(new_contracts) == set(after),
            "Source-audit active contract inventory changed")
    require(without(old_contracts, {ACTION}) == without(new_contracts, {ACTION}),
            "A peer source-review contract changed")
    a, b = old_contracts[ACTION], new_contracts[ACTION]
    require(without(a, {"nodeSha256", "reviewBasis", "sourceChecks"}) ==
            without(b, {"nodeSha256", "reviewBasis", "sourceChecks"}),
            "Unexpected target source-review field changed")
    for key in ("reviewBasis", "sourceChecks"):
        require(b[key][:len(a[key])] == a[key], "Original target review entries removed or changed")
        require(len(b[key]) > len(a[key]), "No new target review entries: " + key)
    require(RECORD in b["reviewBasis"], "New target review does not name its receipt record")
    require(old["statusCounts"] == dict(Counter(n["status"] for n in before.values())),
            "Baseline source-audit counts are stale")
    require(new["statusCounts"] == dict(Counter(n["status"] for n in after.values())),
            "Candidate source-audit counts are stale")
    old_sources, new_sources = old["sourceSha256"], new["sourceSha256"]
    require(set(old_sources) <= set(new_sources), "Previously bound source was dropped")
    for name in set(old_sources) | set(new_sources):
        if old_sources.get(name) != new_sources.get(name):
            require(owned_path(name), "Unowned source fingerprint changed: " + name)
            require(sha(safe(candidate, name).read_bytes()) == new_sources[name],
                    "Owned source fingerprint does not match candidate: " + name)
    old_reviews, new_reviews = old.get("reviewFiles", {}), new.get("reviewFiles", {})
    require(all(new_reviews.get(name) == digest for name, digest in old_reviews.items()),
            "Existing review file binding changed")
    sparse_reads = {}
    for name, digest in old_reviews.items():
        path = name if name.startswith("blueprint/") else "blueprint/" + name
        for label, root in (("baseline", baseline), ("candidate", candidate)):
            require(sha(existing_review_bytes(root, path, sparse_reads)) == digest,
                    "Existing review bytes differ from their " + label + " binding: " + name)
    for name in set(new_reviews) - set(old_reviews):
        path = name if name.startswith("blueprint/") else "blueprint/" + name
        require(path.startswith(EVIDENCE), "New review outside owned evidence scope: " + name)
        require(sha(safe(candidate, path).read_bytes()) == new_reviews[name],
                "New review fingerprint mismatch: " + name)
    return {"existing_review_files_rehashed_in_each_snapshot": len(old_reviews),
            "authenticated_sparse_review_blobs": sparse_reads}


def blueprint_inputs(root):
    """All blueprint non-evidence inputs/outputs; evidence is checked by receipts."""
    result = {}
    for path in (root / "blueprint").rglob("*"):
        if not path.is_file() or "__pycache__" in path.parts:
            continue
        name = path.relative_to(root).as_posix()
        if name.startswith("blueprint/evidence/"):
            continue
        result[name] = sha(safe(root, name).read_bytes())
    return result


def verify_rendered_page(candidate, document):
    """Replay the unchanged builder's validations/rendering in memory only."""
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("native_interior_d032_publication_builder",
                                                 candidate / "blueprint/build.py")
    build = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(build)
    data = copy.deepcopy(document)
    build.preserved_routes(data)
    for node in data["nodes"]:
        node["sources"] = [{"path": name, "sha256": sha(safe(candidate, name).read_bytes())}
                           for name in node["files"]]
    build.validate_action_inputs(data)
    build.validate_source_review(data)
    html = safe(candidate, "blueprint/index.html").read_text()
    marker = "const data = "
    require(html.count(marker) == 1, "Cannot identify unique rendered data payload")
    payload_text = html.split(marker, 1)[1]
    rendered, end = json.JSONDecoder().raw_decode(payload_text)
    require(payload_text[end:end + 1] == ";", "Unexpected rendered payload delimiter")
    stamp = rendered["meta"]["generated"]
    parsed_stamp = datetime.datetime.fromisoformat(stamp)
    require(parsed_stamp.tzinfo is not None, "Missing generation timezone")
    data["meta"]["generated"] = stamp
    data["meta"]["source_digest"] = sha(safe(candidate, MILESTONES).read_bytes())
    build.add_math_references(data)
    require(rendered == data, "Rendered page contains stale or altered mathematical data")
    svg = build.fixed_graph(data)
    require(safe(candidate, "blueprint/dependency_graph.svg").read_text() == svg,
            "Rendered SVG differs from the original frozen geometry and current status styling")
    counts = Counter(node["status"] for node in data["nodes"])
    legend = "\n".join(
        f'    <span><i class="key {status}"></i>{label} ({counts[status]})</span>'
        for status, label in build.STATUS_NAMES.items() if counts[status]
    )
    by_id = nodes(data, "rendered data")
    ready = sum(build.open_with_formalized_inputs(node, by_id) for node in data["nodes"])
    if ready:
        legend += ('\n    <span><i class="key inputs-formalized"></i>'
                   f'Open with formalized inputs ({ready})</span>')
    template = safe(candidate, "blueprint/template.html").read_text()
    for token in ("/*BLUEPRINT_DATA*/", "<!--BLUEPRINT_DAG-->", "<!--BLUEPRINT_LEGEND-->"):
        require(template.count(token) == 1, "Unexpected template placeholder count: " + token)
    expected = template.replace("/*BLUEPRINT_DATA*/",
                                json.dumps(data, ensure_ascii=False).replace("<", "\\u003c"))
    expected = expected.replace("<!--BLUEPRINT_DAG-->", svg)
    expected = expected.replace("<!--BLUEPRINT_LEGEND-->", legend)
    require(html == expected, "Generated HTML contains a change outside ordinary builder output")
    return stamp


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", required=True, type=Path)
    parser.add_argument("--candidate", required=True, type=Path)
    parser.add_argument("--expected-status", required=True, choices=("conditional", "proved"))
    parser.add_argument("--output", type=Path, help="Optional NEW preservation report path")
    args = parser.parse_args()
    require(__debug__, "Run without Python -O; the unchanged builder uses assertions")
    baseline, candidate = args.baseline.resolve(), args.candidate.resolve()
    require(baseline.is_dir() and candidate.is_dir(), "Both materialized input trees are required")
    require(baseline != candidate, "Baseline and candidate must be distinct snapshots")
    originals = read(baseline, MILESTONES)
    proposed = read(candidate, MILESTONES)
    before, after = compare_nodes(originals, proposed, "milestones", args.expected_status)
    old_catalogue, new_catalogue = compare_nodes(read(baseline, CATALOGUE), read(candidate, CATALOGUE),
                                                "atomic catalogue", args.expected_status)
    require(all(old_catalogue[key] == value for key, value in before.items()),
            "Baseline catalogue and active graph disagree")
    require(all(new_catalogue[key] == value for key, value in after.items()),
            "Candidate catalogue and active graph disagree")
    immutable = (*FROZEN, "blueprint/math-references.json")
    hashes = {}
    for name in immutable:
        a, b = safe(baseline, name).read_bytes(), safe(candidate, name).read_bytes()
        require(a == b, "Frozen/layout/reference/builder file changed: " + name)
        hashes[name] = sha(a)
    base_inputs, candidate_inputs = blueprint_inputs(baseline), blueprint_inputs(candidate)
    require(base_inputs.keys() == candidate_inputs.keys(), "Blueprint input/output inventory changed")
    permitted = {MILESTONES, CATALOGUE, *GENERATED}
    for name in base_inputs:
        require(base_inputs[name] == candidate_inputs[name] or name in permitted,
                "Unrelated blueprint file changed: " + name)
    require(originals["meta"].get("sourceAudit") == "evidence/complete-source-audit.json",
            "Unexpected original source-audit path")
    review_bindings = check_source_audit(baseline, candidate, before, after)
    generated = verify_rendered_page(candidate, proposed)
    report = {
        "schema": "jain-first.native-interior-publication-preservation.d032/v1",
        "result": "target-only-publication-preservation-verified",
        "action": ACTION,
        "baseline": str(baseline), "candidate": str(candidate),
        "status_before": before[ACTION]["status"], "status_after": after[ACTION]["status"],
        "original_statement_and_assumptions_preserved": True,
        "ordered_original_prerequisites": NEEDS,
        "peer_nodes_and_source_contracts_unchanged": True,
        **review_bindings,
        "node_count": len(after),
        "edge_count": sum(len(node["needs"]) for node in after.values()),
        "status_counts": dict(Counter(node["status"] for node in after.values())),
        "frozen_reference_and_builder_sha256": hashes,
        "baseline_milestones_sha256": sha(safe(baseline, MILESTONES).read_bytes()),
        "candidate_milestones_sha256": sha(safe(candidate, MILESTONES).read_bytes()),
        "rendered_generation_time": generated,
        "rendered_files_sha256": {name: sha(safe(candidate, name).read_bytes())
                                   for name in sorted(GENERATED)},
        "changed_blueprint_non_evidence_paths": sorted(
            name for name in base_inputs if base_inputs[name] != candidate_inputs[name]),
        "checker_sha256": sha(Path(__file__).read_bytes()),
        "scope": "Metadata, original contract, unchanged peer records and exact ordinary "
                 "builder output only. Evidence directory contents are bound through source/review "
                 "receipts; this is not a full repository-tree comparison, Lean validation, "
                 "independent mathematical acceptance, merge or publication authorization.",
    }
    encoded = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    if args.output is not None:
        output = args.output.resolve()
        require(not output.exists(), "Report output already exists")
        require(not output.is_relative_to(baseline / "blueprint") and
                not output.is_relative_to(candidate / "blueprint"),
                "Do not write a report into either checked blueprint tree")
        require(output.parent.is_dir(), "Report output parent must already exist")
        output.write_text(encoded)
    print(encoded, end="")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, AssertionError, OSError, TypeError) as error:
        print("Publication preservation FAILED: " + str(error), file=sys.stderr)
        raise SystemExit(1)
