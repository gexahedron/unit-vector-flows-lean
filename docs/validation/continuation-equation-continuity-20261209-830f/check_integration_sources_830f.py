#!/usr/bin/env python3
"""Independent project/support source identity check; never runs Lean or Git fetch."""
from pathlib import Path
import argparse
import gzip
import hashlib
import importlib.util
import json
import os
import subprocess
import sys

sys.dont_write_bytecode = True


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def record(path):
    return {"path": str(path), "sha256": sha(path.read_bytes()), "bytes": path.stat().st_size}


def save(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    return record(path)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--run", type=int, required=True)
    parser.add_argument("--checkpoint", type=int, required=True)
    parser.add_argument("--previous-run", type=int, required=True)
    parser.add_argument("--expected-head", required=True)
    parser.add_argument("--external-source-run", type=int, default=48285794507)
    ns = parser.parse_args()
    root = Path("/home/agent/jain-830f")
    repo, out = root / "repo", root / "review"
    host = root / f"hosted/run-{ns.run}"
    source = host / "unpacked/source"
    api = json.loads((host / "git-bindings.json").read_text())
    manifest = json.loads((host / "manifest.json").read_text())
    previous = json.loads((root / f"hosted/run-{ns.previous_run}/manifest.json").read_text())
    run = json.loads((host / "run-metadata.json").read_text())
    commit = manifest["source_commit"]
    assert api["commit"] == commit
    assert api["parents"][1] == ns.expected_head == run["head_sha"]
    assert manifest["producer"]["PR_HEAD_SHA"] == ns.expected_head
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0")

    def git(*args):
        return subprocess.check_output(["git", "--no-optional-locks", *args], cwd=repo, env=env)

    body = git("cat-file", "-p", commit).decode().splitlines()
    tree = next(line[5:] for line in body if line.startswith("tree "))
    parents = [line[7:] for line in body if line.startswith("parent ")]
    assert tree == api["tree"] and parents == api["parents"]
    entries = {}
    for line in git("ls-tree", "-r", "-z", commit).split(b"\0"):
        if line:
            meta, path = line.split(b"\t", 1)
            entries[path.decode()] = meta.decode().split()[2]

    inv_path = out / f"checkpoint{ns.checkpoint}-source-inventory-830f.json"
    graph_path = out / f"checkpoint{ns.checkpoint}-import-graph-830f.json"
    raw_path = out / f"checkpoint{ns.checkpoint}-raw-import-header-inventory-830f.json"
    inventory = json.loads(inv_path.read_text())
    expected_graph = json.loads(graph_path.read_text())
    owned = set(manifest["owned_roots"])
    assert len(owned) == 57 and len(inventory) == 3144
    parser_path = repo / "tools/lean/disc_scale_frames_cache_export_2b0b.py"
    assert blob(parser_path.read_bytes()) == entries[str(parser_path.relative_to(repo))]
    spec = importlib.util.spec_from_file_location("source_binding_parser_830f", parser_path)
    parser_module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parser_module)
    rows, mismatches, raw_graph = [], [], {}
    for module, expected in sorted(inventory.items()):
        path = module.replace(".", "/") + ".lean"
        data = ((source if module in owned else repo) / path).read_bytes()
        raw_graph[module] = parser_module.project_imports(data.decode())
        row = {"module": module, "path": path, "owned": module in owned,
               "inventory_sha256": expected, "actual_sha256": sha(data),
               "computed_git_blob": blob(data), "checked_git_blob": entries.get(path),
               "matches_inventory": sha(data) == expected,
               "matches_checked_integration": blob(data) == entries.get(path)}
        rows.append(row)
        if not row["matches_inventory"] or not row["matches_checked_integration"]:
            mismatches.append(row)
    assert not mismatches
    assert {m: sorted(set(v)) for m, v in raw_graph.items()} == expected_graph
    assert canonical(raw_graph) == raw_path.read_bytes()
    paper = "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex"
    data = (repo / paper).read_bytes()
    paper_row = {"path": paper, "sha256": sha(data), "computed_git_blob": blob(data),
                 "checked_git_blob": entries[paper], "matches_checked_tree": blob(data) == entries[paper]}
    assert paper_row["matches_checked_tree"]
    assert sha(data) == "f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e"
    assert manifest["identity"]["compiler_sha256"] == previous["identity"]["compiler_sha256"]
    assert manifest["identity"]["configuration"] == previous["identity"]["configuration"]
    report = {"schema": "independent-complete-project-source-integration-binding-830f/v4",
              "reviewer": "cache_scout", "run_id": ns.run, "expected_head": ns.expected_head,
              "checked_commit": commit, "checked_tree": tree, "checked_parents": parents,
              "independent_api_bindings_sha256": sha((host / "git-bindings.json").read_bytes()),
              "source_inventory": record(inv_path),
              "import_graph": {**record(graph_path), "compiler_derived": False,
                               "actual_source_graph_matches": True,
                               "raw_header_inventory_sha256": sha(canonical(raw_graph)),
                               "parser_sha256": sha(parser_path.read_bytes())},
              "source_counts": {"project": len(rows), "owned_from_original_artifact": len(owned),
                                "inherited_from_rehashed_checkout": len(rows) - len(owned), "mismatches": 0},
              "reported_compiler_matches_previous_packet": True, "configuration_matches_previous_packet": True,
              "source_rows": rows, "mismatches": [], "paper": paper_row,
              "limitations": ["Source-parser graph, not compiler --src-deps.",
                              "Inherited compiled binaries and all external transitive sources are not independently rehashed here.",
                              "Owned bytes come from the original hosted artifact, never mutable proof edits.",
                              "This check establishes source identity only; it grants no compiler, audit, mathematical, or action acceptance."],
              "binding_script": record(Path(__file__)), "acceptance": "source-identity evidence only"}
    full_path = out / f"integration-source-binding-{ns.run}.json"
    save(full_path, report)
    compressed = out / (full_path.name + ".gz")
    with compressed.open("wb") as stream:
        with gzip.GzipFile(filename="", mode="wb", fileobj=stream, mtime=0, compresslevel=9) as writer:
            writer.write(full_path.read_bytes())
    summary = {k: v for k, v in report.items() if k != "source_rows"}
    summary["full_report"] = {**record(full_path), "gzip_path": str(compressed),
                              "gzip_sha256": sha(compressed.read_bytes()), "gzip_bytes": compressed.stat().st_size}
    summary_path = out / f"integration-source-binding-summary-{ns.run}.json"
    save(summary_path, summary)

    refs = json.loads((out / f"support-reference-inventory-{ns.run}.json").read_text())

    def support_rows(mapping):
        result = []
        for path, hashes in sorted(mapping.items()):
            data = (repo / path).read_bytes()
            assert set(hashes) == {sha(data)} and blob(data) == entries[path]
            result.append({"path": path, "actual_sha256": sha(data), "reviewed_sha256": hashes,
                           "computed_git_blob": blob(data), "checked_git_blob": entries[path],
                           "matches_review": True, "matches_checked_integration": True})
        return result

    support = support_rows(refs["sources"])
    policies = support_rows(refs.get("additional_reviewed_policy_files", {}))
    referenced_reviews = support_rows(refs.get("referenced_review_documents", {}))
    reviews = []
    for prefixed_path, expected in sorted(refs["reviews"].items()):
        path = prefixed_path.removeprefix("repo/")
        data = (repo / path).read_bytes()
        assert sha(data) == expected and blob(data) == entries[path]
        reviews.append({"path": path, "sha256": sha(data), "matches_recorded_review": True,
                        "matches_checked_tree": True})
    contracts = []
    for path, expected in sorted(refs["current_contract_documents"].items()):
        data = git("show", ns.expected_head + ":" + path)
        assert sha(data) == expected and blob(data) == entries[path]
        current_refs = refs.get("reviewed_current_contract_documents", {}).get(path, {})
        assert not current_refs or set(current_refs) == {sha(data)}
        row = {"path": path, "actual_sha256": sha(data), "expected_current_sha256": expected,
               "computed_git_blob": blob(data), "checked_git_blob": entries[path],
               "matches_exact_checked_tree": True, "matches_current_document": True,
               "historical_reviewed_sha256": refs["reviewed_contract_documents"][path],
               "current_reviewed_sha256": current_refs, "current_review_hashes_match": True}
        revision = refs.get("intentional_contract_document_revisions", {}).get(path)
        if revision:
            assert revision["after_sha256"] == sha(data)
            row["intentional_document_revision"] = revision
            row["historical_before_binding"] = "Previously authenticated published support review; current documentation is distinguished from the historical review."
        else:
            assert set(refs["reviewed_contract_documents"][path]) == {sha(data)}
        contracts.append(row)
    lock = json.loads((source / "lake-manifest.json").read_text())
    revision = next(x["rev"] for x in lock["packages"] if x["name"] == "mathlib")
    assert revision == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
    external = []
    for path, expected in sorted(refs["external"].items()):
        local = root / f"hosted/run-{ns.external_source_run}/source-support/external/mathlib" / path
        data = local.read_bytes()
        assert set(expected) == {sha(data)}
        external.append({"path": path, "retrieved_sha256": sha(data), "reviewed_sha256": expected,
                         "matches_review": True, "revision": revision,
                         "source_url": f"https://api.github.com/repos/leanprover-community/mathlib4/contents/{path}?ref={revision}",
                         "binding": "Pinned external mathlib source, not a file in the project integration tree.",
                         "provenance": f"Rehashed exact-revision bytes independently fetched during run {ns.external_source_run} review; current lock pins the same revision.",
                         "local_path": str(local)})
    support_report = {"schema": "independent-original-support-integration-binding-830f/v7",
                      "reviewer": "cache_scout", "run_id": ns.run, "checked_commit": commit,
                      "checked_tree": tree, "full_project_source_binding_report_sha256": sha(full_path.read_bytes()),
                      "source_count": len(support), "external_count": len(external), "source_drift": [],
                      "support_sources": support, "external_support_sources": external,
                      "review_documents": reviews, "review_documents_not_in_checked_tree": [],
                      "referenced_review_documents": referenced_reviews, "contract_documents": contracts,
                      "contract_document_unexplained_drift": [], "additional_reviewed_policy_files": policies,
                      "excluded_owned_historical_support_references": refs["excluded_owned_support_references"],
                      "binding_script": record(Path(__file__)), "acceptance": "support-source identity only"}
    support_path = out / f"support-source-binding-{ns.run}.json"
    save(support_path, support_report)
    print(json.dumps({"full_report": record(full_path), "compressed": record(compressed),
                      "summary": record(summary_path), "support_report": record(support_path),
                      "source_counts": report["source_counts"], "support_count": len(support),
                      "external_count": len(external), "review_document_count": len(reviews),
                      "contract_count": len(contracts), "additional_policy_count": len(policies)}, indent=2))


if __name__ == "__main__":
    main()
