#!/usr/bin/env python3
"""Bounded, read-only source and exact-variant discovery for native interior charts.

This program does not install a namespace, invoke Lean, or grant cache/proof
acceptance.  It preserves the exact candidate recipes needed for a separate
physical/source/provenance qualification.  In particular, it does not merge
source-identical modules whose compiled companion bytes differ.
"""
from __future__ import annotations

import argparse
from collections import Counter, deque
import hashlib
import json
from pathlib import Path
import re
import resource
import sqlite3

PREFIX = "JainFirst.Unconditional.NativeInteriorCharts."
STAGE = PREFIX + "StageClass"
CLASS = PREFIX + "ClassOpen"
SQUARE = "JainFirst.Floer.CompactControlledSquareHomotopy"
FRESH = ["JainFirst.Floer.CompactControlledEmbeddedRetracts", CLASS, STAGE]
SUFFIXES = (".olean.private", ".olean.server", ".ir.sig", ".olean", ".ilean", ".ir")
NATIVE_DB = Path("/workspace/library-files/jain-ba51-current-cache-recovery/native-candidates.sqlite3")
NATIVE_DB_SHA = "83a253f2ba62d7051abbbe03801f7491172053a0b8bb9e9e8835c5f6728e2ad4"
OLD_DB = Path("/workspace/library-files/jain-d032-local/old-cohort-extra-transfer/imported-byte-qualification-stream.sqlite3")
CHART_DB = Path("/home/agent/jain-d032/build/1796838442383016888/selected-inputs.sqlite3")
CHART_DB_SHA = "eba8b355ba75173964560b894fd2c65b0701d79c4d0904d812914320950f87ae"
SQUARE_RUN = Path("/home/agent/jain-d032/build/1796833567788326010")
PLAN = Path("/home/agent/jain-d032/cache-survey/targeted-cohort-plan-d032.json")
SOURCE_COUNTS = {CLASS: 1055, STAGE: 2176}
SOURCE_DIGESTS = {
    CLASS: "018e43a58c46703fea6bb59d153fdd33b255a6f4d5eb01e53a4ac951244eb0ba",
    STAGE: "9980d84d06deae5a04fda89182ff7f1b66067e5547e826bcdd9d4b8031272311",
}


def sha(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def canonical(value) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def open_db(path: Path):
    connection = sqlite3.connect("file:" + str(path) + "?mode=ro", uri=True)
    connection.execute("PRAGMA cache_size=-2048")
    return connection


def source_closure(repo: Path, roots):
    result = {}

    def visit(module):
        if module in result:
            return
        path = repo.joinpath(*module.split(".")).with_suffix(".lean")
        data = path.read_bytes()
        result[module] = hashlib.sha256(data).hexdigest()
        # This is the original current driver's import parser, including meta
        # `import all`. The saved closure count/digest is checked independently.
        for dependency in re.findall(
                r"(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)",
                data.decode()):
            if dependency.startswith("JainFirst."):
                visit(dependency)

    for root in roots:
        visit(root)
    return result


def split_project(path):
    if "/JainFirst/" in path:
        tail = path.split("/JainFirst/", 1)[1]
    elif path.startswith("JainFirst/"):
        tail = path.removeprefix("JainFirst/")
    else:
        return None
    for suffix in SUFFIXES:
        if tail.endswith(suffix):
            return "JainFirst." + tail[:-len(suffix)].replace("/", "."), suffix
    return None


def project_tuples(files):
    result = {}
    for path, digest in files.items():
        key = split_project(path)
        if key:
            result.setdefault(key[0], {})[key[1]] = digest
    return result


def candidate(connection, module):
    row = connection.execute(
        "SELECT payload FROM candidates WHERE module=?", (module,)).fetchone()
    return json.loads(row[0]) if row else None


def outputs(record, module):
    result = project_tuples({p: v["sha256"] for p, v in record["artifacts"].items()})[module]
    if set(result) != set(SUFFIXES):
        raise ValueError("Incomplete candidate six-tuple: " + module)
    return result


def sql_outputs(connection, module):
    return dict(connection.execute(
        "SELECT suffix,sha FROM outputs WHERE module=?", (module,)))


def write(path: Path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path("/home/agent/jain-d032/repo"))
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_AS, (192 * 1024**2, 192 * 1024**2))
    if sha(NATIVE_DB) != NATIVE_DB_SHA or sha(CHART_DB) != CHART_DB_SHA:
        raise ValueError("A sealed candidate/input database changed")
    native, old, chart = map(open_db, (NATIVE_DB, OLD_DB, CHART_DB))
    original_plan = json.loads(PLAN.read_bytes())
    stage_sources = source_closure(args.repo, [STAGE])
    for root in (CLASS, STAGE):
        current = source_closure(args.repo, [root])
        digest = hashlib.sha256(canonical(current)).hexdigest()
        if (len(current) != SOURCE_COUNTS[root] or digest != SOURCE_DIGESTS[root]
                or digest != original_plan["roots"][root]["closure_source_hashes_sha256"]):
            raise ValueError("Original target source closure changed: " + root)

    square_records = json.loads((SQUARE_RUN / "strict-results.json").read_bytes())["records"]
    square = next(row for row in square_records if row.get("module") == SQUARE)
    if not (square["status"] == "passed" and square["exit_code"] == 0
            and square["inputs_stable"] and square["source_sha256"] == stage_sources[SQUARE]):
        raise ValueError("The separate current SquareHomotopy receipt is not a stable success")
    square_outputs = project_tuples(square["outputs_sha256"])[SQUARE]
    if set(square_outputs) != set(SUFFIXES):
        raise ValueError("SquareHomotopy lacks a complete output tuple")

    selected = {}
    missing = []
    origin_counts = Counter()
    for module, source_hash in stage_sources.items():
        if module == SQUARE:
            selected[module] = square_outputs
            continue
        row = candidate(native, module)
        if row is None:
            missing.append(module)
            continue
        if row["source_sha256"] != source_hash:
            raise ValueError("Candidate source differs: " + module)
        selected[module] = outputs(row, module)
        origin_counts[json.dumps(row["provenance"], sort_keys=True)] += 1
    if set(missing) != set(FRESH) or len(selected) != 2173:
        raise ValueError("Unexpected source frontier: " + repr(missing))

    project_edges = 0
    conflicts = []
    absent_imports = []
    incomplete = []
    seed_names = set(original_plan["roots"][STAGE]["fresh_modules"]) - set(FRESH) - {SQUARE}
    seed_files = 0
    for module in selected:
        if module == SQUARE:
            imported = square["imports_sha256"]
        else:
            row = candidate(native, module)
            imported = row["import_artifacts_sha256"]
            if module in seed_names:
                for item in row["artifacts"].values():
                    if sha(Path(item["path"])) != item["sha256"]:
                        raise ValueError("Seed output differs: " + item["path"])
                    seed_files += 1
        for dependency, wanted in project_tuples(imported).items():
            project_edges += 1
            if set(wanted) != set(SUFFIXES):
                incomplete.append({"module": module, "dependency": dependency})
            if dependency not in selected:
                absent_imports.append({"module": module, "dependency": dependency})
            elif selected[dependency] != wanted:
                conflicts.append({"module": module, "dependency": dependency,
                                  "differing_suffixes": [s for s in SUFFIXES
                                      if selected[dependency].get(s) != wanted.get(s)]})

    contribution = json.loads((args.repo / "ci/lean/contributions/native-interior-charts-d032.json").read_bytes())
    full_sources = source_closure(args.repo, contribution["roots"] + contribution["audits"])
    common = identical = 0
    old_conflicts = []
    for module, source_hash in full_sources.items():
        row = candidate(native, module)
        if row is None or row["source_sha256"] != source_hash:
            continue
        before = sql_outputs(old, module)
        if not before:
            continue
        after = outputs(row, module)
        common += 1
        if before == after:
            identical += 1
        else:
            old_conflicts.append({"module": module, "differing_suffixes": [
                suffix for suffix in SUFFIXES if before[suffix] != after[suffix]]})

    chart_same, chart_conflicts, chart_outside = [], [], []
    for (module,) in chart.execute("SELECT DISTINCT module FROM outputs"):
        if module not in selected:
            chart_outside.append(module)
        elif sql_outputs(chart, module) == selected[module]:
            chart_same.append(module)
        else:
            current = sql_outputs(chart, module)
            chart_conflicts.append({"module": module, "differing_suffixes": [
                suffix for suffix in SUFFIXES if current[suffix] != selected[module][suffix]]})

    # Check that every source byte and sealed database still has the identity
    # observed before discovery. No process or compiler is started here.
    if source_closure(args.repo, [STAGE]) != stage_sources or sha(NATIVE_DB) != NATIVE_DB_SHA:
        raise ValueError("Input changed during source/variant discovery")
    if sha(CHART_DB) != CHART_DB_SHA:
        raise ValueError("ChartIndex input database changed")
    result = {
        "schema": "native-interior-current-cohort-planning-review-d032/v1",
        "acceptance": "none; source/variant discovery only",
        "native_database_sha256": NATIVE_DB_SHA,
        "chart_index_selected_database_sha256": CHART_DB_SHA,
        "target_plan_sha256": sha(PLAN),
        "recipe_sha256": sha(Path(__file__)),
        "source_closures": {root: {"modules": SOURCE_COUNTS[root], "sha256": SOURCE_DIGESTS[root]}
                            for root in SOURCE_COUNTS},
        "selected_project_modules": len(selected), "fresh_frontier": sorted(missing),
        "original_candidate_provenance_counts": dict(origin_counts),
        "current_square_receipt_sha256": sha(SQUARE_RUN / "strict-results.json"),
        "project_import_six_tuples": project_edges,
        "incomplete_project_tuples": incomplete,
        "missing_project_variants": absent_imports,
        "internal_project_variant_conflicts": conflicts,
        "seed_modules": len(seed_names), "seed_companions_rehashed": seed_files,
        "full_action_source_modules": len(full_sources),
        "old_current_overlap": {"common_modules": common, "identical_tuples": identical,
                                "different_tuples": old_conflicts},
        "chart_index_overlap": {"identical": chart_same, "different": chart_conflicts,
                                "outside_newer_stage_context": chart_outside},
        "remaining_gates": ["all selected physical outputs", "actual external imported bytes",
                            "original authenticated source/import/provider records"],
        "max_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    }
    write(args.output, result)
    print(json.dumps({"output": str(args.output), "sha256": sha(args.output),
                      "selected_modules": len(selected), "fresh_modules": len(missing),
                      "internal_conflicts": len(conflicts), "missing_variants": len(absent_imports),
                      "old_overlap_conflicts": len(old_conflicts),
                      "chart_overlap_conflicts": len(chart_conflicts),
                      "max_rss_kib": result["max_rss_kib"], "acceptance": "none"}))


if __name__ == "__main__":
    main()
