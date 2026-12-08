#!/usr/bin/env python3
"""Source-only planner for the unchanged official external-cache bootstrap.

This file deliberately has no compiler/build entry point. The later namespace
gate checks the planning graph with the pinned Lean import-header parser.
"""
import argparse
import json
import original_receipts as legacy
from historical_recipes import HistoricalRecipeAuthority
from ci_common import guard, require, REPO, BUILD, TOOLCHAIN, SCRIPTS, SPEC, compiler_environment, write_json, sha


_ORIGINAL_RECEIPT_MEMORY_MIB = legacy.receipt_memory_mib


def initialize():
    legacy.receipt_memory_mib = _ORIGINAL_RECEIPT_MEMORY_MIB
    legacy.initialize(REPO, TOOLCHAIN, json.loads((SCRIPTS / "original-producer-scope.json").read_text()),
                      SCRIPTS / "transitive-source-replay-policy.json", compiler_environment())
    authority = HistoricalRecipeAuthority(
        legacy, SCRIPTS / "historical-recipes.json",
        expected_sha256="9ff83f0625da9cd267da01e9cddc64e2b09363905556d993fd1bd831914dcecb",
        expected_current_proof=SPEC["source_commit"],
    )
    require(sha(SCRIPTS / "expected-sources.json") == authority.table["current_expected_sources_sha256"]
            and sha(SCRIPTS / "public-snapshots.json") == authority.table["public_snapshots_sha256"],
            "Historical recipe table differs from frozen scope/public evidence")
    legacy.historical_recipe_authority = authority
    legacy.receipt_memory_mib = authority.receipt_memory_mib
    return legacy


def main():
    guard()
    parser = argparse.ArgumentParser()
    parser.add_argument("--plan", action="store_true", required=True)
    parser.add_argument("targets", nargs="+")
    args = parser.parse_args()
    require(set(args.targets) == set(SPEC["targets"]) and len(args.targets) == len(set(args.targets)),
            "Planner targets differ from frozen owned roots")
    nodes = initialize().closure(args.targets)
    write_json(BUILD / "closure.json", {m: {k: str(v) if k in ("source", "output", "root") else v
                                           for k, v in node.items()} for m, node in sorted(nodes.items())})


if __name__ == "__main__":
    main()
