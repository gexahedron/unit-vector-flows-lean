#!/usr/bin/env python3
"""Source-only planner for the unchanged official external-cache bootstrap.

This file deliberately has no compiler/build entry point. The later namespace
gate checks the planning graph with the pinned Lean import-header parser.
"""
import argparse
import json
import original_receipts as legacy
from ci_common import guard, require, REPO, BUILD, TOOLCHAIN, SCRIPTS, SPEC, compiler_environment, write_json


def initialize():
    legacy.initialize(REPO, TOOLCHAIN, json.loads((SCRIPTS / "original-producer-scope.json").read_text()),
                      SCRIPTS / "transitive-source-replay-policy.json", compiler_environment())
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
