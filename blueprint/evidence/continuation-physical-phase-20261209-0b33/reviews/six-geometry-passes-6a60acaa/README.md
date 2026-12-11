# Six geometry passes: bounded evidence review

**The six local strict geometry passes are corroborated. Full phase and equation/phase integration acceptance remain pending.** This review is pinned to source [`6a60acaa384b50fc4dbe03adcc7ce4791d181290`](https://github.com/gexahedron/unit-vector-flows-lean/tree/6a60acaa384b50fc4dbe03adcc7ce4791d181290), the six published pass packets at [`8dab24318b52145eb5969be66c7365ff9269a94c`](https://github.com/gexahedron/unit-vector-flows-lean/tree/8dab24318b52145eb5969be66c7365ff9269a94c/blueprint/evidence/continuation-physical-phase-0b33/local-expanded-be3/passed), and the completed moving-run record at [`f16503f4b5e8ae9edc2b5975a488a798f618c0f6`](https://github.com/gexahedron/unit-vector-flows-lean/blob/f16503f4b5e8ae9edc2b5975a488a798f618c0f6/blueprint/evidence/continuation-physical-phase-0b33/local-expanded-be3/completed-run-1796828725424854296.json).

## Exact source and pass mapping

The packet source, its original pass source, and the current source pin are byte-identical for every row. Full source hashes, Git blob IDs, receipt hashes, packet-file hashes and run bindings are in `review.json`.

| Module | Original pass commit | Diagnostic run | Source SHA256 prefix | Exit / outputs |
|---|---|---|---|---|
| CompactAlignment | [`63e00aafeb80`](https://github.com/gexahedron/unit-vector-flows-lean/commit/63e00aafeb80dcd4c7769185e8e9d1c9297e4cc2) | `1796825993071610166` | `5d33c9742a0b49e3` | 0 / 6 |
| CompactTube | [`61308fbeed90`](https://github.com/gexahedron/unit-vector-flows-lean/commit/61308fbeed90c9589e59504b09ed2929e21b982b) | `1796827576718332137` | `21a0bb3ff1074a81` | 0 / 6 |
| CompactContinuity | [`e777745d0d7d`](https://github.com/gexahedron/unit-vector-flows-lean/commit/e777745d0d7d9f7c78892752fd89dc633ff1e988) | `1796828276002842331` | `395a2b3c35f6c765` | 0 / 6 |
| MovingAlignment | [`c0d11667c07b`](https://github.com/gexahedron/unit-vector-flows-lean/commit/c0d11667c07b310c17fec24e0b65c2e0e3784730) | `1796828725424854296` | `4fa1e6a3a2071eb6` | 0 / 6 |
| MovingTube | [`c0d11667c07b`](https://github.com/gexahedron/unit-vector-flows-lean/commit/c0d11667c07b310c17fec24e0b65c2e0e3784730) | `1796828725424854296` | `1e865dd9b4e8f7ac` | 0 / 6 |
| MovingContinuity | [`c0d11667c07b`](https://github.com/gexahedron/unit-vector-flows-lean/commit/c0d11667c07b310c17fec24e0b65c2e0e3784730) | `1796828725424854296` | `b5dea18eb6b78e3b` | 0 / 6 |

## What was independently checked

All 30 published packet files were read. Every source, receipt and empty compiler-log hash agrees with its binding. All six receipts record the real Lean 4.36 compiler, `-DwarningAsError=true`, `-j1`, `-M4096`, exit zero, stable inputs, and all six required output suffixes. The 30 owned producer-to-consumer hash links among these receipts also agree.

The read-only local rehash covered **127 distinct files, totaling 67,622,471 bytes**, with no mismatch and no change during a read. These include all **36 actual fresh owned output bodies**, **99 distinct recorded direct-input files**, the six actual receipts and six logs, and four actual qualification JSON bodies. Categories overlap where one root's output is another root's input; their counts should not be added. The exact expected and observed hashes are preserved in `actual-local-rehash.json`; `expected-local-files.json` and `rehash.py` preserve the bounded check.

The four qualification bodies match their published SHA256 values. Each lists 3,011 original modules and 34,683 original input/output hashes, and includes its requested root or roots in the fresh compilation order. The three-moving-run completion record reports driver exit zero and the exact final line:

> All requested diagnostic sources passed; shared inputs remain byte-identical.

The reviewer matched that record's source, receipt, driver and gate bindings. The published record preserves the build agent's final tool output; this review did not rerun Lean.

## Freshness and gate review

The exact diagnostic driver has SHA256 `43e80dd1f9431358bd8f16661aef1fbaeb4e87187af350129925e5a493fbce20`. It removes all six requested-root output files before invoking Lean, refuses to overwrite inherited output symlinks, and never satisfies a requested root through its dependency-reuse branch. It records actual compiler dependency/source-dependency paths, checks the direct inputs again after each invocation, and requires all six output files. Before printing its final success line it rechecks the full shared `EXPECTATIONS` map.

The common admission gate has SHA256 `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e`, unchanged from the repository gate. It invokes the real compiler without weakening proof checking or warnings. The 4,096 MiB setting is an explicit resource bound; earlier failures at smaller bounds do not themselves indicate a mathematical defect.

## Acceptance limits

This is a bounded artifact review. The reviewer did **not** independently rehash every member of the 34,683-file borrowed-baseline inventory. The original qualification is driver evidence, supplemented here by four verified metadata bodies and the 99 distinct direct-input files. The published small packets contain qualification indexes; the complete original qualification/output bodies remain necessary for independent cache replay, or those dependencies must be rebuilt.

The diagnostic driver does not run the full contribution CI entry point or the exhaustive full-owner head/axiom audit. These six successes therefore do not establish the **33-owner / 257-head** primary action or the **34-owner / 263-head** integrated action. The verified **12-owner / 49-head** hosted native-core result is separate. This review makes no unconditional Jain-conjecture claim and does not discharge the phase predecessor assumptions or certify uncompiled downstream consumers.

The reviewer did not author these six implementation files or the diagnostic driver, although the reviewer earlier suggested some instance/proof repair strategies and authored other modules in the overall contribution. No source, gate, compiler snapshot or output was modified by this review.
