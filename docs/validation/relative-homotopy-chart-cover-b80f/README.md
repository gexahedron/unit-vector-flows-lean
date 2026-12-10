# Relative homotopy chart cover: accepted supporting theorem

## Result and current proof scope

Given the actual local chart family, with its residual, full physical readout and original domain, the checked theorem extracts a countable subfamily preserving those same supplied functions and the literal native point `(tau, c, u.map)`.

The two applications in [Aggregate.lean](../../../JainFirst/Unconditional/RelativeHomotopyChartCover/Aggregate.lean) are:

- `JainFirst.Unconditional.RelativeHomotopyChartCover.ordinary_allStages_countableNativeJointZeroCover`
- `JainFirst.Unconditional.RelativeHomotopyChartCover.retainedMoving_allStages_countableNativeJointZeroCover`

| Application | Required problems covered | Retained relative parameter |
| --- | --- | --- |
| Ordinary | Every stage, including the empty and final stages, and every ordered pair of complete original chords | The original full `HilbertParameters` space |
| Moving | Every proper stage with the distinguished edge not yet replaced, both directions, and every ordered pair of full chords on the same starting graph | The original product of two `HilbertParameters` spaces |

Both results select a countable subset of the original tagged chart indices. They preserve one supplied weight, the actual comparison members and parameters, the complete endpoints, the supplied residual and domain, and the entire compactified native map. The conclusion includes original-domain membership and equality of the original residual to zero.

### Remaining analytic input

The accepted result is a conditional supporting topological deduction. The genuine `continuation-analysis--parameter-sections` producer must still construct `OriginalWeightedCharts` and `LocalChartsAtPositiveSolutions`. It must also identify the supplied residual, readout and domain with the genuine analytic section and tube construction. Universal quantification over these functions does not perform that identification.

The chart contract requires a homeomorphism from the whole local source zero set onto an open neighborhood in the fixed native topology, preserving all three readouts. Smoothness of an arbitrary residual, or a setwise correspondence alone, does not establish that contract. Smooth-core membership, membership of a designated moving-neck neighborhood and weak-to-strong recovery remain properties of the analytic producer.

The theorem covers positive neck. It does not construct zero-neck or broken-limit analytic charts, nor prove common-parameter genericity from a heterogeneous countable union.

## Why countability follows

The native topology is defined before choosing any charts. Its points retain the geometric parameter, the full relative parameter and the complete compactified map, with the inherited product and compact-open topologies. The source proves second countability for the actual compact and moving carriers.

A supplied local zero homeomorphism can then be restricted to positive neck while preserving its original source values. Its image is open in the same native topology. Second countability gives a countable subcover. The proved finiteness of the actual stage and full-chord-pair carriers combines these covers without assuming that there are finitely many strips.

The weighted state remains `StripW1p delta planes 4`, and the target remains `StripLp 4`. The only source-coordinate rearrangement is the canonical homeomorphism between `((w,t),c)` and `(w,(t,c))`. The `OriginalZeroChart` type indexes the original residual, readout and domain externally; its conversion to the joint chart uses their literal composites and preimage, without selecting replacement functions.

## Accepted compiler and audit evidence

The actual compiled source is `eee48a87cfaa0058eb363337e95fc68340d22c84`, tree `93f3e966cd4291d6e32ec68989d43f1e39d4e8a9`. Its proof and controller bytes agree with primary source `ab311672072bebaedd21519c75c714dcd384c08d`; the only added file is the owned validation workflow.

- [Original successful fresh run 48494837910, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48494837910)
- [Original evidence-reception run 48497791914, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48497791914)
- [Independent mathematical acceptance](accepted-eee48/acceptance.json)
- [Independent original receipt and byte review](accepted-eee48/receipt-review.json)
- [Authenticated aggregate and carrier review](accepted-eee48/scoped-aggregate-review.md)
- [Full semantic inventory](accepted-eee48/reviews/full-semantic-inventory.json)

| Check | Accepted result |
| --- | --- |
| Fresh roots | All 11 explicit roots: 10 implementations and the audit |
| Compiler | Pinned Lean 4.36.0 on Linux; warnings treated as errors |
| Required public heads | 64: 43 theorems, 17 definitions, 2 structures and 2 constructors |
| Full declaration-origin audit | 270 declarations in 10 implementation modules; 157 exported and 113 private |
| Definition and constructor inspection | All 17 complete definition bodies and both constructor types |
| Recursive axioms | Only `propext`, `Classical.choice` and `Quot.sound`; no originating axiom declarations |
| Original owned records retained | All 11 fresh logs, all 66 compiled artifact parts and all four original build receipts |

The independent review checked all 88 retained member bodies, source and compiler pins, fresh output dependencies, the complete original audit and the mathematical statements. The authenticated audit is byte-bound to the same complete 362-record group in the original hosted log. Original producer fields and receipts have not been rewritten.

The original direct-import fingerprints cover direct header imports and their artifact companions. The separate inherited record contains 19,409 materialized project artifact entries. These are recorded with their actual scopes, rather than described as a complete transitive package/runtime inventory.

## Blueprint and manuscript integration

While this contribution was being checked, PR #233 retired the standalone `continuation-analysis--parameter-chart-cover` action and inlined countability into the regularity argument. This contribution preserves that pruning and the exact original Open catalogue/history record. It adds checked supporting source and evidence; it does not restore the action, promote another action, or claim another decrease in the active unfinished count.

The source integration was prepared against main `82ac107abaf37ef4eb8740863f12d5bd90cf1bfd`. Every entry of that main tree is preserved. The original dependencies, toolchain, package configuration and controllers are unchanged. The seven later added Lean modules are absent from the actual direct-import records and the broader materialized project namespace. The final structural review records the concrete source/evidence tree and actual producer/main ancestry.

No mismatch was found with the reviewed paper. The manuscript uses the global relative parameter spaces; bounded balls enter later uniform-curvature and selection arguments. This contribution leaves the paper and all blueprint, catalogue and frozen-layout files unchanged.

The earlier `plan.md`, `local-diagnostic.json` and `review-original-contract.md` are historical records of the initial claim and partial checks. This README and the accepted evidence supersede their prospective Open-to-Conditional publication wording. Earlier failed-run records and disabled publication experiments remain on the dedicated evidence branch and are not mathematical acceptance.

## Reconstruct and inspect the exact preserved evidence

The chunk packet retains the original compact receiver ZIP, including all five transport outputs. The ZIP is exactly 9,319,079 bytes with SHA256 `a3cbcd4e40482204942d0ebb7cf39ccc31e966aa233577c0057a1b55a95b68a4`. Its inner original evidence archive is 9,242,290 bytes with SHA256 `11c05fda911a0c4908fdcf333760614d23215cc2797471306defa928eb9f3cf4`.

From the repository root, on Linux with Python 3:

```sh
b80f_evidence_dir=docs/validation/relative-homotopy-chart-cover-b80f/accepted-eee48
b80f_output_dir=$(mktemp -d)
python3 "$b80f_evidence_dir/bounded-artifact-chunks.py" join \
  "$b80f_evidence_dir/packet" "$b80f_output_dir/receiver.zip"
python3 "$b80f_evidence_dir/inspect-compact-eee48.py" \
  --zip "$b80f_output_dir/receiver.zip" \
  --consumer-metadata "$b80f_evidence_dir/provider/consumer-metadata.json" \
  --out "$b80f_output_dir/verified"
```

The join checks every chunk and the complete ZIP digest. The inspector authenticates and extracts the bounded original packet without invoking Lean or altering a source checkout. The unchanged original records are under `verified/original/runs/1796887860160417944/`, including `logs/JainFirst.Unconditional.RelativeHomotopyChartCover.Audit.log`, `plan.json`, `summary.json`, `strict-results.json`, `strict-inherited.json` and fresh compiled parts.

The separate preserved complete job log and its original timestamps remain available under `successful-eee48/original-job-log-gzip/`. Transport verification and compiler success are recorded separately from the independent mathematical acceptance.
