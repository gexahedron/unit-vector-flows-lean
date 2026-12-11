# Independent post-migration mathematical metadata review

Reviewer: agent `proof_reduction`, 11 December 2026. Baseline: `296399ffdbcb2ce08c22402f3445d361d966273c`. I independently read the migrated JSON and the baseline Git objects, recomputed the whole dependency relation, checked the complete surviving contracts and exact inherited premises, and checked the archive/source-audit bindings. I did not run or modify the migration and did not edit the previously pinned integration review.

## Decision

**PASS.** The migration implements exactly the eight mathematically accepted retirements, retains every other original mathematical prerequisite, and preserves the original selected objects and outstanding contracts. There is no added action, status promotion, hidden replacement operator, weakened surviving statement, lost full-class premise or removed analytic producer.

Reviewed active graph SHA-256: `c5a152413f9bf1e1f33d236cfb846ccda3799ccdf6790c1686118941d7e32b06`.

Reviewed `spec.json` SHA-256: `dbbd26e2d934c57065c2bb6d296bb64ff9630709de3108fa614114d928d215ca`.

## Exact accounting and reachability

The old graph has 678 nodes: 606 proved, 71 Open and one Conditional. The migrated graph has 670 nodes: 606 proved and 64 Open. Exactly the eight IDs in the reviewed spec are removed; no ID is added. The number of unfinished actions therefore falls from 72 to 64. Edges change from 1654 to 1620 through the reviewed substitutions and removal of transitively redundant direct edges.

I independently computed transitive prerequisite sets for every node in both graphs. For EVERY surviving node n,

`ancestors_after(n) = ancestors_before(n) minus the eight retired IDs`.

Both dependency graphs are acyclic, every referenced prerequisite exists, and every one of the 670 active nodes belongs to the full prerequisite closure of the final proof root. Thus direct-edge simplification has removed no remaining producer from any consumer's proof cone.

Exactly seven surviving nodes change, as specified:

- `collar-coverage--disc-physical-jets`;
- `collar-coverage--disc-coverage`;
- `pair-square--local-height-curvature`;
- `cylindrical-comparison--identify-end-complexes`;
- `joint--edge-comparison`;
- `continuation-homotopies--end-breaking-uniform-frames`;
- `continuation-homotopies--end-breaking-physical-jets`.

For all 670 surviving nodes I compared the entire record after excluding only `needs` and `evidence`. Every remaining field is exactly unchanged. In particular titles, statements, assumptions, statuses, witnesses, original conditional records, files, groups and paper bindings are preserved. All nodes on the explicit preservation list remain at their original statuses.

## Same original operators and chosen witnesses

The entire `meta.derivedWitnessBindings` value is identical to baseline, including the one original homotopy relative parameter, the canonical continuation operator and the chosen cofinal collar families. In particular, `canonicalContinuationOperator` retains the complete distinct native input/output carriers, whole index-zero fibre, original installed weight, literal count matrix, `mulVecLin` definition and original selected witness scope. No surrogate finite carrier, independently supplied linear map, new parameter choice or changed character was introduced by the migration.

The three finite-count consumers cite the already merged checked source and the exact reviewed native application table. The original independent-end-complex identification remains Open, with its original statement and assumptions. The separate homotopy physical-jets actions remain Open; their unfinished product-geometry adapter is not counted as a reduction.

## Full raw-disc premise survives verbatim

The spec's inherited premise is exactly equal to the original Conditional node's complete `conditionalOn` record. Its full hypothesis string, including the separate signed labelled `hclass/classAddition` input and unchanged common range, occurs verbatim in the evidence of all three intended active targets:

- the original disc-physical-jets producer;
- the original disc-coverage consumer;
- the local-height-curvature consumer reached through the retired compactification wrapper.

The same complete string, original source ID, producer ID and target ID are also recorded in `meta.proofReduction980c.inheritedConditionalPremises`. Thus the zero Conditional-node count does not hide a claim that jets, area or finite energy prove the full class input. The existing premise remains explicit wherever its accepted application is used.

## Canonical sigma frame choice is active and its original contract remains

The exact reviewed `spec.constructionChoices` text is present in the active uniform-frames evidence and in the reduction metadata. It chooses `relativeMovingTube W forward S_R tau0 (tau0+sigma)` at this still-unconstructed existential producer, keeps the original completed state source and weighted norm, uses the actual inverse frame and original restored center offset, and records the all-target tail identity and compact smooth-gauge bounds. It does not assert that every abstract boundary-compatible frame has this form.

The uniform-frame statement, assumptions, status, witness fields and files are exactly unchanged; its status is Open. Its direct prerequisite list is shortened because some old edges are transitive, but all original prerequisites remain in its ancestor set. For example:

- original preglue: uniform-frames -> preglue-error -> preglue;
- original parameter sections: uniform-frames -> preglue-error -> parameter-unbroken-convergence -> parameter-sections;
- original common weight: uniform-frames -> preglue-error -> parameter-chain-index-identity -> continuation-analysis--fredholm -> common-weight.

The full original phase, inverse, nonlinear, continuity and uniformity tasks remain reachable and unchanged. Finite-energy deduction does not promote any of them or claim physical-jet/energy convergence.

## Archives, catalogue and source evidence

The history file preserves the complete original node records for every retired and changed node. Its saved old metadata equals the complete baseline metadata, and every saved old source-audit contract equals the baseline contract. All eight retirement decisions are `preserve-only`. The catalogue retains every removed node's original record, while every active catalogue record equals the corresponding migrated active node.

The active mathematical-reference and source-audit key sets both equal the exact 670 active IDs. Every active source-audit node digest matches its migrated node using the unchanged repository digest function. All reviewed new source-check records occur in the appropriate changed consumer. Every bound source SHA-256 in the audit matches the actual source file. The generic finite-count implementation and audit retain their separately accepted hashes.

The original graph builder/template and Lean CI/gate implementation are byte-for-byte unchanged from baseline. This review therefore does not depend on weakened validators or changed acceptance checks.

## Scope

This report completes the mathematical dependency/contract part of post-migration acceptance. It does not claim a new end-to-end Lean proof or acceptance of any remaining Open geometry. Frozen node geometry, rendered HTML and the rebuilt paper are separately checked by the other reviewer and the parent. The earlier eight-action mathematical integration review remains unmodified and its migration-pinned hash is preserved.
