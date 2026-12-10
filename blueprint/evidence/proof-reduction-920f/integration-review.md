# Independent integration review — corrected proof reduction 920f

Reviewed 10 December 2026 against current checkout/main `c20e46f64a5e43459fbe78bf68847610b2a07e14`. This supersedes the earlier ten-retirement mathematical approval. No active graph or Lean source was edited by this review.

## Decision

The **nine corrected retirements** pass independent mathematical review, subject to the source-reference precision fixes below and validation of the final edited migration specification. The recovered-index-one retirement is withdrawn and that action must remain Open.

An independent in-memory graph simulation from `git show c20e46f:blueprint/milestones.json`, recursively substituting exactly those nine deductions, gives:

| Measure | Before | After | Change |
|---|---:|---:|---:|
| Active actions | 697 | 688 | -9 |
| Open | 82 | 80 | -2 |
| Conditional | 11 | 4 | -7 |
| Proved | 604 | 604 | 0 |
| Unfinished (Open + Conditional) | 93 | 84 | -9 |
| Dependency arrows | 1,740 | 1,695 | -45 |

Every surviving node keeps exactly its original ancestor set minus the nine retired nodes. All surviving statements, assumptions, statuses and other contract fields are unchanged. The graph remains exactly the chosen target's prerequisite closure; no cycle or new obligation is introduced. This is a genuine active-proof reduction, without a status promotion or fresh Lean acceptance.

The simulation corrected the then-current old spec **in memory only**, by removing `continuation-maps--breaking-recovered-index-one` from the retirement map. The final on-disk spec must use the current baseline, nine retirements, four surviving consumers and the corrected counts before migration. Its final identities and dry/application results still need to be recorded by the root.

Independent simulation output, current baseline identity and all added source hashes are in `/tmp/920f-corrected-integration-simulation.json`.

## Exact accepted scope

The nine retirements are the five same-C recovery deductions in the revised fixed-K note, the three exact accepted universal deductions in the additional-Conditional note, and the original H weight-constancy deduction:

- Open fixed-K pointwise physical equation.
- Conditional fixed-K smooth recovery, finite energy, physical jets, energy convergence, limit uniqueness, value uniqueness and whole-square preglue closeness.
- Open H parameter weight constancy.

The fixed-K equation uses the same restored zero, generally nonzero offset, arbitrary original coefficients, smooth coordinate representative and the generic classical-equation theorem; no new native datum or frame is selected. The seven Conditional statements already have exact accepted all-nine or universal family deductions. Their unchanged still-unfinished geometric input constructions remain active.

The H deduction uses the original parameter-section physical readback, original fixed coefficient labels and original local topology. Its radial reference-tube homotopy followed by a fixed-clock planar gauge homotopy fixes both complete chord paths. It assumes no native-solution path or joint varying-neck compactified continuity, including at the relative boundary tau=0.

## Withdrawn recovered-index shortcut

The previous proposal to retire `continuation-maps--breaking-recovered-index-one` incorrectly identified the coefficient polygon class with the finer collared/capped class used by the K chain-index identity. The exact source audit does not justify that identification.

`ContinuationCollaredClass/ActualTransverseCorrection.lean:129` defines `actualCollaredClass` with the outgoing graph lower label `cobordismFixedBoundaryLower W.outgoingProfile L`. `SelectedClassApplication.lean:111` identifies capped-window classes with this collared class and its explicit end corrections, in the same graph-labelled module. `ClassDifference.lean` cancels matching endpoint corrections within that module.

`ContinuationMovingCoefficientLabels/OriginalContract.lean`, `retainedK_originalClass`, instead identifies the installed coefficient class with the physical signed square using the enlarged fixed lower label `movingCoefficientLower`. Its lower support permits arbitrary planar profiles; `Geometry.lean` proves containment of every physical profile. That is sufficient for the H character-weight argument, but supplies no equality reflection to the graph-labelled relative module.

No accepted theorem identifying these exact classes under an injective label map, or proving that the relevant kernel has zero geometric Maslov evaluation, was found. Consequently coefficient-class addition is not yet a premise of the collared/capped chain-index formula. Retiring recovered-index-one would hide a new adapter under an existing producer. Keep the action's original Open status, exact statement and preglue-index/perturbation/retained-chart route. The corrected graph does so. The other nine deductions do not use this inference.

The old ten-retirement simulation (687 actions / 83 unfinished) was a graph-mechanics check of an invalid mathematical retirement. It is superseded and earns no reduction credit. The explicit correction is also preserved in the revised fixed-K note.

## Four surviving consumers

Because the recovered-index action survives, it also consumes three of the removed recovery statements. Exactly **four** surviving records therefore need dependency/evidence updates, not three:

| Consumer | Reduced direct prerequisites after removing redundant edges |
|---|---|
| `capped-weights--continuation-coherent-class-addition` | Original coherent corrections |
| `continuation-maps--breaking-recovered-index-one` | Original coherent corrections |
| `continuation-maps--breaking-coverage` | Recovered-index-one; coherent class addition; proper ray; escape from unique limits; phase normalization; nearby coordinates; native-zero readback |
| `continuation-homotopies--weighted-boundary` | Original sewing weights; coherent continuation class addition; identity face count; composition coverage; end-breaking coverage; autonomous continuation weights |

These are short direct arrays after transitive reduction. All original frame, phase, inverse, native realization, regularity, chain-index, section/topology and coefficient-label suppliers remain as transitive ancestors. The source checks and retirement mapping must explicitly record each deduction's inputs even where redundant direct arrows are removed. The recovered-index record receives only recovery-supplier evidence; its index construction remains unfinished.

## Migration implementation

The reviewed migration implementation is sound for this graph substitution once its spec is corrected:

- It compares integration-parent metadata, source audit and locked layout bytes with the pinned 40-character baseline SHA.
- It verifies every retirement's existence, original status, review and existing suppliers, and rejects substitution cycles.
- It requires changed surviving consumers to equal the reviewed consumer set exactly. This must now be the four IDs above.
- It checks every surviving ancestor set before and after direct-edge reduction, the complete target closure, exact status counts and unchanged surviving contract fields.
- It archives full old retired and consumer records, source-audit contracts, decisions, references, metadata identities and geometry, including all Conditional hypothesis text.
- It updates catalogue, active milestones, decisions, math references, source audit, area membership and frozen layout/lock together.
- It preserves old source-audit identities and records newly bound accepted theorem sources; source checks must remain pinned to the current integration parent.
- It checks the unchanged validators, templates, router and Lean controllers against baseline bytes and again during migration.
- It recreates the revised arrow set through the repository's existing router, while asserting every surviving node SVG group and every panel/area SVG group is byte-for-byte unchanged. No node is relocated or proof panel resized. The same SVG root and transform preserve the viewport.
- Only `--write` writes active metadata. The independent graph simulation did not run that branch.

The routing pass recomputes all remaining arrow paths using the unchanged shared geometry. It preserves node/panel/area/viewport geometry, rather than promising every old arrow path stays byte-identical.

The migration reviewed after hardening had SHA256 `4ccd715d0022df670ec506824b9665a1655dffcad85a277d2b91a85c0a4b0c12`. This is a snapshot identifier, not authorization for later unreviewed script edits.

## Source pinning and declaration precision

All fifteen unique source paths added by the reviewed consumer evidence were compared byte-for-byte to `git show c20e46f:path`; every comparison passed. All eight protected validator/controller/template/router paths also match the same baseline. This verifies source identity, not a fresh Lean build.

Before publication, correct each repeated inaccurate declaration line in the old spec:

| Identifier/path | Old line | Exact declaration line |
|---|---:|---:|
| `paperSmoothRecovery`, ContinuationSmoothRecovery/Paper.lean | 91 (nonnegative variant) | 133 |
| `paperPhysicalJets`, ContinuationJets/Paper.lean | 92 (nonnegative variant) | 173 |
| `FramedSectionAt`, ContinuationBreakingFrames/Interfaces.lean | 31 (documentation) | 162 |
| `paperValueUniqueness`, ContinuationBreakingValueUniqueness/Paper.lean | 88 (nonnegative variant) | 107 |
| `relativeMovingTube_map`, NativeRelativeContinuationSectionMovingTube.lean | 106 (pointwise variant) | 113 |

The exact mathematical declarations are present and were reviewed. These are source-reference precision fixes, not additional mathematical obligations.

## Preserved work and scope limits

The recovered-index-one action, original chain-index identity, actual index attachment, compact-Q index classifications, K compactification, normalized disc inverse, H finite energy and other separately retained duties remain active. In particular, the K compactification was not retired merely because one visible dependency is coverage: the full original index-one subtype chart, Lindelof/separability and topology attachment inputs still need a complete same-datum audit.

This review does not certify fresh compilation, new theorem acceptance, or realization of any pending geometric producer. It certifies the exact source-level deductions and corrected dependency substitution stated above. No messages to outside collaborators, graph writes or source edits were performed by this subagent.
