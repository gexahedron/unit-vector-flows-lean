# Continuation smooth recovery: independent source contract review

Action: `continuation-maps--breaking-smooth-recovery`.

Review date: 2026-12-09. Reviewer: the `coordination_audit` subagent, independently of the authors of `Interfaces.lean`, `Paper.lean`, `Consumer.lean`, and the evidence tooling. The reviewer authored `Boundary.lean`, `Ends.lean`, and `Moving.lean`; this report does **not** represent those three modules as independently reviewed by their own author. The separate `paper_gap_audit` agent reviewed those modules. `Weak.lean`, `Interior.lean`, and `Compact.lean` were written by that other agent and inspected here for their interfaces and mathematical scope.

## Decision and limits

The inspected source satisfies the mathematical contract of the smooth-recovery implication for all nine original `PaperContinuation` constructors. No mismatch with the paper's fixed and moving boundary problems was found. The result applies to every regional zero of the supplied retained restored section, and therefore to the literal zero states supplied by a coherent correction family. It does not construct that coherent family, prove the physical Floer equation, establish finite energy, or prove the full conjecture. Those remain distinct blueprint obligations.

This is a **source-level mathematical review**, not an assertion that the final contribution has compiled. Acceptance of fresh compiler output, recursive axiom audits, and the authenticated source-bound artifact must be recorded separately after the full nine-module run. The early five-root diagnostic run is insufficient to accept the final contribution.

## Original contract and retained witnesses

The original blueprint statement fixes the coherent correction family, its common threshold `N`, and each correction state `x` of the retained restored completed preglue equation. The required conclusion concerns the literal restored map: smoothness on the physical closed strip, the original boundary branes or moving tracks, and convergence to the full input and output chord paths.

`RecoveredMap` states exactly these conclusions. Its `smooth` field is smoothness on the closed physical strip in `(s,t)`, including both boundary lines; it does not assert smoothness at the artificial compactified points `s = ±∞`. Its `boundary` field includes every compactified longitudinal coordinate and hence all four corners. Its `ends` field preserves the entire chord paths, and its `limits` field gives convergence uniformly over the complete chord time interval. The convention is the repository's original one: `output` is at `s → −∞`, and `input` is at `s → +∞`.

`FamilySmoothRecovery T` is universally quantified over the supplied `T`, every retained neck `R ≥ T.start`, and every state in the original full region satisfying the original `sectionMap x = 0`. Its conclusion contains exactly `(T.frames R hR).tube.map x`. Neither `T`, the state, the section, the weight, nor the physical map is selected again. In particular it remains applicable to a neck-continuous choice of frames made by the equation-continuity construction.

The full-map boundary proof uses `full_sides` at finite longitudinal coordinates and the original preglue's `atLower`/`atUpper` clauses at the compactified corners. It does not assume the tracks are closed. Complete chord convergence follows from the original continuous compactified map and its literal end-face equalities, rather than from convergence of a single endpoint value.

## All nine paper constructors

The following branches were compared directly with the corresponding branches of `ContinuationBreakingFrames.RetainedPaperFrames`. The recovery supplier uses the same fixed lower and upper branes as that branch.

| Original constructor | Boundary geometry used by recovery | Coverage checked |
| --- | --- | --- |
| `ordinary` | `stageNondegenerateEnd`: original vertex brane and `nativeStageBrane s` | Every stage `s`, including `∅`; every family member; both breaking signs |
| `compactPhysical` | `cylNondegenerateEnd` of `originalHeightData` | Original physical datum and trace end brane at the same index |
| `compactFinal` | `finalNondegenerateEnd` | The moved `chordFinalLowerBrane` and original trace end brane; the lower brane is the correct final-frame one |
| `ordinaryToIncoming` | `cylNondegenerateEnd` at `(s, false)` | The original incoming trace support, with the supplied ordinary and physical end data retained |
| `incomingToOrdinary` | Same incoming boundary geometry | The reversed end-data order retained |
| `selectedCompact` | `cylNondegenerateEnd` at the original selected member `Q.data pm i` | Both selected end members remain unchanged; geometry is shared by the branch |
| `ordinaryToSelectedIncoming` | `cylNondegenerateEnd` at `Q.data p (s, false)` | Original selected parameter and ordinary family retained |
| `selectedIncomingToOrdinary` | Same selected incoming geometry | The reversed end-data order retained |
| `selectedMoving` | Original physical lower continuation track and `upperEmbedding` | Both values of `forward`; every stored family member; both breaking signs |

The compact adapter requires a `NondegenerateEnd` only to obtain the Lagrangian embeddings and their support identities. It does not alter either endpoint datum. Thus using one end's boundary presentation in a mixed or selected branch imposes no extra equality between its two end data.

In the moving branch, unfolding `movingLowerTrack` gives `cobordismFixedBoundaryLower (movingProfile WB forward c)` applied to `compactSupport edge (originalMovedLower ...)`. Unfolding `originalMovedLower` gives `chordFinalLower (Physical (∅, false)) G.vertexConstraint`. This is definitionally the `Lower` in `selectedMovingSmoothRecovery` at exactly the argument used by `Paper.lean`. The upper support is definitionally the range of the original `upperEmbedding`. No comparison parameter, direction, or track is replaced.

The ordinary base stage is not excluded by an `s ≠ ∅` premise. The `OriginalPacketCylindricalWeight` argument yields `0 < δ` via `EndTupleWeight` and `FalseEndWeight`; the proof uses only its consequence `0 ≤ δ`. There is no reduction of the original weight.

## Restored equation and boundary regularity

The weak-equation theorem uses the actual spatial offset section and its retained `offset_ae` and `section_eq` identities. It is not a reduction to a chart centered at an already-native continuation strip. The constant preglue residual is restored before the weak equation is obtained.

The interior argument uses the coefficient compatibility and elliptic regularity for that same zero state. The fixed-boundary and moving-track suppliers use the resulting weak equation and interior regularity in the existing boundary bootstrap. They do not assume smoothness of the recovered state, membership in the native moduli space, or that the preglue is a solution. In particular `core_of_native` is not used to obtain the smoothness premise whose recovery is at issue.

The moving lower boundary graph is parameterized by the original longitudinal `s`. The upper edge chart uses `−s` only as the standard reversed boundary-chart parameter; it does not reverse the moving track. The selected geometric theorem covers both comparison directions.

## Exact coherent-state consumer

`FamilySmoothRecovery.recover_coherent_states` retains the supplied `N`, `hN : T.start ≤ N`, and the state function `state R hR`. Every occurrence of the dependent frame uses the same proof `hN.trans hR`, so the type and restored map are taken from the same retained frame. The conclusion holds for every `R ≥ N`; there is no later neck threshold.

The regional and zero premises are exactly the relevant clauses of a coherent correction family. The `of_ball` variant takes its original closed-ball inclusion and bound, deriving regional membership by `mem_closedBall` and `dist_zero_right`. It does not shrink the ball, replace a zero, or impose a new regularity, uniqueness, inverse, slice, decay, or continuity hypothesis. Those additional coherent-family clauses are unnecessary for this implication.

The formal consumer is intentionally universal over supplied states rather than a construction of the still-open coherent family. Consequently it proves the requested consequence once that original producer supplies its data; it does not close the producer action.

## Audit and evidence-tool source inspection

The inspected `Audit.lean` contains all nine implementation owners and 22 required public heads. It enumerates actual module origins through `getModuleIdxFor?`, checks public export and declaration kind, records the full required expression types, and traverses recursive axiom dependencies of every owned declaration, including private and generated declarations. It allows only `propext`, `Classical.choice`, and `Quot.sound`.

The evidence checker binds the expected proof commit/tree, controller commit, producer run/attempt, source hashes and manifest. It requires fresh owned-root compiler receipts, all six output facets, earlier fresh owned imports, and no borrowed owned outputs. It reconciles complete origin/declaration/private/public counts and axiom rows. No source-level blocker was found in that checker. Authenticating the actual provider ZIP and producer, inspecting the emitted theorem types, and verifying the final artifact remain necessary independent steps; the script explicitly does not replace mathematical contract review.

## Reviewed source identity

The worktree HEAD observed during this review was `d9ea40bb738a767f6370abd02286e73c7c6093a6`. The following content hashes, rather than that potentially changing branch head, identify the reviewed root-authored interfaces and consumers and the independently inspected evidence tooling. Later source changes require an appropriate delta review.

| File | SHA-256 |
| --- | --- |
| `JainFirst/Unconditional/ContinuationSmoothRecovery/Interfaces.lean` | `0a39045d0061d40e3a1eb712d28db8bdcc6c62a30fe8a78a2213375ae41aa908` |
| `JainFirst/Unconditional/ContinuationSmoothRecovery/Compact.lean` | `56ea325ea8cd3503788ea64bd4d1a6211529655b6d54accecda61961fbb38252` |
| `JainFirst/Unconditional/ContinuationSmoothRecovery/Paper.lean` | `a778319cccbaa123ef1cc83e04690ad280cd9283102e0b88417e84b286ebdc3e` |
| `JainFirst/Unconditional/ContinuationSmoothRecovery/Consumer.lean` | `0865e6715b6046eac832c2b7dfae96cc887db9239293e630a11e6e6760cd346b` |
| `JainFirst/Unconditional/ContinuationSmoothRecovery/Audit.lean` | `ff6155731799a3fe31a49f99b168151d8303aaf0ea133a07607eb9f087230f73` |
| `tools/lean/continuation_smooth_recovery_evidence_bfe9.py` | `f000a305bcc6bbf7515aebc696277a882988b83bc65e82b3164831484a3747f2` |
| `ci/lean/contributions/continuation-smooth-recovery-20261209-bfe9.json` | `1b259c9d667e4689f2902878f9b9fdad3dc63c23e203cb12828b2676c9012ae4` |

No manuscript amendment is indicated by the reviewed smooth-recovery statement or its boundary and endpoint conventions.
