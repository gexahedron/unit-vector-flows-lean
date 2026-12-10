# Owner compiler repair: padded-mass witness and occupied clean-lens representations

Status: fixes prepared against the exact hosted compiler errors. They require a new standard build and unchanged axiom-guard success; this note is not a successful-build claim.

## Exact evidence

- Source commit: `91a17ede16100ea41d8fa54cfe7dfef8a3c06fcf`.
- Hosted run: `48553176861`; job: `149175311776`.
- Durable raw log: Git blob `582d5b586a274e869b84249c8bcbb66147e1b3c1`.
- Relevant occupied diagnostics: log lines 1212–1413, source positions 148, 158, 193, 248. The two axiom-guard failures were downstream of those four proof-body errors.
- Padded source has no proof error in this log. Its only diagnostic is the unused existential witness name at line 521.

## Padded source

Path: `JainFirst/Unconditional/ContinuationLevelClass/OriginalMovingVacantPaddedMass.lean`.

Old blob `91c385842282fb903efc26289dbf36acb0a53e87`; new blob `65a7e7b46cd6f68931a0b0517009494bf87256ae`.

The only byte change is the existential binder `∃ R : NativeSignedBoundaryOrderedMarkReadout ...` becoming `∃ _R : ...`. This witness is returned but not referenced by the following proposition. Its type and value are unchanged, as are the original sequence, signed widths, arbitrary strict-refinement clean-mass premise, retained ordered readout and fixed-cut eventual quantifiers. No proof-body change is made.

## Occupied source

Path: `JainFirst/Unconditional/ContinuationLevelClass/OriginalMovingOccupiedUniform.lean`.

Old blob `f132d5af5612d8e518a57d90461beb37c4cd7dc7`; new blob `5e6c40b282877672ada8bd25b77c9dd93e2e5f73`.

There are exactly four local proof-body edits:

1. At the closed relative half-ball comparison, explicitly unfold `boundaryHalfPlane` alongside `Tn,T,planeRescale`. The existing affine half-ball theorem returns the displayed set `{z | 0 ≤ z.im}`; the target previously retained the opaque half-plane name.
2. In the source-area transport, explicitly unfold `Tn`, `planeRescale` and `StripCompactness.affineFootprint`, so the existing integral change-of-variables theorem and the target use the same set. The redundant `one_mul` simplifier is dropped.
3. Replace the failed rewrite under the displayed integral by a named integral equality obtained from `integral_congr_ae hEqAE` in the symmetric direction, explicitly simplifying `Function.comp_def`. Compose this equality with the same original native-probe transport theorem. This retains the exact a.e. density equality, integrability proof and footprint.
4. At the open relative half-ball comparison, explicitly unfold `boundaryHalfPlane` alongside `planeRescale`, exactly as for the closed comparison.

Every public theorem header and conclusion in the occupied module is byte-identical to the old source. The actual original continuation equation, gauge, compact confinement, literal boundary trace, pointwise ghost value, original native mass, same clock and same returned ghost mark are unchanged. The result remains locally uniform convergence only on the complete relative half-plane away from the original finite excluded sites; it makes no claim at those sites or at junctions.

The four source errors were definitional representation mismatches. No new geometric, analytic, image-smallness, subsequence or class premise is introduced, and no axiom guard or linter is disabled.
