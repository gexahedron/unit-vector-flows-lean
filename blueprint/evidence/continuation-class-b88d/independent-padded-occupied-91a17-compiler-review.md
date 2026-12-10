# Independent compiler-delta review: padded mass and occupied uniformity

## Verdict

Both proposed repairs pass independent source and diagnostic review. The padded-mass change only alpha-renames an unused existential witness. The occupied-uniformity changes explicitly expose definitions and compose an already proved integral equality; they preserve the exact original maps, density, domains, labels, clock, and conclusions.

Corrected elaboration, the strict-warning gate, and the complete actual-origin audit remain pending. This review does not certify a successful corrected build.

## Exact bindings

| File beneath `JainFirst/Unconditional/ContinuationLevelClass/` | Old blob | Proposed blob |
|---|---|---|
| OriginalMovingVacantPaddedMass.lean | `91c385842282fb903efc26289dbf36acb0a53e87` | `65a7e7b46cd6f68931a0b0517009494bf87256ae` |
| OriginalMovingOccupiedUniform.lean | `f132d5af5612d8e518a57d90461beb37c4cd7dc7` | `5e6c40b282877672ada8bd25b77c9dd93e2e5f73` |

The reviewed full hosted log is `582d5b586a274e869b84249c8bcbb66147e1b3c1`, reported as the 91a17 run. Its relevant diagnostics occur at old padded line 521 and old occupied lines 148, 158, 193, and 248. The author's explanation is separately saved as `3a64174c9d98aad42418ef59ff633b91ca28f179`.

## Padded-mass delta

The only changed line replaces the unused witness name `R` by `_R` in the existential `NativeSignedBoundaryOrderedMarkReadout` conclusion. The compiler explicitly recommended this spelling for the unused-binder warning. The witness type, existential quantifier, all subsequent quantifiers, and the entire proof body are unchanged.

The theorem proposition is alpha-equivalent; its printed binder spelling is deliberately not byte-identical. No linter is disabled and no artificial mathematical use is added. A mechanical single-replacement comparison reproduces the entire proposed file exactly.

## Occupied-uniformity deltas

The complete line comparison has exactly four proof-local regions.

1. The closed relative half-ball comparison adds `boundaryHalfPlane` to its `simpa only` list.
2. The source-area equality additionally unfolds `Tn`, `planeRescale`, and `StripCompactness.affineFootprint`. It retains the same literal image, real volume, positive width, and squared Jacobian. The redundant `one_mul` simplifier is removed.
3. The local-density integral comparison replaces a composition-sensitive rewrite by an explicitly typed equality `hIntegral`, obtained from `(integral_congr_ae hEqAE).symm` after unfolding `Function.comp_def`. It then takes the transitive composition with the unchanged `integral_original_neck_probe` equality.
4. The open relative half-ball comparison adds the same `boundaryHalfPlane` definition to its simplification list.

The first and fourth changes match the compiler's displayed mismatch between the named half-plane and the explicit set `{z | 0 ≤ z.im}`. They do not enlarge or shrink either test domain.

The volume change matches the displayed mismatch between `volume.real (Tn n)` and the real volume of the named affine footprint. It exposes the existing definitions of that same footprint; it does not insert a new measure formula or alter the scaling exponent.

For the third change, `hEqAE` has direction: the original pulled-back density equals the local continuation density composed with the signed boundary map almost everywhere on the same restricted set. Therefore its integral equality, reversed, gives exactly “local integral = pulled-back original integral.” The unchanged original-probe theorem then gives “pulled-back original integral = original physical footprint integral.” The resulting transitive equality has the same direction and integrands as the failed rewrite goal. No exceptional set, measurability premise, sign convention, or source clock changes.

Both occupied public theorem headers and conclusions are byte-identical between the exact old and new blobs. Imports, declarations, visibility, axiom guards, and all non-listed proof text are unchanged.

## Scope of the conclusion

These are targeted elaboration and warning repairs to the already reviewed mathematics. The old log's `sorryAx` guard failures are cascading from failed proof elaboration. The proposed fixes leave those guards in place; only a new successful compilation can establish their acceptance.

The proposed 28-origin / 55-public-head inventory remains correct: neither repair changes a public declaration's name, origin, or kind, and neither adds a definition. This review makes no full level-class-conservation claim and performs no branch mutation.
