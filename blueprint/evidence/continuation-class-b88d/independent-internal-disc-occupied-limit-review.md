# Independent source review: original occupied internal-disc probes

## Scope and status

Reviewed source: `JainFirst/Unconditional/ContinuationLevelClass/OriginalInternalDiscOccupiedLimit.lean`, Git blob `76a48e387635135e39b02d2c3e8bc1a90fc215e9` (334 lines, two public theorem heads). This is a source-contract and proof-design review. The source remains an isolated candidate; this review does not assert successful Lean elaboration, warning-gate acceptance, or an executed exhaustive axiom/type audit.

The public heads are:

- `JainFirst.Unconditional.ContinuationBubbles.CylindricalPackedDiscOrderedFences.nearest_direct_child_probe_avoids_occupied_exceptions`.
- `JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_disc_nearest_occupied_probe_limit`.

## Findings

The geometry uses the exact supplied packet C, its retained physical old-chart sources, and the signed finite-set membership equivalence from OriginalInternalDiscFenceSources (final blob `66c49fb5ccffea67aae04b1c770564882877d803`). It does not infer provenance for an arbitrary finite exceptional set. If a nonzero signed limit were in C.F, the membership equivalence identifies an intrusive physical old chart. The signed involution converts the probe limit back to the same raw physical coordinate. Applying the previously reviewed nearest-direct-child bridge (final blob `7439c6164ace9a8db29a91f20b540a405664da90`) contradicts that identification.

The parent-rate premise of that bridge is produced from the actual forest parent-site row and C.ancestor_rate. All refinement clocks are exactly C.select composed with the supplied strict tau. The nearest comparison quantifies over every direct child at the same actual parent mark, including possible plane children. It is not restricted to the same-edge disc subfamily.

The actual analytic binder block, from the continuation datum through hFinish, is byte-identical to the corresponding existing same-readout all-marks candidate (blob `6de96117ca4a073e26f05c7c2954c990c4087c74`): 4,299 characters. No PDE, small-image, whole-mark, or modified-map maximality premise has been introduced. The actual original-map cardinal maximality supplies compact-test native mass through cylindrical_packed_disc_fixed_clean_mass_of_actual_max and C.clean_tests_and_rings. The already proved occupied-lens local uniform theorem then applies to the same Rmark and exact selected maps.

Membership of the moving signed normalized probe in the closed half-plane is derived from its original strip membership and the actual literal lower/upper edge of the selected child. For the upper edge the source coordinate is negated in both real and imaginary directions; the proof uses the same signed involution as the producer. This includes real-boundary probes.

The nonzero limit avoids C.F by the geometry theorem. Since C.F is finite and closed, the moving normalized probes eventually avoid it as well. Local uniform convergence on HP minus C.F can therefore be evaluated along these moving probes. This step does not claim regularity at any auxiliary exceptional point.

The limiting ghost mark is identified with P.map outer zParent by the same-Rmark all-marks theorem. The final original-map value equality uses the exact signed affine source identity and C.projected_center; the horizontal shift is undone and the output is the literal unshifted original strip value at x n. There is no fresh subsequence or replacement map.

## Prerequisites checked

In addition to the complete candidate and the previously reviewed sources above, the review checked:

- `OriginalMovingOccupiedUniform.lean`, final blob `86dcb6a58ed290cbcd6151bfa2955c924345c541`.
- `BoundaryNeckComparableNativeAffineReadback.lean`, blob `6c490398e1e33450ce9effb065f86f7a35601f37`.
- `CompactBubbleComparableBoundaryActualSmallerProbe.lean`, blob `4daa7456e893bfa2d6ce2e44b41fa3c586465506`, including its exact private signed-offset affine equality exposed by the candidate's import-all.
- The retained source/clock statements of C.clean_tests_and_rings and the original maximality mass producer, already bound in the all-marks review.

## Limit of the result

This proves the occupied case for a supplied same-edge disc packet and an actual nonzero comparable probe limit. It does not by itself choose the nearest child, classify every radial regime, handle a selected plane-child branch, or complete an internal-junction image estimate. Those are separate remaining composition obligations. Within its stated scope, the source is mathematically faithful and does not assume the desired image-control conclusion.

The final source differs from the initial reviewed blob `e61a4b15a878f00560d0fd1060d94f64eebd6380` only by `import all JainFirst.StripCompactnessRescaling`. This exact one-line delta was checked mechanically. It exposes the existing original complex-strip membership definition needed by the typed hξHP proof; all proposition and proof bytes are unchanged. No audit guard is weakened.
