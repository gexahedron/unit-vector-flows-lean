# Actual relative-gauge centre: longitudinal L² research handoff

Status: complete source draft, uncompiled, outside the active eleven-root manifest. The generic lemma and its five concrete applications require fresh strict compilation and exhaustive origin/type/axiom audit before acceptance.

Draft: `NativeRelativeContinuationSectionMovingCentreL2.lean`

SHA-256: `08bde530635db6c9850f16201853cd94a630463f2b0d9c0096f85ad79d93cc87`.

## Literal target supplied

The final statement is `relativeMovingTube_centre_memLp_longitudinal_two`. Its retained inputs are the same original tube S, original native strip u, original weight δ and full-end-jet witness, and the equality `S.map 0 = u.map`. For every T in `Ioo (T₀ - 1) (T₀ + 1)`, it concludes

```lean
MemLp (fun z ↦ fderiv ℝ
  (i ∘ stripMap ((relativeMovingTube W forward S T₀ T).map 0)) z (1, 0))
  2 (volume.restrict Floer.openStrip)
```

The moved centre is used only as a map. No `ContinuationStrip` for the moved centre is constructed, and it is never asserted to solve the datum at T. The original full input/output paths and their existing smoothness hypotheses are retained unchanged. The only weight inequality is the original supplier's `0 ≤ δ`.

For the retained application, these endpoint-smoothness inputs are already fields of the actual `HamiltonianChord` values: `input.property.2.2.1` and `output.property.2.2.1` (the definition in `JainFirst/Floer/StripCore.lean`). They are not additional analytic assumptions on the selected chords.

## Proof mechanism

1. The existing `SpatialStripTube.continuation_centre_memLp_longitudinal_two` derives the original centre's L² derivative from the original strip and its full end jets.

2. The existing `relativeContinuationTubeGauge_eventually_identity` says that, for `|T₀| + 3 ≤ |z.1|`, the literal gauge is the identity on a full source neighborhood of z, for every target value. Substituting the original map value and postcomposing with the same ambient map i gives equality of the two ambient map germs. This implies equality of their ordinary longitudinal derivatives on those common tails.

3. Both maps are smooth on the closed strip. The original map has u.smooth; the moved map's smoothness follows directly from the original relative gauge clock and smooth planar gauge. The proof never assumes global smoothness of the clipped map outside the closed strip.

4. The difference of the two within-strip longitudinal derivatives is continuous on the closed strip and zero on its two common tails. Applying `memLp_strip_of_exp_decay` with coefficient 0 and auxiliary rate 1 supplies L² membership. Its existing proof bounds the middle rectangle by compactness. The auxiliary rate is only a convenient way to express the identically zero tail; it is not a new decay assumption, a replacement spectral rate, or a change of δ.

5. On the open strip, the within derivatives agree with the ordinary derivatives. The proof transports L² membership using almost-everywhere equality for the original restricted strip measure, then adds the derivative difference to the original derivative.

6. The final tube wrapper rewrites only `relativeMovingTube_map` and the retained equality `S.map 0 = u.map`.

No estimate on the transformed Hamiltonian, extra moved-centre energy assumption, transformed equation, smaller tube radius, different state completion, or new chord is used.

## Added declarations

- `JainFirst.Analysis.memLp_longitudinal_two_of_eventuallyEq_tails`
- `JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugePhysicalMap_ambient_eventually_eq`
- `JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugePhysicalMap_longitudinal_eq_on_common_tails`
- `JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugePhysicalMap_memLp_longitudinal_two`
- `JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugePhysicalMap_centre_memLp_longitudinal_two`
- `JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeMovingTube_centre_memLp_longitudinal_two`

## Dependency boundary

The static source closure has 2,219 project modules. 2,216 match the qualified cohort exactly. The three additional modules are:

- `JainFirst.Pairwise.NativeSelectedContinuationZeroChartsAnchoredLongitudinal`
- `JainFirst.NativePairedCompletedZeroEnergyReadout`
- `JainFirst.NativePairedCompletedZeroRegularity`

There are no source mismatches, missing project files, or additional direct external boundaries in that static closure. Exact hashes are recorded in `moving-centre-l2-draft-import-review.json`. This does not itself qualify any compiled artifact.

## Remaining scope

This supplies the centre input needed by the existing anchored transfer to a general completed state. It does not independently establish the completed state's smoothness, recover its actual equation, assemble its `ContinuationStrip`, construct joint native coverage, or prove the full local atlas. The original action remains Open.
