# Native-to-weighted moving coverage: source-level design

Status: source examination only. No coverage Lean module has been written,
compiled, or added to the active manifest. The current eleven implementation
sources and the six preceding research sources remain unchanged.

## Exact proposed conclusion

Keep the selected reference packet `C`, its original weight `δ`, and the
construction-time `A : RetainedMovingSectionCoefficients … C Ψ L` from
`NativeRelativeContinuationSectionMovingRegularity.lean`. The next theorem
can have the following mathematical conclusion, without a new coordinate
closeness hypothesis on its native input:

```lean
∀ r > (0 : ℝ), ∃ O : Set (Parameter × C(Square, Target)),
  IsOpen O ∧ (p₀, u.map) ∈ O ∧
  (∀ q ∈ O, q.1 ∈ movingNeckNeighborhood p₀.1) ∧
  ∀ q (v : ContinuationStrip
      (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2)
      (lowerTrack … q.1) (fun _ ↦ (upperBrane …).support)
      input.val output.val),
    (q, v.map) ∈ O →
    ∃ x ∈ C.tube.region,
      ‖C.tube.fullBoundedValue x‖ < r ∧
      (relativeMovingTube WB forward C.tube p₀.1 q.1).map x = v.map ∧
      Ψ (x, q) = 0
```

Here the ellipses denote the unchanged selected-family arguments, not new
abstract tracks. The same original outgoing/incoming spectral-rate
certificates are sufficient. This statement gives coverage; it does not
assert continuous weighted inverse coordinates or a local homeomorphism.

## Existing inverse supplier and the literal retained geometry

The substantive estimate is already
`CobordismFixedBoundaryCompactTube.exists_nativeWeightedRecovery_variableRate`
in `NativeSelectedContinuationZeroChartsNativeRecovery.lean`. It chooses
`η > 0` and `K > 0` before the candidate map and before that candidate's
decay rate. Its conclusion retains the actual original regional state,
a smooth representative of that same state, literal physical map equality,
and pointwise value/first-jet bounds.

Use these exact existing fields of `C`:

| Inverse supplier input | Existing source |
| --- | --- |
| Raw centre | `sectionGaugePhysicalMap WB forward p₀.1 0 u.map` |
| Ambient inclusion | `cobordismFixedBoundary_fullAmbientInclusion RD` |
| Ambient frame | `C.referenceFrame` |
| Smooth frame matrix | `C.referenceFrame.matrix_smooth` |
| Raw centre smoothness | `referencePullback_smooth … u.map u.smooth` |
| Compact tube | `C.referenceCompactTube` |
| Both centre side memberships | `C.referenceLower`, `C.referenceUpper` |
| Exact frame-derived trace planes | `C.planes_eq_reference` |
| Raw-feature derivative bound | `C.referenceFeature_firstJetBound` |
| Original weighted tube | `C.rawTube` |
| Exact compact-tube equality | `C.raw_compactTube` |
| Relation to the reference physical tube | `C.tube_eq_relative_raw` |

Choose `r₀ = min (r / 2) (C.rawTube.radius / 2)`. The raw radius is
strictly positive, so `0 < r₀ ≤ C.rawTube.radius / 2`. This only selects a
smaller neighbourhood in the original tube.

One genuine type adapter is needed: the inverse supplier takes an `S`
indexed by the literal frame-derived planes, while `C.rawTube` is indexed
by `C.planes`. A generic wrapper can accept `planes`, `S`, and
`hPlanes : planes = cobordismFixedBoundaryTracePlanes …`, eliminate this
equality, and apply the existing theorem. It returns the state in the
displayed original `S` type. It requires no replacement frame, completion,
weight, or tube. Directly treating the two indexed types as definitionally
equal would be incorrect.

## Raw pullbacks and exact side conditions

For a native candidate `v` at `q`, use

```lean
rawV := sectionGaugePhysicalMap WB forward q.1 0 v.map
rawU := sectionGaugePhysicalMap WB forward p₀.1 0 u.map
```

They are spatial pullbacks. Their native continuation equations at neck
zero are neither needed nor asserted. `referencePullback_smooth` gives
closed-strip smoothness, `sectionGaugePhysicalMap_lower_iff` gives the
lower support, and `sectionGaugePhysicalMap_upper` gives the unchanged
upper embedding.

The generic `MovingReferenceReadout` record retains centre membership in
the raw lower embedding but does not retain the global identity

```lean
∀ c, range j₀ = cobordismFixedBoundaryLower (profile WB forward 0 c) K₀.
```

A generic coverage helper must therefore take that identity explicitly.
The actual selected wrapper discharges it exactly as the existing
`exists_retainedMovingRelative_nativeContinuationSection`: combine
`lowerEmbedding_range` with `profile` and `compactClock_zero`. This is a
known identity of the actual selected embedding, not an additional paper
hypothesis. The upper embedding already has the required literal range.

## The missing tail-germ adapter

The existing `relativeContinuationTubeGauge_eventually_identity` handles
the reference-to-nearby gauge `p₀.1 → q.1`. It cannot directly be applied
to the raw gauge `q.1 → 0`, because zero need not be in the prescribed
neighbourhood of `p₀.1`.

The needed small new lemma follows directly from
`moving_compactClock_local_tails` and `compactClock_zero`:

```lean
q.1 ∈ Ioo (p₀.1 - 1) (p₀.1 + 1) →
s ∈ sourceTails (|p₀.1| + 2) →
sectionGaugeClock forward q.1 0 (stripParameter s, t) = 0
```

Both clocks are the same `if forward then 0 else 1`, including reverse
orientation. The proof is the defining clock subtraction followed by
`sub_self` and `mul_zero`. `planarGaugeMotion_zero` then gives the actual
physical identity for every target point and every `t : ChordInterval`.

At `|p₀.1| + 3 ≤ |z.1|`, use the open source neighbourhood
`{w | |p₀.1| + 2 < |w.1|}` to obtain identity as a germ in all of `Point`,
not only pointwise on the strip. Apply it both to `q.1` and to `p₀.1`.
The raw ambient difference is then eventually equal to

```lean
fun z ↦ incl (stripMap v.map z) - incl (stripMap u.map z).
```

`Filter.EventuallyEq.fderivWithin_eq_of_nhds` transports the within
derivative on the same `closedStrip`, including its time boundary.

The existing `exists_sameChordContinuation_ambient_firstJetDecay` allows
different continuation data and different tracks, retaining the same
entire `input.val` and `output.val`. Supply its two full-end-jet witnesses
using `movingRelativeContinuation_fullEndJets_of_retainedRates`, once for
`u` and once for the candidate `v`. Its candidate-specific rate is
strictly greater than the same original `δ`. Enlarge its cutoff `R` to
`max R (|p₀.1| + 3)`. The rate and multiplicative constant are unchanged.
No uniform rate for all nearby solutions is required by the inverse
supplier, and no global bound on the derivative of the gauge is needed.

## One joint neighbourhood in the original map topology

The root's research theorem
`continuous_sectionGaugePhysicalMap_joint` includes both necks and the
whole compactified map. Compose it with

```lean
fun q : Parameter × C(Square, Target) ↦ ((q.1.1, 0), q.2).
```

This gives continuity of `pull q := sectionGaugePhysicalMap WB forward
q.1.1 0 q.2`. Let `iC : C(Target, Ambient)` be the original smooth ambient
inclusion. Mathlib's exact `ContinuousMap.continuous_postcomp iC` gives
continuity of `rawAmbient q := iC.comp (pull q)`.

Set

```lean
O := {q | q.1 ∈ movingNeckNeighborhood p₀.1 ∧
  ‖rawAmbient q - iC.comp rawU‖ < η}.
```

The norm is the usual norm on `C(Square, Ambient)` for the compact source
`Square`. Mathlib's compact continuous-map metric is constructed from the
existing compact-open uniform structure; this does not replace the native
map topology. The neck condition and norm condition are open. The centre
`(p₀, u.map)` belongs by `sub_self`, `norm_zero`, and `η > 0`.

`ContinuousMap.norm_coe_le_norm` gives the required pointwise ambient
bound on every compactified source point, hence on every closed-strip
point. It is therefore the native parameter/map pair that is restricted
to a neighbourhood; no initial weighted-coordinate bound is assumed.

## Recover the same state and the same section zero

Use the inverse supplier with this raw candidate, its exact raw side
conditions, the pointwise bound, and the transported first-jet decay.
Let its output be the original state `x`, smooth representative `ξ`,
regional membership, and `C.rawTube.map x = rawV`.

The fixed-region proof in
`NativeSelectedContinuationZeroChartsFixedRegion.lean` is an exact
template for the remaining coordinate estimates:

1. `fullBoundedValue_apply` and `value_smooth` turn the inverse's pointwise
   `ξ ∈ ball 0 r₀` into `‖C.rawTube.fullBoundedValue x‖ ≤ r₀ < r`.
2. The same `ξ` and its almost-everywhere `stripJet` equality place `x`
   in `C.rawTube.core` through `representedInclusion`. No new state is
   selected or identified only through a physical map.
3. Rewrite `C.tube_eq_relative_raw`; the region, core, radius, and
   `fullBoundedValue` transport by the existing `relativeMovingTube_*`
   equalities. The original completed state is unchanged.
4. The full-map equality is the literal cocycle
   `(0 → p₀.1) ; (p₀.1 → q.1) = (0 → q.1)` followed by the inverse
   `(q.1 → 0) ; (0 → q.1)`. It gives the requested physical map `v.map`
   on all of `Square`, preserving both complete chord paths.
5. Apply `A.core_zero_iff_nativeEquation` to this same state and the same
   parameter. Rewrite the full map to `v.map`; `v.equation` gives the
   original `Ψ (x, q) = 0`.

The exact construction-time `A` remains a real interface requirement.
It cannot be recovered from the outer existential that erased the chosen
G/F and Ψ/L equalities. This is unchanged from the preceding regularity
and selected-recovery drafts.

## Dependencies, acceptance limits, and next ownership

The proposed direct imports are the SelectedRecovery and Topology
research modules, existing ZeroChartsNativeRecovery, import-all
StationaryStripTube for the same-state core constructor, and Mathlib's
ContinuousMap.Compact. The checked source closure has 2,492 project
modules: 2,456 exact qualified matches, 11 active owned origins, six
research sources, and 19 base project modules absent from the selected
map. No source mismatches, missing project files, or new direct external
boundaries were found. Relative to the SelectedRecovery import report,
the only additional base module is
`NativeSelectedContinuationZeroChartsNativeRecovery`.

The detailed hashes and edges are in
`moving-native-coverage-design-import-review.json`. Absence from the
selected map is not a claim that no compatible receipt exists; two energy
prerequisites have already been independently qualified from PR77.

No mathematical mismatch with the paper was identified in this adapter.
The unimplemented pieces above are concrete glue theorems. All research
sources still require fresh strict compilation and acceptance evidence.
The full parameter-sections action remains open, and this design does not
touch the peer's frame/index adapter or the later inverse-topology claim.
