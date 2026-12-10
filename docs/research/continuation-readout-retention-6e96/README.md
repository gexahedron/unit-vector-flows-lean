# Next application: retain the same chart's finite readout

Status: **UNCOMPILED SOURCE-ONLY DESIGN**. These research files are excluded
from the production module tree, contribution manifests, and compiler acceptance.
They record a prospective same-witness construction; no peer module was edited.
The continuation sliced-inverse action remains **Open**.

## Concrete conclusion

The existing compact and moving `withGeometry` outputs can populate a finite
readout certificate on their literal returned tube `S`, at its original
radius. They need no new frame bound. Once a nearby native solution is
represented by the same chart and state `x`, the constructor's existing
`hAllEnd` hypothesis supplies the physical first-derivative bound at that
off-centre state.

There is still a selection interface change: the two regular-chart producers
currently discard this geometry before local/global regularity selection.
A stronger constructor can retain it on the same chart it constructs, and
future regularity selection can carry it alongside that chart. This does not
retrofit an already fixed witness obtained from the weaker predicate.

## Exact dependent fields

`RetainedReadoutCertificate.lean` defines a design record
`ChartReadoutGeometry incl C`, with the original model fibre `E`, ambient
space `A`, feature space `X`, and

```lean
C : RetainedNativeChart
  (Z := X × ((ℝ × ℝ) →L[ℝ] X))
  family δ lower upper lowerBrane upperBrane input output
```

Its six fields are:

| Field | Exact role |
| --- | --- |
| `feature : C(ChordInterval × ChordInterval, X)` | The retained compactified feature function. Its full range is compact. |
| `readout : X × E → A` | The actual compact or moving finite readout. |
| `readout_smooth` | `ContDiff ℝ ∞ readout`. |
| `background_jet` | `C.coefficients.background z = (stripMap feature z, fderivWithin ℝ (stripMap feature) closedStrip z)` on the closed strip. This is the original coefficient background. |
| `fibre_injective` | For every compactified point `q` and every `v ∈ ball 0 C.tube.radius`, the actual `fiberDerivative readout (feature q, v)` is injective. |
| `readout_eq_tube` | On the closed strip and that same entire ball, `readout (stripMap feature z, v) = incl (C.tube.tube (z,v))`. |

Feature smoothness is derived from the existing
`C.coefficients.background_smooth.fst` and `background_jet`; it is not an extra
field or hypothesis. The record has no alternate tube, state, parameter, radius, frame, or inverse.
It does not assume coordinate-derivative, frame, or inverse-frame bounds.
The ambient map is the supplied original `SmoothEmbedding`.

`RetainedReadoutAt incl C x` extends this geometry with exactly:

```lean
core : x ∈ C.tube.core
physical_firstJet_bound :
  ∃ B ≥ (0 : ℝ), ∀ z ∈ closedStrip,
    ‖fderivWithin ℝ (incl ∘ stripMap (C.tube.map x)) closedStrip z‖ ≤ B
```

The draft's `ChartReadoutGeometry.atNativeSolution` constructs these fields
from the same `v : ContinuationStrip (family.data a) ...`,
`hmap : C.tube.map x = v.map`, the original core proof, and
`ContinuationStripFullEndJets v δ`. It applies the existing
`JainFirst.Unconditional.ContinuationEndJets.global_firstJet_bound_of_continuationStripFullEndJets`
to `v` and the original embedding, then rewrites along `hmap`.
It does not use `C.centre` for this bound.

Both original regular-chart constructors already take

```lean
hAllEnd : ∀ a (v : ContinuationStrip (family.data a)
  lower upper input output), ContinuationStripFullEndJets v δ
```

with their literal compact or moving tracks. Therefore the required input is
`hAllEnd a v`, at the same parameter and the same weight. This gives a bound
for that `v`; it does not assert one constant for all states or all necks.
The reduced `C` record itself does not store `hAllEnd`.

## Population from the compact withGeometry witness

The relevant producer is
`NativeSelectedContinuationSection.exists_fixedSphereProduct_nativeContinuationSection_withGeometry`.
Its tail returns the same `F`, `T`, bounded-length function `l`, coefficient
record `Cav`, and proofs after the original section/tube tuple:

```lean
S.compactTube = T.tube
S.radius ≤ T.radius
∀ s, l (stripParameter s) = continuationBoundedLength 1 s
∀ z ∈ closedStrip,
  Cav.background z = (χ z, fderivWithin ℝ χ closedStrip z)
∀ z ∈ closedStrip, ∀ v ∈ ball (0 : Fibre) S.radius,
  T.smoothReadout ((χ z).2, v) = incl (S.tube (z,v))
```

Here `incl` is `cobordismFixedBoundary_sphereProductInclusion D`, and the
actual types are:

```lean
Fibre  := D → EuclideanSpace ℝ (Fin 2)
A      := D → Vec3
Feature := ℝ × CobordismFixedBoundaryFeatures Fibre A
```

Use the literal feature already constructed in
`exists_actualCompactContinuation_regularChart`:

```lean
let ℓ : C(Square, ℝ) :=
  ⟨l ∘ Prod.fst, l.continuous.comp continuous_fst⟩
let feature := ℓ.prodMk (cobordismFixedBoundaryFeature incl u.map F.matrix)
let readout : Feature × Fibre → A :=
  fun p ↦ T.smoothReadout (p.1.2, p.2)
```

The existing local `hReadSmooth`, `hbg`, and `hPhysical` fill three proof
fields verbatim. Feature smoothness also follows directly from `hχ`, although
it need not be stored. The chart literal already has `tube := S` and
`coefficients := Cav`, so those fields have the required dependent types.

For the remaining injectivity field, at any `q` and `v` use uniqueness of
`hasFDerivAt_fiberDerivative` to identify

```lean
fiberDerivative readout (feature q, v) =
  fiberDerivative T.smoothReadout
    (cobordismFixedBoundaryFeature incl u.map F.matrix q, v)
```

and apply `T.readout_deriv_injective q v` after
`ball_subset_ball hRadius hv`, where `hRadius : S.radius ≤ T.radius` is the
returned proof currently discarded by the reduced regular-chart producer.
This is the existing centre derivative comparison with `0` replaced by `v`.
It changes neither the tube nor its radius.

## Population from the moving withGeometry witness

The producer is
`NativeCylindricalSelectedComparison.exists_planarGauge_nativeContinuationSection_withGeometry`.
Its returned `F,T,c,Raw,Cav` include both
`Raw.radius ≤ T.radius` and the needed separate proof `S.radius ≤ T.radius`.
Use the latter for the physical chart certificate. Its exact readout already
refers to `S`, the postcomposed physical tube, not to `Raw`.

The actual types are:

```lean
Fibre  := (ℂ × (R² × R²)) × (D → R²)
A      := (ℂ × (Vec3 × Vec3)) × (D → Vec3)
Base   := CobordismFixedBoundaryFeatures Fibre A
Feature := (ℝ × ℝ) × (ℝ × Base)
```

Use the literal data already present in the regular-chart proof:

```lean
let rawMap := planarGaugePullbackCenter W forward u.map
let feature := compactContinuationPhysicalFeature forward c
  (cobordismFixedBoundaryFeature incl rawMap F.matrix)
let readout := continuationPhysicalReadout W T.smoothReadout
```

Existing `hReadout`, `hbg`, and `hRead` fill readout smoothness, background,
and exactness; `hFeature` is already available but need not be stored.
`MovingReadoutAllDisplacements.lean` supplies a source-only
proof of the remaining all-ball injectivity extension. It repeats the
existing `continuationPhysicalReadout_centerFiniteDomain` chain-rule proof
at arbitrary `v`, then composes:

1. `T.readout_deriv_injective q v hv`;
2. `injective_fderiv_planarGaugeAmbientMotion W r y`, already proved using
   the actual opposite-time inverse at every ambient point and time.

Thus no motion smallness, frame norm estimate, or new radius is needed.
The original taper and physical shear are retained in the finite readout.

## Why no erased domain certificate is needed

The coefficient record retains its open feature domain but does not retain
the inclusion of that domain into the readout's injectivity locus.
Recovering that stronger inclusion is unnecessary for this application.
At the exact state `x`, use

```lean
range feature ×ˢ closedBall (0 : E) ‖C.tube.fullBoundedValue x‖
```

as the compact readout domain. Compactness follows from the original compact
feature function and finite-dimensional fibre. The strict original margin
comes from `core_subset_region` and `region_eq_fullBoundedValue_preimage`.
The all-ball injectivity field therefore applies on this compact set.
No radius is reduced: the coordinate's existing norm is strictly below the
unchanged `C.tube.radius`.

The draft also gives constructive proofs of:

- smoothness of the same full bounded coordinate, using `core_realized` and
  `fullBoundedValue_smooth`;
- a feature derivative bound from the norm of the original
  `C.coefficients.background` and `background_jet`;
- exact readout of `incl ∘ stripMap (C.tube.map x)` on the closed strip;
- transfer of its true `fderivWithin` bound using `fderivWithin_congr'`.

These are precisely the remaining inputs to the new `RegionalReadoutJets`
coordinate and frame-expression estimates. The proof uses the actual
off-centre physical map, not a centre-only derivative bound.

## Minimal prospective selection changes

1. Add stronger compact and moving regular-chart constructor theorems with
   the same arguments and an additional conclusion
   `Nonempty (ChartReadoutGeometry incl C)` beside the exact returned `C`.
   Construct this certificate before returning the existing local chart
   literal, from the same one invocation of its `withGeometry` producer.
   Calling the weaker regular-chart existence theorem first would already
   have lost the necessary data.
2. Use a stronger regularity predicate whose original existential over
   `C,x` retains all current `NativeRegularAt` facts and this geometry on the
   same `C`. The physical first-jet bound need not be threaded through Sard:
   after selection, construct `RetainedReadoutAt incl C x` from that geometry,
   the already retained core/map facts, and the independently available
   same-family `hAllEnd a v`.
3. The local proof at
   `RetainedNativeChart.exists_localRegularParameters` already returns the
   exact `⟨C,q.1,...⟩` in `hRegular`. Its stronger counterpart simply carries
   the fixed geometry with that same `C,q.1`. The actual section, derivative,
   zero homeomorphism, parameter, and physical map stay identical.
4. Reuse `exists_nativeLocalRegularParameters`,
   `exists_dense_nativeRegularParameters`, and the generic common-parameter
   theorems unchanged: their `Regular` argument is already arbitrary. Stronger
   counterparts of `exists_dense_nativeRegularAt_of_retainedCharts` and
   `residual_nativeRegularAt_of_retainedCharts` thread the stronger constructor
   output and regularity predicate.
5. The compact/moving family adapters and the nine branches of
   `PaperFamilyRegular` must use those stronger predicates before
   `exists_oneParameter_for_paperContinuations_mem_open/ball` is used for
   the enriched global selection. Their existing same-weight end-jet proofs
   continue to supply the off-centre physical bound afterward.

This is an additive route for a future coordinated selection. A forgetful
projection can recover the weaker regularity theorem. It does **not** prove
that a pre-existing `Classical.choose` from the weaker existential equals a
choice from the stronger existential. Changing the proof of the weaker
existential does not recover erased data for its already fixed chosen `C`.
Any migration of an already selected parameter/witness must be explicit and
globally consistent, or separately prove an intrinsic transport theorem for
that witness.

## Geometric frame identification remains separate

For two enriched charts representing the same physical map, the existing
`vertical_matches_frame` and `inverse_matches_frame` proofs identify their
finite expression `L₂ V₁` with the actual composed tube frames. Use the
original `frame_eq_tubeFrame`, value readbacks, and map equality at the actual
displacements. The generic Gram expression is not assumed invertible without
these geometric identities. Interchanging the two actual readouts supplies
the reverse expression and its analytic bound.

This design does not claim the original full operator identity, uniform
constants over a breaking family, index one, surjectivity in another chart,
or a completed sliced inverse. It identifies a constructive retention path;
it makes no formal independence claim about the reduced record.
