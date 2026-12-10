# Remaining native zero atlas: exact same-chart dependency map

Read-only mathematical handoff for claim #170, action `continuation-analysis--parameter-sections`.

- Base main: `14389c1bebb71335e2ad8bbecb51409c475c9fc8`, reverified by the coordinating agent against GitHub.
- Analyzed contribution source: `7111b973ca114feec5f479d374e32fcfe90ae160`. The subsequent round-two compiler repairs only qualify names, expose already used definitions, and correct elaboration; they do not change this mathematical dependency map.
- Checkout: `/tmp/jain-0d075/repo`.
- The eleven implementation roots have been source-reviewed; complete fresh compiler acceptance remains pending. The first hosted strict run `48400404474`, job `148648211881`, authenticated its inherited cohort, reached Lean, and reported elaboration/visibility errors. Repairs are being checkpointed for a second hosted run. Local externally killed import attempts establish no proof status.
- Current scope: the original action remains **Open**. This document proves no remaining atlas adapter and claims no completed native local atlas. This handoff changes no Lean file, claim, blueprint status, or paper text. “Existing” below means a source supplier already present on base main; “new contribution” means the current frozen, not yet freshly accepted, implementation.

## 1. Precise target and retained witnesses

Write `Λ = HilbertParameters`, `P = ℝ × (Λ × Λ)`, `p₀ = (T₀,c₀)`, `Q = movingNeckNeighborhood T₀`, and retain the actual original data

```lean
D p := translatedData Kplus.family Kminus.family bplus bminus p.1 p.2
S p := relativeMovingTube WB forward C.tube T₀ p.1
X := StripW1p δ C.planes 4
Y := StripLp (E := Fibre) 4
Maps := C(ChordInterval × ChordInterval, Target)
V := C.tube.fullBoundedValue
```

Here `C` is the same `RetainedMovingReferenceReadout` constructed from the retained graph/edge/member data, full input/output Hamiltonian chords, original native strip `u`, original weight `δ`, and original outgoing/incoming spectral-rate certificates. The physical native carrier at parameter `p` is exactly

```lean
ContinuationStrip (D p)
  (lowerTrack G edge hRef Up hUp WB a forward p.1)
  (fun _ => (upperBrane edge hR s).support) input.val output.val
```

The target still needed is a pair of open neighborhoods `N ⊆ X × P`, `O ⊆ P × Maps` of `(0,p₀)` and `(p₀,u.map)` respectively, with parameter projection contained in `Q`, and a homeomorphism

```lean
{x : X × P // x ∈ N ∧ Ψ x = 0} ≃ₜ
{q : P × Maps // q ∈ O ∧
  ∃ v : ContinuationStrip (D q.1) (lower q.1) upper input.val output.val,
    v.map = q.2}
```

whose literal forward map is `(b,p) ↦ (p,(S p).map b)`. At the identity face, restrict this parameter-preserving homeomorphism to `0 ≤ p.1`. The domain then carries the relative half-space topology. It must not be presented as an open subset of the full real parameter line containing only nonnegative necks.

This is the inherited contract in `blueprint/milestones.json`, `continuation-analysis--native-local-zeros`, which explicitly requires smooth finite-energy recovery and native-to-weighted coverage jointly with parameters and restriction of those same charts to the relative family. The `parameter-sections` action explicitly retains this local correspondence. Its original status should therefore remain Open.

The new section already supplies joint smoothness, centered zero, literal state derivative, full parameter derivative, exact smooth-core residual and core zero equivalence, and a weak equation for every regional completed zero. The missing target is stronger than any one of these statements.

## 2. Completed zero to smooth original physical map

Fix `b ∈ C.tube.region`, `p ∈ Q`, and `hzero : Ψ (b,p)=0`. Let `ξ = V b`. Postcomposition preserves value reader, radius, state space, region, and core definitionally, so the state remains the same throughout.

### 2.1 Weak equation and interior regularity

The new `nativeRelativeContinuation_gauge_completed_zero_weakEquation` gives, almost everywhere on `ν = volume.restrict openStrip`,

```lean
coordinateWeakDerivative b z (1,0) +
  (S p).continuationPrincipalInFrame (D p) z (ξ z)
    (coordinateWeakDerivative b z (0,1)) +
  (S p).continuationZerothResidualInFrame (D p) z (ξ z) = 0
```

The generic supplier `isWeakCauchyRiemannOn_complexClosedStrip` can consume that equality after substituting the constructed G/F identities. Its other inputs are already available:

| Exact input | Existing source |
| --- | --- |
| `ContinuousOn ξ closedStrip` | `(C.tube.fullBoundedValue b).continuous` |
| `MemLp ξ 4 ν` | `SpatialStripTube.fullBoundedValue_memLp hδ b` |
| `MemLp (coordinateWeakDerivative b) 4 ν` | `coordinateWeakDerivative_memLp hδ b` |
| `HasWeakFDeriv` for that same derivative | `fullBoundedValue_hasWeakFDeriv hδ b` |
| actual principal squares to `-1` throughout the ball | `SpatialStripTube.continuationPrincipalInFrame_mul_self (S p) (D p)` in `NativeSelectedContinuationZeroChartsInterior.lean` |

For fixed `p`, define `principal z v = G (p,C.background z,v)` and `lower z v = F (p,C.background z,v)`. `C.background_jet` and `C.feature_smooth` give smoothness of the background on the open strip; on the open strip, the within derivative is the ordinary derivative. Consequently the generic `TauCeti.contDiffOn_of_isWeakCauchyRiemannOn`, with exponent 4, the open complex strip, graph domain `Ω ×ˢ ball 0 C.tube.radius`, and forcing `-lower`, produces smoothness of the original coordinate representative in the interior. Composing with `(S p).tube_smooth` produces physical interior smoothness.

The selected wrappers `nativeContinuation_zero_isWeakCauchyRiemannOn` and `nativeContinuation_zero_smooth_interior` in that file are not direct applications: their parameter is one `HilbertParameters`, their tube is fixed, their native data is `AdmissibleContinuationFamily.data`, and their section cutoff is 1. Their proofs are short templates for the above actual moving adapter. No new interior elliptic regularity theorem is required.

### 2.2 Both original boundaries

The generic theorem `NativeSelectedContinuationZeroCharts.continuation_completed_physicallySmooth_at_track_edge` in `NativeSelectedContinuationZeroChartsFixedBoundary.lean` directly accepts arbitrary `D`, arbitrary `S`, the exact principal/lower identities on the open strip, and the weak CR predicate above. Its remaining geometric inputs are exactly

```lean
g : ℝ × N → M
hg : ContMDiff (𝓘(ℝ).prod IN) I ∞ g
hEmb : Manifold.IsSmoothEmbedding (𝓘(ℝ).prod IN)
  (𝓘(ℝ,ℂ).prod I) ∞ (boundaryTrackGraph g)
hLag : ∀ s, hω.IsLagrangianEmbedding IN (fun q => g (s,q))
hTrace : ∀ s, ((s:ℂ),stripMap ((S p).map b)
  (stripBoundaryPoint side (s:ℂ))) ∈ range (boundaryTrackGraph g)
```

For the lower side use the original identity-neck embedding `j₀` and

```lean
clockT s := compactClock forward p.1 (stripParameter s) -
  compactClock forward 0 (stripParameter s)
g (s,q) := planarGaugeMotion WB (clockT s) (j₀ q)
```

`contDiff_compactClock_stripParameter` supplies the smooth clock. `NativeCylindricalSelectedComparison.movingTrackGraph_isSmoothEmbedding` already proves the graph embedding for every smooth real clock and every original smooth embedding; it is not specialized to a particular neck. The new literal equality `retainedReferenceLowerGauge_eq_actualLower`, together with the existing `lowerSlice_isLagrangian`, supplies the actual Lagrangian slice. `MovingReferenceReadout.relativeTube_sides` supplies the literal trace, after unpacking the range witness.

The upper side uses `continuation_completed_physicallySmooth_at_fixed_edge`, the unchanged original upper embedding and its existing Lagrangian proof. Combining these edges with interior smoothness gives `ContMDiffOn … (stripMap ((S p).map b)) closedStrip`. No smooth-core premise is used at either edge.

`Unconditional.ContinuationBreakingFrames.FramedSectionAt.zero_smooth_closedStrip_moving` is an existing composed proof template for this process. It cannot consume our section directly because its input is a breaking-frame record. Moreover `ContinuationSmoothRecovery.RecoveredMap` deliberately has only smoothness, boundaries, full ends and uniform chord limits: it has no equation or energy field. The merged smooth-recovery work therefore does not already close the native atlas.

### 2.3 Return to the same core and literal equation

`SpatialStripTube.continuation_value_smooth_of_physicalSmooth` in `NativeSelectedContinuationZeroChartsReconstruction.lean` is generic. Use `C.compactFeature`, `C.feature_eq_stripMap`, the actual moving readout

```lean
fun q => relativePhysicalReadout WB forward T₀ C.clock C.readout (p.1,q)
```

and `relativePhysicalReadout_eq_tube`. It gives closed-strip smoothness of the original `ξ`; `mem_core_of_fullBoundedValue_contDiffOn hδ` then places `b` in the same original core. The new core-zero equivalence gives the literal equation for `D p` and `(S p).map b`, with no transformed datum.

## 3. Finite energy: exact additional adapters

A `ContinuationStrip` requires compactified map, both full chords, all compactified sides, closed-strip smoothness, literal equation, and `IntegrableOn (continuationDensity (D p) map) openStrip`. Smoothness alone is insufficient.

### 3.1 Positivity is already contained in retained certificates

The existing anchored transfer requires `0 < δ`; the new section only explicitly asks `0 ≤ δ`. This adds no assumption for the actual selected application: `EdgeMemberSpectralRateWeight` says, for every actual retained chord,

```lean
(∃ gap, AdmissibleWeight δ gap ∧ EndSpectralRealization … gap) ∧ rates
```

and `AdmissibleWeight δ gap` is exactly `0 < δ ∧ δ < gap` (`NativeInterface/Sobolev.lean`). Apply the appropriate outgoing/incoming certificate to the actual input chord, using the same direction split and boundary rewrites as `movingRelativeContinuation_fullEndJets_of_actualRates`. The same original δ is retained.

### 3.2 Longitudinal L² estimate at the actual gauged center

`SpatialStripTube.continuation_centre_memLp_longitudinal_two` in `NativeSelectedContinuationZeroChartsAnchoredLongitudinal.lean` takes original native `u`, `hδ : 0 ≤ δ`, its full end jets, smooth ambient inclusion, and smooth complete input/output paths. It yields

```lean
MemLp (fun z => fderiv ℝ (incl ∘ stripMap u.map) z (1,0)) 2 ν
```

At another `p`, `(S p).map 0` need not solve `D p`. Do not construct a fictitious `ContinuationStrip` for this gauged center. The missing adapter should instead prove its ambient longitudinal derivative differs from that of `u.map` only in a compact longitudinal window. `relativeContinuationTubeGauge_eventually_identity` already proves source-neighborhood identity whenever `|T₀|+3 ≤ |z.1|`, locally uniformly in `T`. Differentiate this literal equality; on the remaining rectangle, closed-strip smoothness bounds the within derivative. The compactly supported difference is L², hence so is the gauged center derivative.

Then the generic

```lean
continuation_memLp_physicalLongitudinal_anchored_two
  (S p) hδpos b hb hξ feature hFeature readout hReadout incl
  hPhysical B hB hBχ hCentre
```

transfers this L² estimate to the actual regional state. All its feature hypotheses are now retained: choose `feature=C.compactFeature` and the moving readout. The actual feature first-derivative bound follows from `C.background_jet` and boundedness of `C.background`; explicitly the derivative norm is at most the background norm. The separately retained `referenceFeature_firstJetBound` is for the raw inverse construction below, not a substitute feature.

### 3.3 The old fixed-tail energy theorem does not directly apply

`Floer.ConfinedContinuationEnergy.continuationFiniteEnergy_of_longitudinal_memLp` in `NativeSelectedContinuationZeroChartsEnergy.lean` requires

```lean
hNeg : A.ExactOnStripData Pminus (Iic 0)
hPos : A.ExactOnStripData Pplus (Ici 1)
```

The moving family has exact Hamiltonian tails only outside the neck-dependent cutoff. Passing `moving_exact_local_tails` does not satisfy those fixed collars.

Its density-bound proof uses `hNeg` and `hPos` only through their `complexStructure` fields, to show equality of J before and after the bounded longitudinal clock. The exact reusable weaker input can be stated as

```lean
hJcap : ∀ z x,
  A.complexStructure.tangentEndomorphism
    ((continuationBoundedLength 1 z.1,z.2),x) =
  A.complexStructure.tangentEndomorphism (z,x)
```

Alternatively generalize the same proof to any nonnegative cutoff. For `D p`, `translatedData_sameComplexStructure` and `data_structure` supply this equality globally, because the original almost-complex structure depends on time and target but not longitude. Copying the compact J-bound argument with `hJcap`, then the final integrability argument, preserves the actual equation, density, physical map and original weight. No new Hamiltonian-tail hypothesis is appropriate. This weaker energy adapter remains unconstructed and unchecked.

The target-normalization hypotheses in that proof are supplied by the actual ambient inclusion and the new `fullAmbientNormalize`, `contMDiffOn_fullAmbientNormalize`, `fullAmbientNormalize_inclusion`, with open domain `ambientSphereOpen` and `inclusion_mem_ambientSphereOpen`.

The full chord fields are already `C.relativeTube_ends`. For compactified sides, finite-source sides come from `relativeTube_sides`; endpoints use those same full chords and `lowerTrack_chordStart`/`lowerTrack_chordFinish`. Their values are independent of neck, so this is a direct endpoint adapter, not an appeal to unspecified closedness of the supports.

## 4. Native-to-weighted coverage in the same raw tube

`CobordismFixedBoundaryCompactTube.exists_nativeWeightedRecovery_variableRate` in `NativeSelectedContinuationZeroChartsNativeRecovery.lean` is already generic and supplies the substantive inverse estimate. Its exact inputs are the original frame F, compact tube T, center and side memberships, smooth F.matrix, smooth center, bounded first derivative of the literal raw feature, weighted S with the literal F-derived trace planes, `S.compactTube=T.tube`, and a chosen `0<r₀≤S.radius/2`. It returns one `η>0` and `K>0` before the candidate map is selected.

For every smooth candidate `v` on the same fixed side embeddings, it then requires

```lean
∀ z ∈ closedStrip, ‖incl (stripMap v z)-incl (stripMap center z)‖ ≤ η
```

and, for that difference `e`,

```lean
∃ rate > δ, ∃ C R, ∀ z ∈ closedStrip, R ≤ |z.1| →
  ‖e z‖ + ‖fderivWithin ℝ e closedStrip z‖ ≤ C * exp (-(rate * |z.1|))
```

It returns an actual regional weighted state, a smooth coordinate representing that same state, literal map equality, and coordinate value/first-jet estimates. Shrinking `r₀` only selects a neighborhood within the original radius; it changes no state space, weight, frame or tube.

All geometric input witnesses are now fields of the same C: `referenceFrame`, `referenceCompactTube`, `referenceLower`, `referenceUpper`, `planes_eq_reference`, `referenceFeature_firstJetBound`, `rawTube`, `raw_compactTube`, `raw_radius`, and `tube_eq_relative_raw`. Rewrite the literal planes equality before applying the supplier. No new chart selection is needed.

For each native `v` at `p`, use

```lean
rawCenter := sectionGaugePhysicalMap WB forward T₀ 0 u.map
rawV := sectionGaugePhysicalMap WB forward p.1 0 v.map
```

These are spatial pullbacks only. Their smoothness and fixed side memberships follow from existing gauge smoothness and exact boundary identities. Neither is asserted to solve an identity-neck equation.

The existing `exists_sameChordContinuation_ambient_firstJetDecay` already allows different continuation data and different tracks for `u` and `v`; it requires the same entire input/output paths and full-end-jet witnesses at the original δ. The new retained-rate EndJets theorem supplies those witnesses for every such native `v`. On common tails both pullback gauges are exactly the identity; source-neighborhood equality transports first derivatives as well, after enlarging the cutoff. Thus the raw difference has precisely the required decay. The original state returned by the raw inverse pushes to `v.map` by the exact gauge cocycle.

The unconstructed part is a joint neighborhood in `P × Maps` making the raw ambient difference ≤η and then this composition with the raw inverse, same-core zero equivalence, and desired value-norm bound. The raw inverse theorem itself is already available.

## 5. Joint compact-open continuity and inverse readout

Current accepted clock results prove continuity for fixed neck, and smoothness jointly in neck and finite strip coordinates. Neither is by itself a theorem of joint continuity on the compactified strip. A concrete local adapter is available without stronger estimates:

1. Fix the same local cutoff `R=|T₀|+2`; obtain its continuous compactification using `exists_continuationBoundedLength_compactification`.
2. Evaluate the smooth `relativeFiniteClock forward T₀` on `(T,(boundedSource c,t))`.
3. `sectionGaugeClock_at_boundedLength` identifies it with the original relative clock on finite source points for every nearby T. Check endpoint constants directly, or extend equality using continuity and density.
4. Compose with `planarGaugeMotion` and continuous evaluation. `ContinuousMap.continuous_of_continuous_uncurry` gives the needed local joint continuity of `(T,v) ↦ sectionGaugePhysicalMap WB forward T₀ T v`; use clock negation/cocycle for the inverse `(T,v) ↦ sectionGaugePhysicalMap WB forward T 0 v`.

This supplies both the forward physical map continuity and the open native coverage neighborhoods in Section 4.

For continuous inverse coordinate readback, `C.referenceCompactTube.exists_continuation_continuous_valueReadout C.rawTube C.raw_compactTube` in `NativeSelectedContinuationZeroChartsPhysicalReadout.lean` already supplies

```lean
∃ r>0, ∃ Oraw open, rawCenter∈Oraw,
  ∃ readRaw : Oraw → (Point →ᵇ Fibre), Continuous readRaw ∧
  ∀ b∈C.rawTube.region, ‖V b‖<r →
    ∀ hb : C.rawTube.map b ∈ Oraw,
      readRaw ⟨C.rawTube.map b,hb⟩ = V b
```

The accepted `exists_gaugedContinuation_continuous_valueReadout` in `NativeSelectedContinuationZeroChartsMovingReadout.lean` handles a fixed gauge. Its proof generalizes directly to the joint preimage open set

```lean
O := {q : P × Maps | sectionGaugePhysicalMap WB forward q.1.1 0 q.2 ∈ Oraw}
read q := readRaw (pull q)
```

using the joint continuity above and `tube_eq_relative_raw`. This keeps the same original raw coordinate. A fixed-neck readout alone is not enough for the native product topology.

## 6. Same-state inverse topology and a section-provenance interface

The existing `SpatialStripTube.exists_relativeSection_value_factorization` in `NativeSelectedContinuationZeroChartsRelativeFactor.lean` already allows an arbitrary normed parameter type and arbitrary real cutoff `n`. Apply it to `P`, the same constructed G/F, and `n=|T₀|+3`. It supplies continuous B and A on `ball 0 radius ×ˢ univ` such that

```lean
Ψ (b,p) = B (V b,p) b + A (V b,p)
B (0,p₀) = L
```

with L literally the same fixed-state spatial linearization.

`exists_isEmbedding_value_parameter_on_relative_zeros` in `NativeSelectedContinuationZeroChartsRelativeTopology.lean` is also generic in the full parameter type. Its essential extra hypotheses are exactly

```lean
hclosed : IsClosed (L.range : Set Y)
hfinite : FiniteDimensional ℝ L.ker
hV : Set.InjOn V (L.ker : Set X)
```

`hV` follows from `C.tube.fullBoundedValue_injective hδ`. The two remaining hypotheses need an accepted constructor for the same actual L. The existing relative geometric Fredholm theorem assumes the state Fredholmness; it does not construct it. The selected moving Fredholm wrapper is tied to another prescribed clock, cutoff 1 and selected-family record. An independently chosen chart's Fredholm operator cannot discharge these hypotheses. The same-chart Fredholm attachment additionally needs `MovingFrameRotationData` for the exact retained `referenceFrame`; the current bound-only construction forgets those transport certificates, so exposing Raw/F/T alone does not meet that hypothesis. This is the exact premise of `actualMovingRetainedChart_isFredholm`, with certified-transport data defined in `NativeSelectedContinuationFredholmCertifiedMovingFrame.lean`; no such constructor is asserted here. The coordinating agent has already communicated the retained raw geometry and cutoff distinctions to the separate index lane.

Ownership update from [issue #170, comment 7566319724](https://github.com/gexahedron/unit-vector-flows-lean/issues/170#issuecomment-7566319724): the certified same-frame/shared-tube adapter belongs to the index lane in [PR #168](https://github.com/gexahedron/unit-vector-flows-lean/pull/168), reported source `8c3790e25b2ec812bb274505c4c35ee33c355432`. That work retains the `T+1` and `|T|+2` source features and both coefficient neighborhoods before choosing one positive minimum radius and constructing Raw/S once. Its analytic inverse center uses the absolute outgoing profile; our spatial reference is the relative T-to-zero pullback. These centers are distinct, including at `forward=false, T=0`, and their raw tubes and coordinate completions must not be identified without a proved transport. The peer source still requires acceptance. This contribution does not duplicate that adapter; joint G/F, recovery and the native local atlas remain in this lane.

There is one API detail: the current existential `RetainedMovingNativeSectionAt` exposes C, Ψ, L, derivative and native identities, but does not expose G/F or the literal equalities `Ψ=spatialRelativeSection …` and `L=spatialLinearization …`. The later atlas should be composed inside the lower MovingAttachment construction while those exact local witnesses are in scope, or a stronger output should retain this provenance. Do not silently infer the required factorization from the weaker public existential statement. Reconstructing coefficients and proving equality on the completed region is another possible route, but it would need an explicit proof.

Finally adapt the existing `exists_continuation_nativeZero_homeomorph_of_closedRange_finiteKer` proof in `NativeSelectedContinuationZeroChartsHomeomorph.lean`: replace its one fixed S/HilbertParameters/cutoff-1 by this same Ψ, the whole P, the actual p-dependent physical map, and restriction to Q. Its argument already combines value embedding, continuous physical readback, native recovery and coverage. There is no need to reprove its functional-analytic estimate. Then restrict the parameter-preserving homeomorphism to nonnegative necks for the boundary chart.

## 7. Work split justified by the exact dependencies

| Future adapter | Prerequisites already present | What remains to construct and check |
| --- | --- | --- |
| Completed zero smoothness | actual weak equation; generic interior/edge PDE theorems; exact original brane identities | full-parameter weak predicate, actual lower track graph inputs, smooth background, closed-strip assembly |
| Actual native recovery | above smoothness; generic coordinate recovery; retained positive δ; original end jets and ambient normalizer | gauged-center L²; weaker J-capping density/energy lemma; compactified side assembly |
| Joint topology of gauge | exact common local tails; bounded-clock compactification; finite relative-clock smoothness | compactified joint continuity of forward and inverse physical map |
| Native-to-weighted coverage | same Raw/F/T retained; generic variable-rate raw inverse; all-native full-end-jet supplier | pullback smoothness/sides/decay, joint open neighborhood, exact pushback and core zero |
| Native inverse readout | generic same-raw continuous readback | joint gauge preimage composition |
| Same-state closed range and finite kernel | actual derivative formula; retained raw geometry and spectral witnesses | separate same-chart index/Fredholm attachment, including certified transports for that same frame and the actual cutoff adapter |
| Local native homeomorphism | generic full-parameter factorization and inverse-zero topology | retain exact G/F/section provenance, compose preceding adapters, restrict to half-space |

These are faithful missing attachments to known analytic results. No paper correction is justified by this analysis. The manuscript's displayed moving relative Hamiltonian uses the same fixed comparison parameters and two translated relative perturbations as `translatedData`. The concrete discrepancy found is in an earlier roadmap claim about an energy theorem's fixed-tail hypotheses; that roadmap claim has already been corrected, and the frozen archived bytes should remain unchanged.
