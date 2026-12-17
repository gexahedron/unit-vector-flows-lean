module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Paper
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmChartData
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformTube

/-!
# Uniform frames of the continuation breaking preglues: statements

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`):
"For each allowed breaking, retain one family of boundary-compatible spatial tubes and framed
physical sections F_b,R about the preglues, with tube radius and background bounds fixed before R.
The source is the published StripW1p δ planes 4 on the original s-coordinate and the target is
StripLp 4; on smooth states the section is exp(δ|s|) times the framed original K residual. The full
endpoint paths and physical boundary tracks are those of K."

This file only states. The statements are generic in an ambient embedding
`incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb` (the published readout target) and a finite-dimensional
FEATURE space `F`; the jet space of the coefficients is `F × (Point →L[ℝ] F)` (feature and its
first strip derivative). One field per clause of the record:

* `FixedCoefficients incl F`: everything chosen BEFORE the neck length: the tube radius `radius`;
  the open coefficient domain `domain`; the two coefficient maps `principal`, `zeroth` (the same
  maps for every neck length); the fixed smooth READOUT `readout : F × X → Amb` with injective
  vertical derivative at the centre of every fixed feature (`readout_injective`); the fixed compact
  set `featureSet` of features, whose frame parts (`frameFeature`) are ACTUAL frame features of
  `incl` (`featureSet_actual`: a point of `M` and the differential of `incl` composed with a linear
  isomorphism) with frame-norm bound `frameNormBound`; the jet bound `jetBound`; and the compact
  background set `backgroundSet = featureSet ×ˢ closedBall 0 jetBound ⊆ domain`
  ("tube radius and background bounds fixed before R");
* `FramedSectionAt … A centre`: at one neck length, the boundary-compatible spatial tube `tube`
  with trace planes `planes` and radius exactly `A.radius` (`tube_radius`), centred at the preglue
  (`centre_map`), with `K`'s full end paths (`full_ends`) and `K`'s boundary tracks on the whole
  coordinate region (`full_sides`), the trace planes equal to the actual brane tangents
  (`lower_tangent`, `upper_tangent`); the actual FEATURES `features` of the centre (in
  `A.featureSet`, smooth on the closed strip), through which the fixed readout reads the tube
  (`readout_tube`: `A.readout (χ z, x) = incl (tube.tube (z, x))`); the background, which on the
  closed strip is the TRUE first jet `(χ z, Dχ z)` of the features (`background_eq`) and lies in
  the compact set fixed before `R` (`background_mem`); the native identification of the fixed
  coefficient maps with `K`'s principal part and zeroth residual in the tube frame
  (`principal_native`, `zeroth_native`); the offset (the weighted residual of the centre,
  `offset_ae`); the section `sectionMap : StripW1p δ planes 4 → StripLp 4` (source and target), the
  restored section (`section_eq`), which on smooth states is `exp(δ|s|) · frame · (K residual)` with
  the weight centred at the original `s = 0` (`physical_residual`); and `core_of_native` (a state
  of the coordinate region whose map is a `K`-strip is a smooth state), as in the published
  `RetainedNativeChart`; and the forward boundary exactness of the tube at FIBRE points of the
  trace planes in the radius ball (`lower_fibre`, `upper_fibre`, the same tracks as `full_sides`);
  `FixedCoefficients` also keeps the injectivity of the vertical readout derivative on the whole
  radius ball over the fixed features (`readout_injective_ball`);
* `BreakingFrameFamily … preglue`: ONE family, the fixed data and a `FramedSectionAt` about
  `preglue R` for every `R ≥ start` ("retain one family");
* `NegativeBreakingFrames incl F … C w u` / `PositiveBreakingFrames …`: the family about the literal
  preglue family `negativeBreakingPreglue C w u` / `positiveBreakingPreglue C w u` of
  `continuation-maps--breaking-preglue`, with a start beyond the preglue threshold (`preglue_at`);
  only the threshold may be increased (`mono`);
* `BreakingFramesOf`: every negative and every positive breaking of one continuation datum, in the
  coordinates of the preglue lane; `PaperBreakingFrames`: every required selected continuation
  problem (`PaperContinuation`, nine constructors), every member, every breaking, with EXACTLY the
  coordinate families of `PaperBreakingPreglue` (same `Classical.choice` witnesses).

**Admissible families, not a canonical one.** `BreakingFrameFamily`, `NegativeBreakingFrames`,
`PositiveBreakingFrames` are TYPES of admissible retained families: their per-neck-length members
(`frames R`) are a per-`R` choice and NO continuity in `R` is stated or used here. The action
`continuation-maps--breaking-equation-continuity` may re-select a neck-continuous member of these
types (with an extra continuity field), keeping every datum fixed before `R`.

**The weight.** `δ` is an index of every statement; consumers instantiate it at the original
retained weight of the selected continuation problem (which the published statements provide only
existentially, see Paper.lean).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

section Generic

variable {X H M Amb : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]

/-- The coefficient data fixed before the neck length, for the ambient embedding `incl` and the
feature space `F`: the tube radius; one open coefficient domain in the jet space
`F × (Point →L[ℝ] F)`; the two coefficient maps on `domain × ball 0 radius`; the fixed smooth
readout `F × X → Amb` with injective vertical derivative at the centre of every fixed feature; one
compact set of features whose frame parts are actual frame features of `incl` (a point of `M` and
the differential of `incl` composed with a linear isomorphism, i.e. `ActualFrameFeature incl`
unfolded) with frame-norm bound `frameNormBound`; the jet bound; and the compact background set
`featureSet ×ˢ closedBall 0 jetBound` inside the domain. -/
structure FixedCoefficients (incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb) (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The tube radius, fixed before the neck length. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The open coefficient domain. -/
  domain : Set (F × (Point →L[ℝ] F))
  domain_open : IsOpen domain
  /-- The principal coefficient (the same map for every neck length). -/
  principal : (F × (Point →L[ℝ] F)) × X → X →L[ℝ] X
  /-- The zeroth-order coefficient (the same map for every neck length). -/
  zeroth : (F × (Point →L[ℝ] F)) × X → X
  principal_smooth : ContDiffOn ℝ ∞ principal (domain ×ˢ ball (0 : X) radius)
  zeroth_smooth : ContDiffOn ℝ ∞ zeroth (domain ×ˢ ball (0 : X) radius)
  /-- The fixed smooth readout of the tubes: feature and fibre coordinate to ambient position. -/
  readout : F × X → Amb
  readout_smooth : ContDiff ℝ ∞ readout
  /-- The fixed compact set of features. -/
  featureSet : Set F
  featureSet_compact : IsCompact featureSet
  /-- The frame part `(t, ambient position, ambient frame matrix)` of a feature. -/
  frameFeature : C(F, CobordismFixedBoundaryFeatures X Amb)
  /-- The frame-norm bound, fixed before the neck length. -/
  frameNormBound : ℝ
  /-- Every fixed feature has an ACTUAL frame part: its position is a point of the embedded target
  and its matrix is the differential of `incl` composed with a linear isomorphism onto the tangent
  space (`ActualFrameFeature incl`). -/
  featureSet_actual : ∀ f ∈ featureSet, ∃ x : M, incl x = (frameFeature f).2.1 ∧
    ∃ e : X ≃L[ℝ] TangentSpace I x, ∀ v, (frameFeature f).2.2 v = mfderiv I 𝓘(ℝ, Amb) incl x (e v)
  /-- The frame matrices of the fixed features are bounded. -/
  featureSet_frameNorm : ∀ f ∈ featureSet, ‖(frameFeature f).2.2‖ ≤ frameNormBound
  /-- The vertical derivative of the readout at the centre of every fixed feature is injective. -/
  readout_injective : ∀ f ∈ featureSet,
    Injective ((fderiv ℝ readout (f, 0)).comp (ContinuousLinearMap.inr ℝ F X))
  /-- The bound of the first strip derivative of the features, fixed before the neck length. -/
  jetBound : ℝ
  /-- One compact set containing every background: the background bound fixed before the neck
  length. -/
  backgroundSet : Set (F × (Point →L[ℝ] F))
  /-- It is the set of jets with feature in the fixed feature set and derivative at most
  `jetBound`. -/
  backgroundSet_eq : backgroundSet = featureSet ×ˢ closedBall 0 jetBound
  backgroundSet_compact : IsCompact backgroundSet
  backgroundSet_subset : backgroundSet ⊆ domain
  /-- The vertical derivative of the readout is injective on the WHOLE ball of the fixed radius
  over every fixed feature (not only at the centre). -/
  readout_injective_ball : ∀ f ∈ featureSet, ∀ v ∈ ball (0 : X) radius,
    Injective ((fderiv ℝ readout (f, v)).comp (ContinuousLinearMap.inr ℝ F X))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]

/-- The framed physical section of the fixed continuation datum `K` about one centre map, with the
fixed coefficient data `A`: the boundary-compatible spatial tube of radius `A.radius` centred at
`centre`, with `K`'s full end paths `output`, `input` and boundary tracks `lower`, `upper`; the
actual features of the centre, read by the fixed readout; the true first-jet background; the
restored section `StripW1p δ planes 4 → StripLp 4` and its physical form on smooth states; and
`core_of_native`. -/
structure FramedSectionAt (K : ContinuationData form) (δ : ℝ)
    (lower upper : ChordInterval → Set M) (lowerBrane upperBrane : ChordInterval → BraneData I M)
    (input output : C(ChordInterval, M)) {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
    (A : FixedCoefficients incl F) (centre : C(Square, M)) where
  /-- The boundary trace planes. -/
  planes : Bool → ℝ → Submodule ℝ X
  /-- The spatial tube. -/
  tube : SpatialStripTube I (M := M) δ planes
  /-- Its radius is the one fixed before the neck length. -/
  tube_radius : tube.radius = A.radius
  /-- It is centred at the given map (the preglue). -/
  centre_map : tube.map 0 = centre
  lower_support : ∀ t, (lowerBrane t).support = lower t
  upper_support : ∀ t, (upperBrane t).support = upper t
  /-- The full end paths are those of `K`'s problem. -/
  full_ends : ∀ x t, tube.map x (chordStart, t) = output t ∧ tube.map x (chordFinish, t) = input t
  /-- On the whole coordinate region the sides lie on `K`'s physical boundary tracks. -/
  full_sides : ∀ x ∈ tube.region, ∀ s,
    tube.map x (stripParameter s, chordStart) ∈ lower (stripParameter s) ∧
    tube.map x (stripParameter s, chordFinish) ∈ upper (stripParameter s)
  /-- **Boundary-compatible fibres, lower side**: at every point `(s, 0)` of the lower boundary, every
  fibre vector of the lower trace plane in the ball of the fixed radius is carried by the tube into
  `K`'s lower track at that source position. -/
  lower_fibre : ∀ (s : ℝ) (v : X), v ∈ planes false s → v ∈ ball (0 : X) A.radius →
    tube.tube ((s, 0), v) ∈ lower (stripParameter s)
  /-- **Boundary-compatible fibres, upper side**: the same on the upper boundary `(s, 1)`. -/
  upper_fibre : ∀ (s : ℝ) (v : X), v ∈ planes true s → v ∈ ball (0 : X) A.radius →
    tube.tube ((s, 1), v) ∈ upper (stripParameter s)
  /-- The lower trace planes are the actual lower brane tangents (smooth states). -/
  lower_tangent : ∀ x ∈ tube.core, ∀ s v,
    tube.frame x (s, 0) v ∈ planes false s ↔
      (lowerBrane (stripParameter s)).TangentAt (stripMap (tube.map x) (s, 0)) v
  /-- The upper trace planes are the actual upper brane tangents (smooth states). -/
  upper_tangent : ∀ x ∈ tube.core, ∀ s v,
    tube.frame x (s, 1) v ∈ planes true s ↔
      (upperBrane (stripParameter s)).TangentAt (stripMap (tube.map x) (s, 1)) v
  /-- The actual features of the centre. -/
  features : C(Square, F)
  /-- They lie in the compact feature set fixed before the neck length. -/
  features_mem : ∀ q, features q ∈ A.featureSet
  features_smooth : ContDiffOn ℝ ∞ (stripMap features) Floer.closedStrip
  /-- **The fixed readout reads the tube**: on the closed strip and the ball of the fixed radius,
  the ambient position of the tube is the fixed readout of the feature and the fibre coordinate. -/
  readout_tube : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : X) A.radius,
    A.readout (stripMap features z, x) = incl (tube.tube (z, x))
  /-- The jet background. -/
  background : Point →ᵇ (F × (Point →L[ℝ] F))
  /-- Every background value lies in the compact set fixed before the neck length. -/
  background_mem : ∀ z, background z ∈ A.backgroundSet
  /-- **The true first jet**: on the closed strip the background is the feature and its strip
  derivative. -/
  background_eq : ∀ z ∈ Floer.closedStrip, background z =
    (stripMap features z, fderivWithin ℝ (stripMap features) Floer.closedStrip z)
  background_smooth : ContDiffOn ℝ ∞ (fun z ↦ background z) Floer.closedStrip
  /-- The fixed principal coefficient is `K`'s principal part in the tube frame. -/
  principal_native : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : X) A.radius,
    A.principal (background z, x) = tube.continuationPrincipalInFrame K z x
  /-- The fixed zeroth coefficient is `K`'s zeroth residual in the tube frame. -/
  zeroth_native : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : X) A.radius,
    A.zeroth (background z, x) = tube.continuationZerothResidualInFrame K z x
  /-- The offset: the weighted residual of the centre, in `L⁴`. -/
  offset : StripLp (E := X) 4
  offset_ae : (offset : Point → X) =ᵐ[volume.restrict Floer.openStrip]
    fun z ↦ Real.exp (δ * |z.1|) • A.zeroth (background z, 0)
  /-- The section. -/
  sectionMap : StripW1p δ planes 4 → StripLp (E := X) 4
  /-- It is the restored section: the completed nonlinear section plus the offset. -/
  section_eq : ∀ x, sectionMap x =
    tube.spatialSection background A.domain A.domain_open A.principal A.zeroth
      (A.principal_smooth.mono (prod_mono subset_rfl (ball_subset_ball tube_radius.le)))
      (A.zeroth_smooth.mono (prod_mono subset_rfl (ball_subset_ball tube_radius.le))) x + offset
  /-- On smooth states the section is `exp(δ|s|)` times the framed `K` residual; the weight is
  centred at the original `s = 0`. -/
  physical_residual : ∀ x ∈ tube.core,
    (sectionMap x : Point → X) =ᵐ[volume.restrict Floer.openStrip] fun z ↦
      Real.exp (δ * |z.1|) • tube.frame x z (continuationNativeResidual K (tube.map x) z)
  /-- **Native maps are smooth states** (as `RetainedNativeChart.core_of_native`): a state of the
  coordinate region whose map is a `K`-strip with `K`'s tracks and ends lies in the smooth core. -/
  core_of_native : ∀ x ∈ tube.region,
    ∀ v : ContinuationStrip K lower upper input output, tube.map x = v.map → x ∈ tube.core

/-- ONE admissible retained family about the centre family `preglue`: the data fixed before the
neck length and, for every `R ≥ start`, a framed physical section about `preglue R` with those data.
The member at each `R` is a per-`R` choice: no continuity in `R` is stated here
(`continuation-maps--breaking-equation-continuity` may re-select a neck-continuous member). -/
structure BreakingFrameFamily (incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb) (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]
    (K : ContinuationData form) (δ : ℝ)
    (lower upper : ChordInterval → Set M) (lowerBrane upperBrane : ChordInterval → BraneData I M)
    (input output : C(ChordInterval, M)) (preglue : ℝ → C(Square, M)) where
  /-- The neck length from which the family is defined. -/
  start : ℝ
  /-- The coefficient data, readout, feature set, tube radius and background set fixed before the
  neck length. -/
  coefficients : FixedCoefficients incl F
  /-- The framed section at every neck length `R ≥ start` (a per-`R` choice). -/
  frames : ∀ R : ℝ, start ≤ R → FramedSectionAt K δ lower upper lowerBrane upperBrane input output
    coefficients (preglue R)

/-- Increasing the threshold keeps every retained datum ("only thresholds may increase"). -/
def BreakingFrameFamily.mono {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
    {K : ContinuationData form} {δ : ℝ}
    {lower upper : ChordInterval → Set M} {lowerBrane upperBrane : ChordInterval → BraneData I M}
    {input output : C(ChordInterval, M)} {preglue : ℝ → C(Square, M)}
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue)
    (R₁ : ℝ) (h : T.start ≤ R₁) :
    BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue where
  start := R₁
  coefficients := T.coefficients
  frames R hR := T.frames R (h.trans hR)

section Breakings

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : StripData form} {L₀ L₁ : Set M}

/-- The retained frames of a negative breaking: one admissible family about the literal preglue
family `negativeBreakingPreglue C w u`, with `K`'s full ends (output = the outer chord `y` of `u`,
input = that of `w`), starting beyond a threshold of the preglue theorem. A per-`R` choice: no
continuity in `R` (`continuation-maps--breaking-equation-continuity` may re-select a neck-continuous
member). -/
structure NegativeBreakingFrames (incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb) (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]
    {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    (lowerBrane upperBrane : ChordInterval → BraneData I M) (δ : ℝ)
    {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y) extends
    BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input y.val
      (negativeBreakingPreglue C w u) where
  /-- The start lies beyond a threshold of the preglue theorem: only `R ≥ start` is used. -/
  preglue_at : NegativeBreakingPreglueAt C w u start

/-- The retained frames of a positive breaking: one admissible family about
`positiveBreakingPreglue C w u`, with `K`'s full ends (output = that of `w`, input = the outer chord
`y` of `u`). A per-`R` choice: no continuity in `R`. -/
structure PositiveBreakingFrames (incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb) (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]
    {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    (lowerBrane upperBrane : ChordInterval → BraneData I M) (δ : ℝ)
    {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x) extends
    BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane y.val output
      (positiveBreakingPreglue C w u) where
  /-- The start lies beyond a threshold of the preglue theorem: only `R ≥ start` is used. -/
  preglue_at : PositiveBreakingPreglueAt C w u start

/-- Increasing the threshold of a negative retained family keeps every retained datum and the
preglue clauses (`NegativeBreakingPreglueAt.mono`). -/
def NegativeBreakingFrames.mono {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
    {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    {lowerBrane upperBrane : ChordInterval → BraneData I M} {δ : ℝ}
    {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u) (R₁ : ℝ) (h : T.start ≤ R₁) :
    NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u where
  toBreakingFrameFamily := T.toBreakingFrameFamily.mono R₁ h
  preglue_at := T.preglue_at.mono h

/-- Increasing the threshold of a positive retained family keeps every retained datum and the
preglue clauses (`PositiveBreakingPreglueAt.mono`). -/
def PositiveBreakingFrames.mono {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
    {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    {lowerBrane upperBrane : ChordInterval → BraneData I M} {δ : ℝ}
    {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u) (R₁ : ℝ) (h : T.start ≤ R₁) :
    PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u where
  toBreakingFrameFamily := T.toBreakingFrameFamily.mono R₁ h
  preglue_at := T.preglue_at.mono h

/-- The raised negative family has the raised start. -/
theorem NegativeBreakingFrames.mono_start {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
    {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    {lowerBrane upperBrane : ChordInterval → BraneData I M} {δ : ℝ}
    {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u) (R₁ : ℝ) (h : T.start ≤ R₁) :
    (T.mono R₁ h).start = R₁ :=
  rfl

/-- The raised positive family has the raised start. -/
theorem PositiveBreakingFrames.mono_start {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
    {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    {lowerBrane upperBrane : ChordInterval → BraneData I M} {δ : ℝ}
    {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u) (R₁ : ℝ) (h : T.start ≤ R₁) :
    (T.mono R₁ h).start = R₁ :=
  rfl

end Breakings

/-- Every negative and every positive breaking of the continuation datum `K` (tracks `lower`,
`upper`, branes `lowerBrane`, `upperBrane`) has retained frames at the weight `δ`, about the preglues
in the coordinates `Cm`, `Cp` of the preglue lane, for the ambient embedding `incl` and the feature
space `F`. -/
def BreakingFramesOf (incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb) (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]
    (K : ContinuationData form) (lower upper : ChordInterval → Set M)
    (lowerBrane upperBrane : ChordInterval → BraneData I M) (δ : ℝ)
    (Pm Pp : StripData form) (L₀m L₁m L₀p L₁p : Set M)
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
    (Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm)
    (Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp) : Prop :=
  (∀ (input : C(ChordInterval, M)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    Nonempty (NegativeBreakingFrames incl F lowerBrane upperBrane δ (Cm x) w u)) ∧
  (∀ (output : C(ChordInterval, M)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    Nonempty (PositiveBreakingFrames incl F lowerBrane upperBrane δ (Cp x) w u))

/-- Retained frames carry the preglue clauses of their start: frames for every breaking give the
preglue statement of `continuation-maps--breaking-preglue` in the same coordinates. -/
theorem BreakingFramesOf.toPreglues {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
    {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    {lowerBrane upperBrane : ChordInterval → BraneData I M} {δ : ℝ}
    {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set M}
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
    {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
    {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}
    (h : BreakingFramesOf incl F K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p
      Cm Cp) :
    BreakingPreglues K lower upper Pm Pp L₀m L₁m L₀p L₁p Cm Cp :=
  ⟨fun input x y w u ↦ (h.1 input x y w u).elim fun T ↦ ⟨T.start, T.preglue_at⟩,
    fun output x y w u ↦ (h.2 output x y w u).elim fun T ↦ ⟨T.start, T.preglue_at⟩⟩

end Generic

/-! ## Every required selected continuation problem -/

section Paper

open JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.CylindricalGraphFredholm

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "D" => Dart E
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Λ" => JainFirst.Analysis.HilbertParameters
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i
local notation "Physical" => originalHeightData hRef Up hUp a
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "CFibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "CAmb" => (D → Vec3)
local notation "CFeature" => (ℝ × CobordismFixedBoundaryFeatures CFibre CAmb)
local notation "CJet" => (CFeature × (Point →L[ℝ] CFeature))
local notation "CIncl" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "RD" => RemainingDart edge
local notation "MFibre" => ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
  (RD → EuclideanSpace ℝ (Fin 2)))
local notation "MAmb" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "MFeatureBase" => CobordismFixedBoundaryFeatures MFibre MAmb
local notation "MFeature" => (Point × (ℝ × MFeatureBase))
local notation "MJet" => (MFeature × (Point →L[ℝ] MFeature))
local notation "MIncl" => cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge)

set_option synthInstance.maxHeartbeats 160000 in
/-- The compact jet space is proper (finite-dimensional). -/
local instance compactFramesJetProper : ProperSpace CJet := by
  let _ : FiniteDimensional ℝ (CFibre →L[ℝ] CAmb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ CFeature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] CFeature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ CJet

local instance movingFramesFeatureBaseNormedGroup : NormedAddCommGroup MFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingFramesFeatureBaseNormedSpace : NormedSpace ℝ MFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingFramesFeatureNormedSpace : NormedSpace ℝ MFeature := Prod.normedSpace
local instance movingFramesFeatureDerivativeNormedSpace :
    NormedSpace ℝ (Point →L[ℝ] MFeature) := by
  let _ : SMulCommClass ℝ ℝ MFeature := smulCommClass_self ℝ MFeature
  exact ContinuousLinearMap.toNormedSpace
local instance movingFramesJetNormedSpace : NormedSpace ℝ MJet := Prod.normedSpace

set_option synthInstance.maxHeartbeats 160000 in
/-- The moving jet space is proper (finite-dimensional). -/
local instance movingFramesJetProper : ProperSpace MJet := by
  let _ : FiniteDimensional ℝ (MFibre →L[ℝ] MAmb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ MFeature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] MFeature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ MJet

local instance movingFramesTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance movingFramesTraceManifold : IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- **The recorded statement for one required selected continuation problem**, at the weight `δ`
(an index; consumers instantiate it at the original retained weight): for every member of the
stored family (the selected regular member included), every negative and every positive breaking
carries retained frames about the preglue family of `continuation-maps--breaking-preglue` in
EXACTLY the coordinates of `PaperBreakingPreglue` (the same terms, hence the same
`Classical.choice` witnesses; checked by `PaperBreakingFrames.toPreglue`), with `K`'s tracks and the
actual branes, read by the published ambient inclusion (sphere product for the eight compact
constructors, edge-first ambient for `selectedMoving`). -/
def PaperBreakingFrames (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) : Prop :=
  match problem with
  | .ordinary Pm Pp s Kf => ∀ b,
      BreakingFramesOf CIncl CFeature (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ edgeStage s) (fun _ ↦ B₀) (fun _ ↦ nativeStageBrane s) δ (Pm.data s) (Pp.data s)
        G.vertexConstraint (edgeStage s) G.vertexConstraint (edgeStage s)
        (stageCoordinates G φ Pm s) (stageCoordinates G φ Pp s)
  | .compactPhysical i Kf => ∀ b,
      BreakingFramesOf CIncl CFeature (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y i).support) (fun _ ↦ B₀) (fun _ ↦ Y i) δ (Physical i) (Physical i)
        G.vertexConstraint (Y i).support G.vertexConstraint (Y i).support
        (cylCompactCoordinates G φ hR small edge _ i (paperEnd hQ i))
        (cylCompactCoordinates G φ hR small edge _ i (paperEnd hQ i))
  | .compactFinal i Kf => ∀ b,
      BreakingFramesOf CIncl CFeature (Kf.family.data b)
        (fun _ ↦ chordFinalLower (Physical i) G.vertexConstraint) (fun _ ↦ (Y i).support)
        (fun _ ↦ ContinuationWeight.chordFinalLowerBrane (Physical i) B₀) (fun _ ↦ Y i) δ
        (originalFinalData hRef Up hUp a i) (originalFinalData hRef Up hUp a i)
        (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support
        (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support
        (cylFinalCoordinates G φ hR small edge _ _ rfl i (paperEnd hQ i))
        (cylFinalCoordinates G φ hR small edge _ _ rfl i (paperEnd hQ i))
  | .ordinaryToIncoming Pord s Kf => ∀ b,
      BreakingFramesOf CIncl CFeature (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y (s, false)).support) (fun _ ↦ B₀) (fun _ ↦ Y (s, false)) δ
        (Pord.data s) (Physical (s, false))
        G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support
        (stageCoordinatesOn G φ Pord s
          (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
        (cylCompactCoordinates G φ hR small edge _ (s, false) (paperEnd hQ (s, false)))
  | .incomingToOrdinary Pord s Kf => ∀ b,
      BreakingFramesOf CIncl CFeature (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y (s, false)).support) (fun _ ↦ B₀) (fun _ ↦ Y (s, false)) δ
        (Physical (s, false)) (Pord.data s)
        G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support
        (cylCompactCoordinates G φ hR small edge _ (s, false) (paperEnd hQ (s, false)))
        (stageCoordinatesOn G φ Pord s
          (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
  | .selectedCompact pminus pplus i Kf => ∀ b,
      BreakingFramesOf CIncl CFeature (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y i).support) (fun _ ↦ B₀) (fun _ ↦ Y i) δ (Q.data pminus i) (Q.data pplus i)
        G.vertexConstraint (Y i).support G.vertexConstraint (Y i).support
        (cylCompactCoordinates G φ hR small edge _ i (hQ pminus i).2.2.2.2.2.1)
        (cylCompactCoordinates G φ hR small edge _ i (hQ pplus i).2.2.2.2.2.1)
  | .ordinaryToSelectedIncoming Pord s p Kf => ∀ b,
      BreakingFramesOf CIncl CFeature (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y (s, false)).support) (fun _ ↦ B₀) (fun _ ↦ Y (s, false)) δ
        (Pord.data s) (Q.data p (s, false))
        G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support
        (stageCoordinatesOn G φ Pord s
          (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
        (cylCompactCoordinates G φ hR small edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1)
  | .selectedIncomingToOrdinary Pord s p Kf => ∀ b,
      BreakingFramesOf CIncl CFeature (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y (s, false)).support) (fun _ ↦ B₀) (fun _ ↦ Y (s, false)) δ
        (Q.data p (s, false)) (Pord.data s)
        G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support
        (cylCompactCoordinates G φ hR small edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1)
        (stageCoordinatesOn G φ Pord s
          (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
  | .selectedMoving s he p bCyl forward Kf => ∀ c,
      BreakingFramesOf MIncl MFeature (Kf.family.data c)
        (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward)
        (fun _ ↦ (upperBrane edge hR s).support)
        (regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := a) hRef Up hUp WB forward)
        (regularityMovingUpperBrane (edge := edge) WB s forward) δ
        (retainedData hQ W p s bCyl) (retainedData hQ W p s bCyl)
        (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward
          chordStart) (upperBrane edge hR s).support
        (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward
          chordFinish) (upperBrane edge hR s).support
        (movingCollarCoordinates G φ edge hR hRef Up hUp WB a (paperEnd hQ) _
          (retainedData_hamiltonian_zero hQ W s p bCyl) s he forward chordStart (!forward)
          (track_start_eq G φ edge hR hRef Up hUp WB a forward Kf.lower_negative_collar))
        (movingCollarCoordinates G φ edge hR hRef Up hUp WB a (paperEnd hQ) _
          (retainedData_hamiltonian_zero hQ W s p bCyl) s he forward chordFinish forward
          (track_finish_eq G φ edge hR hRef Up hUp WB a forward Kf.lower_positive_collar))

/-- **Same witnesses.** The frames statement is about exactly the preglue families of
`PaperBreakingPreglue`: it implies that statement for the same problem, a check that type-checks only
because every coordinate term is literally the one of `PaperBreakingPreglue`. -/
theorem PaperBreakingFrames.toPreglue (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (h : PaperBreakingFrames hQ W ordinaryAxes F aL δ problem) :
    PaperBreakingPreglue hQ W ordinaryAxes F aL problem := by
  cases problem with
  | ordinary Pm Pp s Kf => exact fun b ↦ (h b).toPreglues
  | compactPhysical i Kf => exact fun b ↦ (h b).toPreglues
  | compactFinal i Kf => exact fun b ↦ (h b).toPreglues
  | ordinaryToIncoming Pord s Kf => exact fun b ↦ (h b).toPreglues
  | incomingToOrdinary Pord s Kf => exact fun b ↦ (h b).toPreglues
  | selectedCompact pminus pplus i Kf => exact fun b ↦ (h b).toPreglues
  | ordinaryToSelectedIncoming Pord s p Kf => exact fun b ↦ (h b).toPreglues
  | selectedIncomingToOrdinary Pord s p Kf => exact fun b ↦ (h b).toPreglues
  | selectedMoving s he p bCyl forward Kf => exact fun c ↦ (h c).toPreglues

end Paper

end JainFirst.Unconditional.ContinuationBreakingFrames
