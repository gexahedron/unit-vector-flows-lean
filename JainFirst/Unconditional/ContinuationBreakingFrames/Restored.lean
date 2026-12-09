module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsReconstruction
public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation

/-!
# The restored continuation section at an arbitrary centre

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`),
generic layer.

The published continuation sections (`exists_fixedSphereProduct_nativeContinuationSection_withGeometry`,
`exists_planarGauge_nativeContinuationSection`) are centred at SOLUTIONS: their smooth-core formula
needs the centre coefficient to vanish. A breaking preglue does not solve the equation on its splice
window, so its section is the RESTORED one: the completed nonlinear section of the tube
(`SpatialStripTube.spatialSection`, which subtracts the centre value of the zeroth coefficient) plus
the offset, the weighted zeroth coefficient of the centre:

`restoredSection S bg U G F offset x = S.spatialSection bg U G F x + offset`,
`offset =ᵐ exp(δ|s|) · F(bg z, 0)`.

For ANY continuation datum `K` whose principal part and zeroth residual in the tube frame are read by
`G` and `F` on the open strip:

* `restoredSection_physical`: on every smooth state `x` of the tube the section is
  `exp(δ|z.1|) · S.frame x z (continuationNativeResidual K (S.map x) z)` (weight centred at the
  original `s = 0`);
* `restoredSection_zero`: its value at the centre is the offset;
* `restoredSection_smooth`: it is smooth on the coordinate region;
* `hasFDerivAt_restoredSection_zero`: its derivative at the centre is the spatial linearization;
* `offset_ae_residual`: the offset is the weighted framed residual of the centre.

`core_of_native_of_readout`: if a fixed smooth readout reads the tube through smooth features,
every state of the coordinate region whose map is a `K`-strip is a smooth state (the published
proof of `RetainedNativeChart.core_of_native`, NativeSelectedContinuationRegularityCompact.lean,
from the readout identity).

`framedSectionAt_of_restored` assembles the record `FramedSectionAt` from a tube with the fixed
radius, the features of the centre read by the fixed readout, the true first-jet background in the
fixed set and the native identifications; the physical clause and `core_of_native` are proved, not
assumed. No hypothesis on the centre (smoothness, equation) is used here.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

variable {X H M Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ X}

section Restored

variable (S : SpatialStripTube I (M := M) δ planes)
  (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (G : Z × X → X →L[ℝ] X) (F : Z × X → X)
  (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 S.radius)) (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 S.radius))
  (offset : StripLp (E := X) 4)

/-- The restored section: the completed nonlinear section of the tube plus the offset. -/
def restoredSection (x : StripW1p δ planes 4) : StripLp (E := X) 4 :=
  S.spatialSection background U hU G F hG hF x + offset

/-- The value at the centre is the offset. -/
theorem restoredSection_zero : restoredSection S background U hU G F hG hF offset 0 = offset := by
  simp only [restoredSection, SpatialStripTube.spatialSection_zero, zero_add]

/-- The restored section is smooth on the coordinate region. -/
theorem restoredSection_smooth (hBg : background ∈ boundedCompositionDomain U) :
    ContDiffOn ℝ ∞ (restoredSection S background U hU G F hG hF offset) S.region :=
  (S.spatialSection_smooth background U hU G F hG hF hBg).add contDiffOn_const

/-- The derivative at the centre is the spatial linearization (the offset is constant). -/
theorem hasFDerivAt_restoredSection_zero (hBg : background ∈ boundedCompositionDomain U) :
    HasFDerivAt (restoredSection S background U hU G F hG hF offset)
      (S.spatialLinearization background U hU G F hG hF) 0 :=
  (S.spatialSection_hasFDerivAt_zero background U hU G F hG hF hBg).add_const offset

/-- **The physical clause.** On every smooth state the restored section is `exp(δ|s|)` times the
framed residual of the continuation datum `K`, provided `G`, `F` read `K`'s principal part and
zeroth residual in the tube frame and the offset is the weighted centre coefficient. -/
theorem restoredSection_physical (K : ContinuationData form)
    (hBg : background ∈ boundedCompositionDomain U)
    (hGK : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : X) S.radius,
      G (background z, x) = S.continuationPrincipalInFrame K z x)
    (hFK : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : X) S.radius,
      F (background z, x) = S.continuationZerothResidualInFrame K z x)
    (hOff : (offset : Point → X) =ᵐ[volume.restrict Floer.openStrip]
      fun z ↦ Real.exp (δ * |z.1|) • F (background z, 0))
    {b : StripW1p δ planes 4} (hb : b ∈ S.core) :
    (restoredSection S background U hU G F hG hF offset b : Point → X)
      =ᵐ[volume.restrict Floer.openStrip] fun z ↦
        Real.exp (δ * |z.1|) • S.frame b z (continuationNativeResidual K (S.map b) z) := by
  obtain ⟨ξ, hξ, hJet⟩ := S.core_realized hb
  have h := stripSpatialSection_smoothCore δ planes 4 (fiberFeatureBackground (V := X) background)
    (fiberFeatureReader (Z := Z) S.fullBoundedValue) G (fiberHadamardFactor F)
    (U ×ˢ ball 0 S.radius) hG.continuousOn (S.spatialHadamard_smooth U hU F hF).continuousOn
    ξ b (S.spatialFeatures_mem_domain background U hBg (S.core_subset_region hb)) hJet
  have hadd := Lp.coeFn_add (S.spatialSection background U hU G F hG hF b) offset
  filter_upwards [h, hOff, hadd,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with w hw hoff hsum hwS
  have hwC : w ∈ Floer.closedStrip := Ioo_subset_Icc_self hwS
  have hx : ξ w ∈ ball 0 S.radius :=
    S.value_smooth ξ b hξ hJet ⟨w, hwC⟩ ▸ S.value_ball (S.core_subset_region hb) ⟨w, hwC⟩
  have hFactor := sub_eq_fiberHadamardFactor_apply isOpen_ball (convex_ball (0 : X) S.radius)
    (mem_ball_self S.radius_pos) hF (hBg (subset_closure (mem_range_self w))) hx
  have hc := S.frame_continuationResidual_eq_coefficients K hb ξ hξ hJet hwS
  simp only [fiberFeatureBackground_apply, fiberFeatureReader_apply, Prod.mk_add_mk,
    add_zero, zero_add, S.fullBoundedValue_smooth ξ b hξ hJet hwC, ← hFactor] at hw
  change ((S.spatialSection background U hU G F hG hF b + offset : StripLp (E := X) 4) : Point → X) w
    = _
  rw [hsum, Pi.add_apply, hoff, hc, ← hGK w hwS (ξ w) hx, ← hFK w hwS (ξ w) hx]
  unfold SpatialStripTube.spatialSection
  rw [hw, ← smul_add]
  congr 1
  abel

/-- The offset is the weighted framed residual of the centre map. -/
theorem offset_ae_residual (K : ContinuationData form)
    (hFK : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : X) S.radius,
      F (background z, x) = S.continuationZerothResidualInFrame K z x)
    (hOff : (offset : Point → X) =ᵐ[volume.restrict Floer.openStrip]
      fun z ↦ Real.exp (δ * |z.1|) • F (background z, 0)) :
    (offset : Point → X) =ᵐ[volume.restrict Floer.openStrip] fun z ↦
      Real.exp (δ * |z.1|) • S.frame 0 z (continuationNativeResidual K (S.map 0) z) := by
  filter_upwards [hOff, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hz hzS
  rw [hz, hFK z hzS 0 (mem_ball_self S.radius_pos),
    S.continuationZerothResidualInFrame_eq_framed_origin K hzS]

end Restored

/-- A compact set of backgrounds inside the domain gives the bounded-composition domain. -/
theorem mem_boundedCompositionDomain_of_mem {B U : Set Z} (hB : IsClosed B) (hBU : B ⊆ U)
    (f : Point →ᵇ Z) (hf : ∀ z, f z ∈ B) : f ∈ boundedCompositionDomain U :=
  (closure_minimal (by rintro _ ⟨z, rfl⟩; exact hf z) hB).trans hBU

/-- **Native maps are smooth states.** If a fixed smooth readout reads the tube through features
that are smooth on the closed strip, every state of the coordinate region whose map is a `K`-strip
lies in the smooth core. This is the published proof of `RetainedNativeChart.core_of_native`
(`exists_actualCompactContinuation_regularChart`): smoothness of the physical map gives smoothness
of the coordinate value (`continuation_value_smooth_of_physicalSmooth`), hence membership in the
core (`mem_core_of_fullBoundedValue_contDiffOn`, `0 ≤ δ`). -/
theorem core_of_native_of_readout [FiniteDimensional ℝ X] {Amb F : Type} [NormedAddCommGroup Amb]
    [NormedSpace ℝ Amb] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (hδ : 0 ≤ δ)
    (S : SpatialStripTube I (M := M) δ planes) (incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb)
    (features : C(Square, F)) (hFeat : ContDiffOn ℝ ∞ (stripMap features) Floer.closedStrip)
    (readout : F × X → Amb) (hReadout : ContDiff ℝ ∞ readout)
    (hRead : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : X) S.radius,
      readout (stripMap features z, x) = incl (S.tube (z, x)))
    (K : ContinuationData form) (lower upper : ChordInterval → Set M)
    (input output : C(ChordInterval, M)) :
    ∀ x ∈ S.region, ∀ v : ContinuationStrip K lower upper input output, S.map x = v.map →
      x ∈ S.core := by
  intro x hx v hv
  have hSmooth : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map x)) Floer.closedStrip := by
    rw [hv]
    exact v.smooth
  exact S.mem_core_of_fullBoundedValue_contDiffOn hδ hx
    (S.continuation_value_smooth_of_physicalSmooth incl features hFeat readout hReadout hRead hx
      hSmooth)

section Assemble

variable {Amb F : Type} [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]

/-- **Assembly of the record at one neck length.** A tube of the fixed radius about `centre` with
`K`'s full ends, tracks and brane tangents, the features of the centre (in the fixed feature set,
smooth, read by the fixed readout), the true first-jet background in the fixed compact set, the
native identification of the fixed coefficients and the weighted centre coefficient as offset give
the framed section; its section is the restored section, the physical clause is proved by
`restoredSection_physical` and `core_of_native` by `core_of_native_of_readout`; the last two
arguments are the forward boundary exactness of the tube at fibre points of the trace planes. -/
def framedSectionAt_of_restored [FiniteDimensional ℝ X] [FiniteDimensional ℝ F] (hδ : 0 ≤ δ)
    (K : ContinuationData form)
    {lower upper : ChordInterval → Set M} {lowerBrane upperBrane : ChordInterval → BraneData I M}
    {input output : C(ChordInterval, M)} {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
    (A : FixedCoefficients incl F) {centre : C(Square, M)}
    (S : SpatialStripTube I (M := M) δ planes) (hRad : S.radius = A.radius)
    (hCentre : S.map 0 = centre)
    (hLowSupp : ∀ t, (lowerBrane t).support = lower t)
    (hUpSupp : ∀ t, (upperBrane t).support = upper t)
    (hEnds : ∀ x t, S.map x (chordStart, t) = output t ∧ S.map x (chordFinish, t) = input t)
    (hSides : ∀ x ∈ S.region, ∀ s,
      S.map x (stripParameter s, chordStart) ∈ lower (stripParameter s) ∧
      S.map x (stripParameter s, chordFinish) ∈ upper (stripParameter s))
    (hLowTan : ∀ x ∈ S.core, ∀ s v,
      S.frame x (s, 0) v ∈ planes false s ↔
        (lowerBrane (stripParameter s)).TangentAt (stripMap (S.map x) (s, 0)) v)
    (hUpTan : ∀ x ∈ S.core, ∀ s v,
      S.frame x (s, 1) v ∈ planes true s ↔
        (upperBrane (stripParameter s)).TangentAt (stripMap (S.map x) (s, 1)) v)
    (features : C(Square, F)) (hFeatMem : ∀ q, features q ∈ A.featureSet)
    (hFeatSmooth : ContDiffOn ℝ ∞ (stripMap features) Floer.closedStrip)
    (hRead : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : X) A.radius,
      A.readout (stripMap features z, x) = incl (S.tube (z, x)))
    (background : Point →ᵇ (F × (Point →L[ℝ] F))) (hBgMem : ∀ z, background z ∈ A.backgroundSet)
    (hBgEq : ∀ z ∈ Floer.closedStrip, background z =
      (stripMap features z, fderivWithin ℝ (stripMap features) Floer.closedStrip z))
    (hBgSmooth : ContDiffOn ℝ ∞ (fun z ↦ background z) Floer.closedStrip)
    (hGK : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : X) A.radius,
      A.principal (background z, x) = S.continuationPrincipalInFrame K z x)
    (hFK : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : X) A.radius,
      A.zeroth (background z, x) = S.continuationZerothResidualInFrame K z x)
    (offset : StripLp (E := X) 4)
    (hOff : (offset : Point → X) =ᵐ[volume.restrict Floer.openStrip]
      fun z ↦ Real.exp (δ * |z.1|) • A.zeroth (background z, 0))
    (hLowFib : ∀ (s : ℝ) (v : X), v ∈ planes false s → v ∈ ball (0 : X) A.radius →
      S.tube ((s, 0), v) ∈ lower (stripParameter s))
    (hUpFib : ∀ (s : ℝ) (v : X), v ∈ planes true s → v ∈ ball (0 : X) A.radius →
      S.tube ((s, 1), v) ∈ upper (stripParameter s)) :
    FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre where
  planes := planes
  tube := S
  tube_radius := hRad
  centre_map := hCentre
  lower_support := hLowSupp
  upper_support := hUpSupp
  full_ends := hEnds
  full_sides := hSides
  lower_fibre := hLowFib
  upper_fibre := hUpFib
  lower_tangent := hLowTan
  upper_tangent := hUpTan
  features := features
  features_mem := hFeatMem
  features_smooth := hFeatSmooth
  readout_tube := hRead
  background := background
  background_mem := hBgMem
  background_eq := hBgEq
  background_smooth := hBgSmooth
  principal_native := hGK
  zeroth_native := hFK
  offset := offset
  offset_ae := hOff
  sectionMap := restoredSection S background A.domain A.domain_open A.principal A.zeroth
    (A.principal_smooth.mono (prod_mono subset_rfl (ball_subset_ball hRad.le)))
    (A.zeroth_smooth.mono (prod_mono subset_rfl (ball_subset_ball hRad.le))) offset
  section_eq _ := rfl
  physical_residual _ hx :=
    restoredSection_physical S background A.domain A.domain_open A.principal A.zeroth
      (A.principal_smooth.mono (prod_mono subset_rfl (ball_subset_ball hRad.le)))
      (A.zeroth_smooth.mono (prod_mono subset_rfl (ball_subset_ball hRad.le))) offset K
      (mem_boundedCompositionDomain_of_mem A.backgroundSet_compact.isClosed
        A.backgroundSet_subset background hBgMem)
      (fun z hz y hy ↦ hGK z hz y (hRad ▸ hy)) (fun z hz y hy ↦ hFK z hz y (hRad ▸ hy)) hOff hx
  core_of_native := core_of_native_of_readout hδ S incl features hFeatSmooth A.readout
    A.readout_smooth (fun z hz y hy ↦ hRead z hz y (hRad ▸ hy)) K lower upper input output

end Assemble

/-! ## Consequences on the record -/

section Record

variable {Amb F : Type} [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set M} {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)} {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : C(Square, M)}
  (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)

/-- The background of the record lies in the bounded-composition domain of the fixed domain. -/
theorem FramedSectionAt.background_mem_domain :
    W.background ∈ boundedCompositionDomain A.domain :=
  mem_boundedCompositionDomain_of_mem A.backgroundSet_compact.isClosed A.backgroundSet_subset
    W.background W.background_mem

/-- The value of the section at the centre is the offset. -/
theorem FramedSectionAt.sectionMap_zero : W.sectionMap 0 = W.offset := by
  rw [W.section_eq, SpatialStripTube.spatialSection_zero, zero_add]

/-- The value at the centre is the weighted framed residual of the centre map (the preglue). -/
theorem FramedSectionAt.sectionMap_zero_ae :
    (W.sectionMap 0 : Point → X) =ᵐ[volume.restrict Floer.openStrip] fun z ↦
      Real.exp (δ * |z.1|) • W.tube.frame 0 z (continuationNativeResidual K centre z) := by
  have h := W.physical_residual 0 W.tube.zero_mem_core
  rwa [W.centre_map] at h

/-- The section is smooth on the coordinate region. -/
theorem FramedSectionAt.sectionMap_smooth : ContDiffOn ℝ ∞ W.sectionMap W.tube.region := by
  have h := (W.tube.spatialSection_smooth W.background A.domain A.domain_open A.principal A.zeroth
    (A.principal_smooth.mono (prod_mono subset_rfl (ball_subset_ball W.tube_radius.le)))
    (A.zeroth_smooth.mono (prod_mono subset_rfl (ball_subset_ball W.tube_radius.le)))
    W.background_mem_domain).add (contDiffOn_const (c := W.offset))
  exact h.congr fun x _ ↦ W.section_eq x

/-- The derivative of the section at the centre is the spatial linearization of the record. -/
theorem FramedSectionAt.hasFDerivAt_sectionMap_zero :
    HasFDerivAt W.sectionMap
      (W.tube.spatialLinearization W.background A.domain A.domain_open A.principal A.zeroth
        (A.principal_smooth.mono (prod_mono subset_rfl (ball_subset_ball W.tube_radius.le)))
        (A.zeroth_smooth.mono (prod_mono subset_rfl (ball_subset_ball W.tube_radius.le)))) 0 := by
  have h := (W.tube.spatialSection_hasFDerivAt_zero W.background A.domain A.domain_open
    A.principal A.zeroth
    (A.principal_smooth.mono (prod_mono subset_rfl (ball_subset_ball W.tube_radius.le)))
    (A.zeroth_smooth.mono (prod_mono subset_rfl (ball_subset_ball W.tube_radius.le)))
    W.background_mem_domain).add_const W.offset
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ W.section_eq x)

/-- The strip derivative of the retained features is bounded by the jet bound fixed before the neck
length. -/
theorem FramedSectionAt.features_deriv_le {z : Point} (hz : z ∈ Floer.closedStrip) :
    ‖fderivWithin ℝ (stripMap W.features) Floer.closedStrip z‖ ≤ A.jetBound := by
  have h := W.background_mem z
  rw [A.backgroundSet_eq, W.background_eq z hz] at h
  simpa using h.2

end Record

end JainFirst.Unconditional.ContinuationBreakingFrames
