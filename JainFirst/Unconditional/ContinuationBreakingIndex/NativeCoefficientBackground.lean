module

public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficients
public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius
public import JainFirst.Unconditional.ContinuationBreakingIndex.CoordinateJets
public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
public import JainFirst.Pairwise.NativeSelectedContinuationSectionBackground
import all JainFirst.Floer.StripDomain

/-!
# Actual finite coefficient data around the recovered map

The original fixed continuation coefficients are translated using the first jet
of the same correction.  That jet is bounded by the native end-jet theorem and
the original compact injective readout.  A smaller local radius gives an open
background domain with a strict fibre margin.  The original pregluing source,
correction, weight, planes and continuation datum remain fixed.

This constructs fixed-datum native coefficients.  The full Hilbert-parameter
family and the native zero-neighbourhood attachment are separate obligations.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationBreakingIndex

open Floer NativeInterface.V2 Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

section Algebra

variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

local notation "Augmented" => Z × (X × (Point →L[ℝ] X))

/-- The literal original coefficient argument after shifting by the stored
correction value. -/
def shiftedCoefficientArgument (p : Augmented × X) : Z × X :=
  (p.1.1, p.1.2.1 + p.2)

/-- The principal coefficient in the recentered physical tube. -/
def shiftedPrincipal (G : Z × X → X →L[ℝ] X) (p : Augmented × X) : X →L[ℝ] X :=
  G (shiftedCoefficientArgument p)

/-- The zeroth coefficient includes the literal two source derivatives of
the correction; omitting either term would change the physical equation. -/
def shiftedZeroth (G : Z × X → X →L[ℝ] X) (F : Z × X → X)
    (p : Augmented × X) : X :=
  p.1.2.2 (1, 0) + G (shiftedCoefficientArgument p) (p.1.2.2 (0, 1)) +
    F (shiftedCoefficientArgument p)

/-- An open background domain with room for all local fibre displacements. -/
def shiftedCoefficientDomain (U : Set Z) (s : ℝ) : Set Augmented :=
  U ×ˢ (ball 0 s ×ˢ univ)

omit [NormedSpace ℝ Z] in
theorem shiftedCoefficientDomain_isOpen {U : Set Z} (hU : IsOpen U) (s : ℝ) :
    IsOpen (shiftedCoefficientDomain (X := X) U s) := hU.prod (isOpen_ball.prod isOpen_univ)

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem shiftedCoefficientArgument_mem {U : Set Z} {r s r₀ : ℝ} (hMargin : s + r ≤ r₀)
    {p : Augmented × X} (hp : p ∈ shiftedCoefficientDomain U s ×ˢ ball 0 r) :
    shiftedCoefficientArgument p ∈ U ×ˢ ball 0 r₀ := by
  refine ⟨hp.1.1, mem_ball_zero_iff.mpr ?_⟩
  have hξ := mem_ball_zero_iff.mp hp.1.2.1
  have hx := mem_ball_zero_iff.mp hp.2
  exact (norm_add_le _ _).trans_lt ((add_lt_add hξ hx).trans_le hMargin)

theorem shiftedCoefficients_smooth {U : Set Z} {r s r₀ : ℝ} (hMargin : s + r ≤ r₀)
    {G : Z × X → X →L[ℝ] X} {F : Z × X → X}
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 r₀))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 r₀)) :
    ContDiffOn ℝ ∞ (shiftedPrincipal G) (shiftedCoefficientDomain U s ×ˢ ball 0 r) ∧
      ContDiffOn ℝ ∞ (shiftedZeroth G F) (shiftedCoefficientDomain U s ×ˢ ball 0 r) := by
  have hArg : ContDiff ℝ ∞ (shiftedCoefficientArgument (Z := Z) (X := X)) :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.add contDiff_snd)
  have hPrincipal := hG.comp hArg.contDiffOn (fun _ hp ↦ shiftedCoefficientArgument_mem hMargin hp)
  have hZeroth := hF.comp hArg.contDiffOn (fun _ hp ↦ shiftedCoefficientArgument_mem hMargin hp)
  have hJet (a : Point) : ContDiff ℝ ∞ (fun p : Augmented × X ↦ p.1.2.2 a) :=
    contDiff_fst.snd.snd.clm_apply contDiff_const
  exact ⟨hPrincipal, ((hJet (1, 0)).contDiffOn.add
    (hPrincipal.clm_apply (hJet (0, 1)).contDiffOn)).add hZeroth⟩

end Algebra

variable {X H M Amb : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : C(Square, M)}

local notation "OldJet" => F × (Point →L[ℝ] F)
local notation "CorrectionJet" => X × (Point →L[ℝ] X)
local notation "AugmentedJet" => OldJet × CorrectionJet

variable (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)

/-- Actual local coefficient data, constructed below from the original fixed
coefficients and the recovered strip.  The displayed coefficients themselves
are the explicit translated original functions. -/
structure RecenteredFixedCoefficients (b : StripW1p δ S.planes 4) (hb : b ∈ S.tube.core) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ (recenteredTube S.tube b hb).radius
  background : Point →ᵇ AugmentedJet
  domain : Set AugmentedJet
  domain_open : IsOpen domain
  background_mem : background ∈ boundedCompositionDomain domain
  background_smooth : ContDiffOn ℝ ∞ (fun z ↦ background z) closedStrip
  principal_smooth : ContDiffOn ℝ ∞ (shiftedPrincipal A.principal) (domain ×ˢ ball 0 radius)
  zeroth_smooth : ContDiffOn ℝ ∞ (shiftedZeroth A.principal A.zeroth) (domain ×ˢ ball 0 radius)
  principal_native : ∀ z ∈ openStrip, ∀ x ∈ ball (0 : X) radius,
    shiftedPrincipal A.principal (background z, x) =
      ((recenteredTube S.tube b hb).shrink radius radius_pos radius_le).continuationPrincipalInFrame
        K z x
  zeroth_native : ∀ z ∈ openStrip, ∀ x ∈ ball (0 : X) radius,
    shiftedZeroth A.principal A.zeroth (background z, x) =
      ((recenteredTube S.tube b hb).shrink radius radius_pos radius_le).continuationZerothResidualInFrame
        K z x

/-- The native end jets give a compact bounded background of the *same*
correction's first jet.  No correction-jet bound is added as an input. -/
theorem exists_actualCorrectionJetBackground
    (b : StripW1p δ S.planes 4) (hb : b ∈ S.tube.core)
    (u : ContinuationStrip K lower upper input output) (hMap : S.tube.map b = u.map)
    (hEnd : ContinuationStripFullEndJets u δ) :
    ∃ J : Point →ᵇ CorrectionJet,
      IsCompact (closure (range J)) ∧
      ContDiffOn ℝ ∞ (fun z ↦ J z) closedStrip ∧
      (∀ z ∈ closedStrip, J z = (S.tube.fullBoundedValue b z,
        fderivWithin ℝ (fun w : Point ↦ S.tube.fullBoundedValue b w) closedStrip z)) ∧
      (∀ q ∈ closure (range J), ‖q.1‖ ≤ ‖S.tube.value b‖) := by
  obtain ⟨B, _, hB⟩ := framed_coordinate_firstJet_bound S b hb u hMap hEnd
  have hRead : stripMap (S.tube.compactValues b) =
      (fun z : Point ↦ S.tube.fullBoundedValue b z) := by
    funext z
    exact S.tube.compactValues_pullback b (S.tube.core_subset_region hb) z
  have hξ := fullBoundedValue_smooth_of_core S.tube hb
  obtain ⟨J, hCompact, hJ, hValues⟩ := exists_nativeContinuationJetBackground
    (S.tube.compactValues b) (hRead.symm ▸ hξ) (by simpa only [hRead] using hB)
  have hJ' (z : Point) (hz : z ∈ closedStrip) :
      J z = (S.tube.fullBoundedValue b z,
        fderivWithin ℝ (fun w : Point ↦ S.tube.fullBoundedValue b w) closedStrip z) := by
    simpa only [hRead] using hJ z hz
  have hUnique : UniqueDiffOn ℝ closedStrip := by
    have hSet : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
      Set.ext fun z ↦ by simp [closedStrip]
    rw [hSet]
    exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hSmooth : ContDiffOn ℝ ∞ (fun z ↦ J z) closedStrip :=
    (hξ.prodMk (hξ.fderivWithin (m := ∞) hUnique (by simp))).congr hJ'
  refine ⟨J, hCompact, hSmooth, hJ', fun q hq ↦ ?_⟩
  obtain ⟨p, hp⟩ := hValues q hq
  rw [← hp]
  exact norm_compactValues_le S.tube (S.tube.core_subset_region hb) p

omit [FiniteDimensional ℝ X] in
/-- Restricting the radius does not alter the actual principal coefficient
on the smaller fibre ball. -/
theorem shrink_continuationPrincipal {planes : Bool → ℝ → Submodule ℝ X}
    (T : SpatialStripTube I (M := M) δ planes) (r : ℝ) (hr : 0 < r) (hrT : r ≤ T.radius)
    (z : Point) {x : X} (hx : x ∈ ball 0 r) :
    (T.shrink r hr hrT).continuationPrincipalInFrame K z x =
      T.continuationPrincipalInFrame K z x := by
  have hx' : x ∈ ball 0 (T.shrink r hr hrT).radius := hx
  have hxT := ball_subset_ball hrT hx
  simp only [SpatialStripTube.continuationPrincipalInFrame, dite_eq_left hx', dite_eq_left hxT]
  rfl

omit [FiniteDimensional ℝ X] in
/-- Restricting the radius does not alter the actual zeroth coefficient
on the smaller fibre ball. -/
theorem shrink_continuationZeroth {planes : Bool → ℝ → Submodule ℝ X}
    (T : SpatialStripTube I (M := M) δ planes) (r : ℝ) (hr : 0 < r) (hrT : r ≤ T.radius)
    (z : Point) {x : X} (hx : x ∈ ball 0 r) :
    (T.shrink r hr hrT).continuationZerothResidualInFrame K z x =
      T.continuationZerothResidualInFrame K z x := by
  have hx' : x ∈ ball 0 (T.shrink r hr hrT).radius := hx
  have hxT := ball_subset_ball hrT hx
  simp only [SpatialStripTube.continuationZerothResidualInFrame, dite_eq_left hx', dite_eq_left hxT]
  rfl

/-- Construct the fixed-datum coefficient package from the actual original
correction and the recovered strip's native end jets.  The local radius is
half the remaining original fibre margin; every original datum is retained. -/
theorem exists_recenteredFixedCoefficients
    (b : StripW1p δ S.planes 4) (hb : b ∈ S.tube.core)
    (u : ContinuationStrip K lower upper input output) (hMap : S.tube.map b = u.map)
    (hEnd : ContinuationStripFullEndJets u δ) :
    Nonempty (RecenteredFixedCoefficients S b hb) := by
  obtain ⟨J, hJCompact, hJSmooth, hJRead, hJBound⟩ :=
    exists_actualCorrectionJetBackground S b hb u hMap hEnd
  let r : ℝ := (S.tube.radius - ‖S.tube.value b‖) / 2
  let s : ℝ := (S.tube.radius + ‖S.tube.value b‖) / 2
  have hMargin : ‖S.tube.value b‖ < S.tube.radius := by
    have h := S.tube.core_subset_region hb
    rw [S.tube.region_eq_fullBoundedValue_preimage] at h
    simpa only [S.tube.norm_fullBoundedValue] using mem_ball_zero_iff.mp h
  have hr : 0 < r := by dsimp [r]; linarith
  have hrT : r ≤ (recenteredTube S.tube b hb).radius := by
    change (S.tube.radius - ‖S.tube.value b‖) / 2 ≤ S.tube.radius - ‖S.tube.value b‖
    linarith
  have hs : ‖S.tube.value b‖ < s := by dsimp [s]; linarith
  have hsum : s + r ≤ A.radius := by
    dsimp [s, r]
    rw [← S.tube_radius]
    linarith
  let U := shiftedCoefficientDomain (X := X) A.domain s
  have hU : IsOpen U := shiftedCoefficientDomain_isOpen A.domain_open s
  let bg : Point →ᵇ AugmentedJet := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ (S.background z, J z)) (S.background.continuous.prodMk J.continuous)
    (max ‖S.background‖ ‖J‖) (fun z ↦ by
      rw [Prod.norm_def]
      exact max_le_max (S.background.norm_coe_le_norm z) (J.norm_coe_le_norm z))
  let B : Set AugmentedJet := A.backgroundSet ×ˢ closure (range J)
  have hBClosed : IsClosed B := A.backgroundSet_compact.isClosed.prod isClosed_closure
  have hBU : B ⊆ U := by
    intro q hq
    exact ⟨A.backgroundSet_subset hq.1,
      mem_ball_zero_iff.mpr ((hJBound q.2 hq.2).trans_lt hs), mem_univ _⟩
  have hBg : bg ∈ boundedCompositionDomain U :=
    mem_boundedCompositionDomain_of_mem hBClosed hBU bg
      (fun z ↦ ⟨S.background_mem z, subset_closure (mem_range_self z)⟩)
  have hBgSmooth : ContDiffOn ℝ ∞ (fun z ↦ bg z) closedStrip :=
    S.background_smooth.prodMk hJSmooth
  obtain ⟨hG, hH⟩ := shiftedCoefficients_smooth hsum A.principal_smooth A.zeroth_smooth
  refine ⟨⟨r, hr, hrT, bg, U, hU, hBg, hBgSmooth, hG, hH, ?_, ?_⟩⟩
  · intro z hz x hx
    have hxT : x ∈ ball 0 (recenteredTube S.tube b hb).radius := ball_subset_ball hrT hx
    have hOld : S.tube.fullBoundedValue b z + x ∈ ball 0 A.radius := by
      rw [← S.tube_radius]
      exact recenter_value_add_mem S.tube (S.tube.core_subset_region hb) z hxT
    change A.principal (S.background z, (J z).1 + x) = _
    rw [hJRead z (Ioo_subset_Icc_self hz)]
    change A.principal (S.background z, S.tube.fullBoundedValue b z + x) = _
    rw [S.principal_native z hz _ hOld,
      shrink_continuationPrincipal (recenteredTube S.tube b hb) r hr hrT z hx,
      recenteredTube_continuationPrincipal S.tube K b hb z hxT]
  · intro z hz x hx
    have hxT : x ∈ ball 0 (recenteredTube S.tube b hb).radius := ball_subset_ball hrT hx
    have hOld : S.tube.fullBoundedValue b z + x ∈ ball 0 A.radius := by
      rw [← S.tube_radius]
      exact recenter_value_add_mem S.tube (S.tube.core_subset_region hb) z hxT
    change (J z).2 (1, 0) + A.principal (S.background z, (J z).1 + x) ((J z).2 (0, 1)) +
      A.zeroth (S.background z, (J z).1 + x) = _
    rw [hJRead z (Ioo_subset_Icc_self hz)]
    dsimp only [Prod.fst, Prod.snd]
    rw [S.principal_native z hz _ hOld, S.zeroth_native z hz _ hOld,
      shrink_continuationZeroth (recenteredTube S.tube b hb) r hr hrT z hx,
      recenteredTube_continuationZeroth S.tube K b hb hz hxT]

end JainFirst.Unconditional.ContinuationBreakingIndex
