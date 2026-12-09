module

public import JainFirst.Unconditional.ContinuationBreakingIndex.CoordinateJetsBound
public import JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces
public import JainFirst.Unconditional.ContinuationEndJets.ConsumerFit
import all JainFirst.Floer.StripDomain

/-!
# Bounded first jets of the literal recovered correction

The original framed readout has injective vertical derivative on its whole
fibre ball.  A state in the original region has a strict margin from that
ball's boundary.  Compact coercivity on the resulting closed value ball,
the fixed feature-jet bound and the native strip's existing end-jet theorem
therefore bound the derivative of the same original coordinate function.

This derives the bounded correction-jet input needed to recenter physical
coefficients.  It does not impose that input as an additional hypothesis.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingIndex

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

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

/-- Native end jets and the original compact readout force a global bound
for the derivative of the literal coordinate of the retained correction.
The ambient map, source weight, feature data and tube are unchanged. -/
theorem framed_coordinate_firstJet_bound
    (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (b : StripW1p δ S.planes 4) (hb : b ∈ S.tube.core)
    (u : ContinuationStrip K lower upper input output) (hMap : S.tube.map b = u.map)
    (hEnd : ContinuationStripFullEndJets u δ) :
    ∃ B ≥ (0 : ℝ), ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (fun w : Point ↦ S.tube.fullBoundedValue b w) closedStrip z‖ ≤ B := by
  let ξ : Point → X := fun z ↦ S.tube.fullBoundedValue b z
  have hRegion : b ∈ S.tube.region := S.tube.core_subset_region hb
  have hMargin : ‖S.tube.value b‖ < A.radius := by
    have h := hRegion
    rw [S.tube.region_eq_fullBoundedValue_preimage] at h
    have hNorm : ‖S.tube.fullBoundedValue b‖ < S.tube.radius :=
      mem_ball_zero_iff.mp h
    simpa only [S.tube.norm_fullBoundedValue, S.tube_radius] using hNorm
  have hξBound (z : Point) : ‖ξ z‖ ≤ ‖S.tube.value b‖ := by
    rw [← S.tube.norm_fullBoundedValue]
    exact (S.tube.fullBoundedValue b).norm_coe_le_norm z
  have hξSmooth : ContDiffOn ℝ ∞ ξ closedStrip := by
    obtain ⟨η, hη, hjet⟩ := S.tube.core_realized hb
    exact hη.congr fun z hz ↦ S.tube.fullBoundedValue_smooth η b hη hjet hz
  have hFeatureBound (z : Point) (hz : z ∈ closedStrip) :
      ‖fderivWithin ℝ (stripMap S.features) closedStrip z‖ ≤ A.jetBound := by
    have h := S.background_mem z
    rw [A.backgroundSet_eq, S.background_eq z hz] at h
    exact mem_closedBall_zero_iff.mp h.2
  have hPhysical : EqOn (fun z ↦ A.readout (stripMap S.features z, ξ z))
      (incl ∘ stripMap u.map) closedStrip := by
    intro z hz
    have hξball : ξ z ∈ ball (0 : X) A.radius :=
      mem_ball_zero_iff.mpr ((hξBound z).trans_lt hMargin)
    have hTube : stripMap (S.tube.map b) z = S.tube.tube (z, ξ z) := by
      rw [S.tube.stripMap_eq_tube hRegion hz]
      change S.tube.tube (z, S.tube.value b ⟨z, hz⟩) =
        S.tube.tube (z, S.tube.fullBoundedValue b z)
      rw [S.tube.fullBoundedValue_apply,
        show closedStripValuePoint z = ⟨z, hz⟩ from
          Subtype.ext (closedStripValuePoint_coe hz)]
    calc
      A.readout (stripMap S.features z, ξ z) = incl (S.tube.tube (z, ξ z)) :=
        S.readout_tube z hz (ξ z) hξball
      _ = incl (stripMap (S.tube.map b) z) := congrArg incl hTube.symm
      _ = (incl ∘ stripMap u.map) z := by rw [hMap]; rfl
  obtain ⟨BPhysical, hBPhysical, hAmbientBound⟩ :=
    global_firstJet_bound_of_continuationStripFullEndJets hEnd incl incl.contMDiff
  have hUnique : UniqueDiffOn ℝ closedStrip := by
    have hSet : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
      Set.ext fun z ↦ by simp [closedStrip]
    rw [hSet]
    exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  exact exists_coordinate_firstJet_bound_of_compact_readout A.readout A.readout_smooth
    A.featureSet A.featureSet_compact hMargin A.readout_injective_ball hUnique
    (stripMap S.features) ξ S.features_smooth hξSmooth
    (fun z _ ↦ S.features_mem (stripParameter z.1, chordParameter z.2))
    (fun z _ ↦ hξBound z) (le_max_left 0 A.jetBound) hBPhysical
    (fun z hz ↦ (hFeatureBound z hz).trans (le_max_right 0 A.jetBound))
    (fun z hz ↦ by
      rw [fderivWithin_congr' hPhysical hz]
      exact hAmbientBound z hz)

end JainFirst.Unconditional.ContinuationBreakingIndex
