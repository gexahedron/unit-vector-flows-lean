module

public import JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
public import JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockC2Geometry

/-!
# Geometric realization of the actual spatial strip equation

Finite coefficient features can be compared directly with the two frame
coefficients of the tube. The actual equation at its center gives the
vanishing zeroth-order residual and hence its smooth factorization.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Native.Slice.Block (closedStrip_subset_closure)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2850000

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Domain" => StripW1p δ planes 4
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable (T : SpatialStripTube I (M := M) δ planes) (A : PairData (form := form))
  {L₀ L₁ : Set M} {input output : Chord A L₀ L₁}

/-- The displaced residual at zero vanishes on the open strip by the actual
geometric strip equation. -/
theorem pairZerothResidualInFrame_eq_zero_of_strip (u : Strip input output)
    (hmap : T.map 0 = u.map) {z : Point} (hz : z ∈ Floer.openStrip) :
    T.pairZerothResidualInFrame A z 0 = 0 := by
  have hjet : ((0 : Domain).val : Point → E × E × E) =ᵐ[ν] stripJet δ (fun _ : Point ↦ (0 : E)) := by
    exact (Lp.coeFn_zero (E × E × E) 4 ν).trans
      (Eventually.of_forall fun z ↦ by simp [stripJet]; rfl)
  have h := T.frame_stripResidual_eq_pairCoefficients A T.zero_mem_core (fun _ ↦ 0)
    contDiffOn_const hjet hz
  have hz0 : stripResidual A (T.map 0) z = 0 := by
    rw [hmap]
    exact u.equation z hz
  simpa only [hz0, _root_.map_zero, fderivWithin_const_apply, zero_apply, zero_add] using h.symm

/-- Pointwise comparison with actual finite features gives the precise
geometric chain rule used by the native nonlinear section. -/
theorem frame_stripResidual_eq_featureCoefficients
    (background : Point → Z) (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : E) T.radius,
      G (background z, x) = T.pairPrincipalInFrame A z x)
    (hF : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : E) T.radius,
      F (background z, x) = T.pairZerothResidualInFrame A z x)
    {b : Domain} (hb : b ∈ T.core) (ξ : Point → E) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (b.val : Point → E × E × E) =ᵐ[ν] stripJet δ ξ) {z : Point}
    (hz : z ∈ Floer.openStrip) :
    T.frame b z (stripResidual A (T.map b) z) =
      fderivWithin ℝ ξ Floer.closedStrip z (1, 0) +
        G (background z, ξ z) (fderivWithin ℝ ξ Floer.closedStrip z (0, 1)) + F (background z, ξ z) := by
  let w : ClosedStripDomain := ⟨z, Ioo_subset_Icc_self hz⟩
  have hx : ξ z ∈ ball (0 : E) T.radius :=
    T.value_smooth ξ b hξ hjet w ▸ T.value_ball (T.core_subset_region hb) w
  rw [hG z hz _ hx, hF z hz _ hx]
  exact T.frame_stripResidual_eq_pairCoefficients A hb ξ hξ hjet hz

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace E] [ProperSpace Z]

/-- Actual principal and displacement features realize the full-state strip
chart centered at the given geometric solution. -/
theorem spatialSectionChart_realized_of_pairCoefficients
    (u : Strip input output) (hmap : T.map 0 = u.map)
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hGs : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
    (hFs : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (hbackground : background ∈ boundedCompositionDomain U)
    (hG : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : E) T.radius,
      G (background z, x) = T.pairPrincipalInFrame A z x)
    (hF : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : E) T.radius,
      F (background z, x) = T.pairZerothResidualInFrame A z x)
    (lower upper : BraneData I M) (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (hδ : 0 < δ)
    (hlower : ∀ b ∈ T.core, ∀ s v,
      (T.frame b (s, 0) v ∈ planes false s ↔ lower.TangentAt (Floer.stripMap (T.map b) (s, 0)) v))
    (hupper : ∀ b ∈ T.core, ∀ s v,
      (T.frame b (s, 1) v ∈ planes true s ↔ upper.TangentAt (Floer.stripMap (T.map b) (s, 1)) v))
    (hNorm : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ T.region, ∀ w ∈ Floer.closedStrip, ∀ v,
      ‖T.frame b w v‖ ≤ C * ‖tangentSpaceCastModel I (Floer.stripMap (T.map b) w) v‖ ∧
        ‖tangentSpaceCastModel I (Floer.stripMap (T.map b) w) v‖ ≤ C * ‖T.frame b w v‖) :
    (T.spatialSectionChart background U hU G F hGs hFs A input output).SectionRealized
      A input output lower upper := by
  have h0 : EqOn (fun z ↦ F (background z, 0)) (fun _ ↦ 0) Floer.openStrip := by
    intro z hz
    change F (background z, 0) = 0
    rw [hF z hz 0 (mem_ball_self T.radius_pos)]
    exact T.pairZerothResidualInFrame_eq_zero_of_strip A u hmap hz
  have hc : ContinuousOn (fun z ↦ F (background z, 0)) Floer.closedStrip :=
    hFs.continuousOn.comp (background.continuous.continuousOn.prodMk continuousOn_const)
      (fun _ _ ↦ ⟨hbackground (subset_closure (mem_range_self _)), mem_ball_self T.radius_pos⟩)
  have hzero : ∀ z ∈ Floer.closedStrip, F (background z, 0) = 0 :=
    h0.of_subset_closure hc continuousOn_const (fun _ hz ↦ Ioo_subset_Icc_self hz)
      closedStrip_subset_closure
  apply T.spatialSectionChart_realized background U hU G F hGs hFs A input output lower upper
    hL₀ hL₁ hδ hbackground hzero ?_ hlower hupper hNorm
  intro b hb ξ hξ hjet z hz
  exact T.frame_stripResidual_eq_featureCoefficients A background G F hG hF hb ξ hξ hjet hz

end JainFirst.NativeInterface.V2.SpatialStripTube
