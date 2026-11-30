module

public import JainFirst.Floer.V4.PairExistence.SpatialStripCoefficientWeight
public import JainFirst.Floer.V4.PairExistence.SpatialStripShiftFrameCovariance

/-! Literal readback of the completed centre operator's raw symbol,
and constant frame covariance of its two geometric coefficient slots. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
  {σ : SmoothTwoForm I M} {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (E × E × E)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

set_option linter.unusedSectionVars false in
/-- The bounded coefficient in the actual Banach-space linearization
has the physical pair-field coefficients, including the derivative
of the nonzero displaced lower-order residual. -/
theorem spatialCentreJetCoefficient_ae_eq_actual
    (C : SpatialStripTube I (M := M) δ P) (A : Floer.StripData (I := I) σ)
    (b : Point →ᵇ Z) {U : Set Z} (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 C.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 C.radius))
    (hb : b ∈ boundedCompositionDomain U)
    (hEq : ∀ z ∈ openStrip, ∀ x ∈ ball (0 : E) C.radius,
      G (b z,x) = C.pairPrincipalInFrame A z x ∧ F (b z,x) = C.pairZerothResidualInFrame A z x) :
    ∀ᵐ z ∂ν, ∀ j : Jet, C.spatialCentreJetCoefficient b U hU G F hG hF z j =
      j.2.1 + C.pairPrincipalInFrame A z 0 j.2.2 + fderiv ℝ (C.pairZerothResidualInFrame A z) 0 j.1 := by
  filter_upwards [C.spatialCentreJetCoefficient_ae b U hU G F hG hF hb,
    ae_restrict_mem ((isOpen_Ioo.preimage continuous_snd).measurableSet : MeasurableSet openStrip)] with z hz hs j
  have h₀ : (0 : E) ∈ ball 0 C.radius := mem_ball_self C.radius_pos
  have hL : (fun x : E ↦ F (b z,x)) =ᶠ[𝓝 (0 : E)] C.pairZerothResidualInFrame A z :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds h₀) (fun x hx ↦ (hEq z hs x hx).2)
  rw [hz,(hEq z hs 0 h₀).1,hL.fderiv_eq]

set_option linter.unusedSectionVars false in
/-- The full zero-order linearization covariance follows from literal
covariance of the nonlinear coefficient on a neighbourhood of zero. -/
theorem spatialResidual_fderiv_constantFrame
    (f g : E → E) (e : E ≃L[ℝ] E) (hf : DifferentiableAt ℝ f 0)
    (hEq : g =ᶠ[𝓝 (0 : E)] fun x ↦ e.symm (f (e x))) :
    fderiv ℝ g 0 = e.symm.toContinuousLinearMap.comp ((fderiv ℝ f 0).comp e.toContinuousLinearMap) := by
  have hD : HasFDerivAt (fun x : E ↦ f (e x)) ((fderiv ℝ f 0).comp e.toContinuousLinearMap) 0 := by
    have h : HasFDerivAt f (fderiv ℝ f 0) (e 0) := by
      rw [e.map_zero]
      exact hf.hasFDerivAt
    exact h.comp (0 : E) e.toContinuousLinearMap.hasFDerivAt
  exact hEq.fderiv_eq.trans (e.symm.toContinuousLinearMap.hasFDerivAt.comp (0 : E) hD).fderiv

set_option linter.unusedSectionVars false in
/-- Before the weight change, an exterior block of the actual whole
operator is exactly the translated component operator in the constant
aligned frame. This includes the full derivative of its residual. -/
theorem spatialCentreJet_conjugates_on_exterior
    {Q : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := M) δ P) (C : SpatialStripTube I (M := M) δ Q)
    (A : Floer.StripData (I := I) σ) (e : E ≃L[ℝ] E) (a : ℝ)
    {z : Point} (hz : z ∈ openStrip)
    (hf : DifferentiableAt ℝ (S.pairZerothResidualInFrame A (z+(a,0))) 0)
    (hEq : C.tube =ᶠ[𝓝 (z,(0 : E))] fun p ↦ S.tube (p.1+(a,0),e p.2)) :
    let w := z+(a,0)
    ∀ j : Jet,
      e.symm j.2.1 + C.pairPrincipalInFrame A z 0 (e.symm j.2.2) +
        fderiv ℝ (C.pairZerothResidualInFrame A z) 0 (e.symm j.1) =
      e.symm (j.2.1 + S.pairPrincipalInFrame A w 0 j.2.2 +
        fderiv ℝ (S.pairZerothResidualInFrame A w) 0 j.1) := by
  let w := z+(a,0)
  let hR := (isOpen_ball.mem_nhds (mem_ball_self C.radius_pos :
    (0 : E) ∈ ball 0 C.radius))
  have hS : ∀ᶠ x : E in 𝓝 0, e x ∈ ball 0 S.radius := by
    apply e.continuous.continuousAt.tendsto.eventually
    rw [e.map_zero]
    exact isOpen_ball.mem_nhds (mem_ball_self S.radius_pos)
  have hC : ∀ᶠ x : E in 𝓝 0, C.tube =ᶠ[𝓝 (z,x)] fun p ↦ S.tube (p.1+(a,0),e p.2) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hEq.eventuallyEq_nhds
  have hF : C.pairZerothResidualInFrame A z =ᶠ[𝓝 (0 : E)]
      fun x ↦ e.symm (S.pairZerothResidualInFrame A w (e x)) := by
    filter_upwards [hR,hS,hC] with x hx hs he
    exact (S.pairCoefficients_horizontalShift C e a A hz hx hs he).2
  have hK := spatialResidual_fderiv_constantFrame _ _ e hf hF
  have hP := (S.pairCoefficients_horizontalShift C e a A hz (mem_ball_self C.radius_pos)
    (by rw [e.map_zero]; exact mem_ball_self S.radius_pos) hEq).1
  dsimp only
  rw [e.map_zero] at hP
  intro j
  rw [hK,hP]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply, map_add]

end JainFirst.NativeInterface.V2.SpatialStripTube
