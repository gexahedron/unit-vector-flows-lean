module

public import JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianFirstJet
public import JainFirst.Analysis.SpatialCoefficientFirstJet
public import JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
import all JainFirst.Native.BlockF2ClosedCore

/-! Read the exact shifted geometric first jet from the completed section's coefficients. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

variable (T : SpatialStripTube I (M := M) δ P) (A : StripData σ)

omit [IsManifold I ∞ M] in
/-- Read the literal tube frame at the same full coordinate used by the
finite coefficient model. -/
theorem frame_eq_tubeFrame_fullBoundedValue
    {b : StripW1p δ P 4} (hb : b ∈ T.region) {z : Point} (hz : z ∈ closedStrip)
    (hBall : T.fullBoundedValue b z ∈ ball 0 T.radius) :
    (T.frame b z : E ≃L[ℝ] E) = T.tube_frame z (T.fullBoundedValue b z) hBall := by
  let f (w : ClosedStripDomain) : E ≃L[ℝ] E := T.tube_frame z (T.value b w) (T.value_ball hb w)
  have he : closedStripValuePoint z = ⟨z, hz⟩ := Subtype.ext (closedStripValuePoint_coe hz)
  calc
    (T.frame b z : E ≃L[ℝ] E) = f ⟨z, hz⟩ := T.frame_eq_tubeFrame hb hz
    _ = f (closedStripValuePoint z) := congrArg f he.symm
    _ = T.tube_frame z (T.fullBoundedValue b z) hBall := by rfl

/-- Agreement of the actual coefficient germs reads the exact first jet.
Differentiating the re-centered residual contributes the derivative of
the principal coefficient applied to the current transverse derivative. -/
theorem spatialCoefficientFirstJet_eq_shiftedPairFirstJet
    (ξ : Point → E) (z : Point) (G : Z × E → E →L[ℝ] E) (F : Z × E → E) (q : Z)
    (hG : DifferentiableAt ℝ G (q, ξ z))
    (hF : DifferentiableAt ℝ (fun x ↦ F (q, x)) (ξ z))
    (hPG : (fun x ↦ G (q, x)) =ᶠ[𝓝 (ξ z)] T.pairPrincipalInFrame A z)
    (hPF : (fun x ↦ F (q, x)) =ᶠ[𝓝 (ξ z)] T.pairZerothResidualInFrame A z)
    (j : E × E × E) :
    spatialCoefficientFirstJet G F q (ξ z) (fderivWithin ℝ ξ closedStrip z (0, 1)) j =
      T.shiftedPairFirstJet A ξ z j := by
  let ds := fderivWithin ℝ ξ closedStrip z (1, 0)
  let dt := fderivWithin ℝ ξ closedStrip z (0, 1)
  let f (x : E) := ds + G (q, x) dt + F (q, x)
  have hArg : HasFDerivAt (fun x : E ↦ (q, x)) (ContinuousLinearMap.inr ℝ Z E) (ξ z) :=
    (hasFDerivAt_const q (ξ z)).prodMk (hasFDerivAt_id (ξ z))
  have hG' := hG.hasFDerivAt.comp (ξ z) hArg
  have hD := (((hG'.clm_apply (hasFDerivAt_const dt (ξ z))).const_add ds).add
    hF.hasFDerivAt).fderiv
  have hf : ((fun x : E ↦ ds + ((G ∘ Prod.mk q) x) dt) + fun x ↦ F (q, x)) = f := by
    funext x
    rfl
  rw [hf] at hD
  have hNear : Tendsto (fun x : E ↦ ξ z + x) (𝓝 0) (𝓝 (ξ z)) := by
    have h : ContinuousAt (fun x : E ↦ ξ z + x) 0 :=
      (continuous_const.add continuous_id).continuousAt
    simpa only [add_zero] using h.tendsto
  have hEq : T.shiftedPairResidual ξ A z =ᶠ[𝓝 (0 : E)] fun x ↦ f (ξ z + x) := by
    filter_upwards [hNear.eventually hPG, hNear.eventually hPF] with x hP hR
    change ds + T.pairPrincipalInFrame A z (ξ z + x) dt +
      T.pairZerothResidualInFrame A z (ξ z + x) = ds + G (q, ξ z + x) dt + F (q, ξ z + x)
    rw [← hP, ← hR]
  have hShift : fderiv ℝ (fun x : E ↦ f (ξ z + x)) (0 : E) = fderiv ℝ f (ξ z) := by
    rw [fderiv_comp_add_left, add_zero]
  unfold spatialCoefficientFirstJet shiftedPairFirstJet
  rw [hEq.fderiv_eq, hShift]
  change j.2.1 + G (q, ξ z) j.2.2 +
        fderiv ℝ G (q, ξ z) (0, j.1) dt + fderiv ℝ (fun x ↦ F (q, x)) (ξ z) j.1 =
      j.2.1 + T.pairPrincipalInFrame A z (ξ z) j.2.2 + fderiv ℝ f (ξ z) j.1
  rw [show G (q, ξ z) = T.pairPrincipalInFrame A z (ξ z) from hPG.self_of_nhds]
  rw [hD]
  simp only [ContinuousLinearMap.comp_zero, zero_add, add_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    add_assoc]

/-- In the original smooth core, the shifted residual at zero is exactly
the actual framed physical residual at the represented state. -/
theorem shiftedPairResidual_fullBoundedValue_zero
    {b : StripW1p δ P 4} (hb : b ∈ T.core) {z : Point} (hz : z ∈ openStrip) :
    T.shiftedPairResidual (T.fullBoundedValue b) A z 0 =
      T.frame b z (stripResidual A (T.map b) z) := by
  obtain ⟨ξ, hξ, hJet⟩ := T.core_realized hb
  have he : EqOn (T.fullBoundedValue b) ξ closedStrip :=
    fun _ hw ↦ T.fullBoundedValue_smooth ξ b hξ hJet hw
  have hzC : z ∈ closedStrip := Ioo_subset_Icc_self hz
  unfold shiftedPairResidual
  rw [add_zero, he hzC, fderivWithin_congr' he hzC]
  exact (T.frame_stripResidual_eq_pairCoefficients A hb ξ hξ hJet hz).symm

end JainFirst.NativeInterface.V2.SpatialStripTube
