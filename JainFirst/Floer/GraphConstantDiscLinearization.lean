module

public import JainFirst.Floer.GraphDiscCoefficientResidual
public import JainFirst.Floer.GraphConstantDiscSectionChart
public import JainFirst.Floer.GraphDiscPiSection
public import JainFirst.Floer.RoundDiscProductConstantFredholm
import all JainFirst.DiscSobolev
import all JainFirst.DiscSobolevComposition
import all JainFirst.Floer.GraphDiscCoefficientResidual
import all JainFirst.Floer.GraphConstantDiscSectionChart
import all JainFirst.Floer.GraphConstantDiscSection
import all JainFirst.Floer.GraphConstantDiscTube
import all JainFirst.Floer.GraphDiscPiSection
import all JainFirst.Floer.RoundDiscProductConstantFredholm
import all JainFirst.Native.CompactDiscWeakCompletion
import all JainFirst.NativeInterface.V2.Decorated
import all TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import all Mathlib.Basic.Real.Basic

/-!
# Linearization of the original constant-disc section

At a constant reference disc the derivative of the variable coefficient
multiplies the zero first derivative of the centre.  Thus the derivative
of the genuine nonlinear residual is the constant-coefficient Cartesian
Cauchy--Riemann operator on the same three-slot native completion.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- The literal constant-coefficient derivative in the original Lp target. -/
def graphDiscConstantDerivative (P : ℂ → Submodule ℝ E) (A : E →L[ℝ] E) :
    W(P) →L[ℝ] Lp E p μ :=
  graphDiscDyL P - (A.compLpL p μ).comp (graphDiscDxL P)

/-- The coefficient of the actual field at the zero section is constant. -/
theorem graphDiscCoefficientField_zero (A : E → E →L[ℝ] E) :
    graphDiscCoefficientField A (0 : C(K, E)) = ContinuousMap.const K (A 0) := by
  apply ContinuousMap.ext
  intro z
  change (ContinuousMap.mkD (fun _ : K ↦ A 0) 0) z = A 0
  exact ContinuousMap.mkD_apply_of_continuous continuous_const

private theorem graphDiscConstantFieldLp (A : E →L[ℝ] E) (x : Lp E p μ) :
    compactDiscLpWrite (applyFieldL p (ContinuousMap.const K A) (compactDiscLpRead x)) =
      A.compLpL p μ x := by
  have ho : ∀ᵐ z ∂μ, z ∈ K := by
    unfold surfaceMeasure
    exact (ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hz ↦ ball_subset_closedBall hz
  have hf : applyFieldL p (ContinuousMap.const K A) (compactDiscLpRead x) =ᵐ[μ]
      fun z ↦ extendField (ContinuousMap.const K A) z (compactDiscLpRead x z) := by
    exact (applyFieldL_ae p (ContinuousMap.const K A) (compactDiscLpRead x)).filter_mono
      (Measure.absolutelyContinuous_of_le (le_of_eq compactDiscNorm_measure)).ae_le
  have hr : compactDiscLpRead x =ᵐ[μ] x :=
    (compactDiscLpRead_ae x).filter_mono
      (Measure.absolutelyContinuous_of_le (le_of_eq compactDiscNorm_measure)).ae_le
  apply Lp.ext
  filter_upwards [compactDiscLpWrite_ae (applyFieldL p (ContinuousMap.const K A)
    (compactDiscLpRead x)), hf, hr, A.coeFn_compLpL x, ho] with z hw hf hr ha hz
  rw [hw, hf, hr, ha]
  simp only [extendField, dite_eq_left hz, ContinuousMap.const_apply]

/-- Differentiate the original residual itself, without replacing its source,
target, or coefficient by an abstract operator. -/
theorem graphDiscCoefficientResidual_hasFDerivAt_zero
    (P : ℂ → Submodule ℝ E) (V : W(P) →L[ℝ] C(K, E))
    {A : E → E →L[ℝ] E} {s : Set E}
    (hs : IsOpen s) (hA : ContDiffOn ℝ ∞ A s) (h0 : (0 : E) ∈ s) :
    HasFDerivAt (graphDiscCoefficientResidual P V A)
      (graphDiscConstantDerivative P (A 0)) 0 := by
  let B : W(P) → C(K, E →L[ℝ] E) := fun x ↦ graphDiscCoefficientField A (V x)
  have hB : DifferentiableAt ℝ B 0 :=
    ((ContinuousMap.contDiffAt_mkD_comp ⊤ hs hA
      (show ∀ z : K, V 0 z ∈ s by simpa only [V.map_zero, ContinuousMap.zero_apply] using fun _ : K ↦ h0)
      0).comp 0 V.contDiff.contDiffAt).differentiableAt (by simp)
  let L : C(K, E →L[ℝ] E) →L[ℝ] DiscLp E p →L[ℝ] DiscLp E p := applyFieldL p
  have hLB : HasFDerivAt (fun x : W(P) ↦ L (B x))
      (L.comp (fderiv ℝ B 0)) 0 := by
    exact HasFDerivAt.comp (𝕜 := ℝ) (f := B) (f' := fderiv ℝ B 0)
      (g := fun w ↦ L w) (g' := L) (0 : W(P)) L.hasFDerivAt hB.hasFDerivAt
  have hD := hLB.clm_apply
    (compactDiscLpRead.hasFDerivAt.comp (0 : W(P)) (graphDiscDxL (p := p) P).hasFDerivAt)
  have h := (graphDiscDyL (p := p) P).hasFDerivAt.sub
    (compactDiscLpWrite.hasFDerivAt.comp (0 : W(P)) hD)
  change HasFDerivAt (graphDiscCoefficientResidual P V A) _ 0 at h
  convert h using 1
  apply ContinuousLinearMap.ext
  intro x
  simp only [graphDiscConstantDerivative, sub_apply,
    ContinuousLinearMap.comp_apply,
    Function.comp_apply, map_zero,
    add_zero, B, V.map_zero,
    graphDiscCoefficientField_zero]
  congr 1
  exact (graphDiscConstantFieldLp (A 0) (graphDiscDxL P x)).symm

end JainFirst.NativeInterface.V2
