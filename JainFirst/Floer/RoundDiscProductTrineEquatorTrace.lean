module

public import JainFirst.Floer.RoundDiscProductLinearization
public import JainFirst.Floer.RoundDiscProductEquatorNativeFredholm
public import JainFirst.Floer.RoundTrineDiscAmbientFredholm
import all JainFirst.Floer.RoundDiscProductLinearization
import all JainFirst.Floer.RoundDiscProductEquatorNativeFredholm
import all JainFirst.Floer.RoundTrineDiscAmbientFredholm

/-! The fixed physical marked trace of the actual product kernel is onto the
moving affine tangent plane times the literal real equator coordinate. -/

public noncomputable section

open Complex Function MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ENNReal NNReal

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 115000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "P" => roundDiscEquatorNativePlanes
local notation "K" => closedBall (0 : ℂ) 1
local notation "e" => roundDiscEquatorModelLinear

/-- The actual scalar Cartesian readout at the fixed marked point `1`. -/
def roundDiscEquatorNativeMarkedRead (hq : 2 < q) : RoundDiscEquatorNativeGraph (q := q) →L[ℝ] ℝ :=
  Complex.reCLM.comp ((e).toContinuousLinearMap.comp ((ContinuousMap.evalCLM ℝ (⟨1, by simp⟩ : K)).comp
    (roundDiscEquatorNativeValue hq)))

@[simp] theorem roundDiscEquatorNativeMarkedRead_ker (hq : 2 < q)
    (x : (roundDiscEquatorNativeResidual (q := q)).ker) :
    roundDiscEquatorNativeMarkedRead hq x.val = roundDiscEquatorNativeKernelEquiv hq x := by
  change (e (roundDiscEquatorNativeValue hq x.val (⟨1, by simp⟩ : K))).re = _
  rw [roundDiscEquatorNativeKernel_value hq x, ofReal_re]

/-- Both rows use the fixed physical mark, in the unaltered moving-factor slice. -/
def roundTrineEquatorNativeMarkedRead (hq : 2 < q) (i : Fin 3) :
    (roundDiscProductSlice (Q := P) (roundTrineDiscAmbientSlice hq i)).ker →L[ℝ] (TrineSplitPlane × ℝ) :=
  ((roundTrineDiscAmbientSlicedEvaluation hq i).prodMap (roundDiscEquatorNativeMarkedRead hq)).comp
    (roundDiscProductSliceEquiv (Q := P) (roundTrineDiscAmbientSlice hq i)).toContinuousLinearMap

/-- Evaluation on the true marked product kernel has the two independent
geometric rows. No product decomposition of the completion is assumed. -/
theorem roundTrineEquatorNativeMarkedRead_onto_kernel (hq : 2 < q) (i : Fin 3)
    (v : TrineSplitPlane × ℝ) :
    ∃ x : (roundDiscProductSlice (Q := P) (roundTrineDiscAmbientSlice hq i)).ker,
      roundDiscProductDerivative (roundTrineAmbientResidualL i) roundDiscEquatorNativeResidual x.val = 0 ∧
      roundTrineEquatorNativeMarkedRead hq i x = v := by
  obtain ⟨x₁, hx₁, h₁⟩ := (roundTrineDiscAmbientSliced_regular hq i).2.2.1 v.1
  let x₂ := (roundDiscEquatorNativeKernelEquiv hq).symm v.2
  let σ := roundTrineDiscAmbientSlice hq i
  let E := roundDiscProductSliceEquiv (Q := P) σ
  let x := E.symm (x₁, x₂.val)
  have he : E x = (x₁, x₂.val) := E.apply_symm_apply _
  have ht := roundDiscProductSliceEquiv_val σ x
  change ((E x).1.val, (E x).2) = _ at ht
  rw [he] at ht
  refine ⟨x, ?_, ?_⟩
  · apply (roundDiscProductResidual_eq_zero (roundTrineAmbientResidualL i) roundDiscEquatorNativeResidual x.val).2
    rw [← ht]
    exact ⟨hx₁, x₂.property⟩
  · change (roundTrineDiscAmbientSlicedEvaluation hq i (E x).1,
      roundDiscEquatorNativeMarkedRead hq (E x).2) = v
    rw [he]
    exact Prod.ext h₁ ((roundDiscEquatorNativeMarkedRead_ker hq x₂).trans
      ((roundDiscEquatorNativeKernelEquiv hq).apply_symm_apply v.2))

end JainFirst.NativeInterface.V2
