module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarNative
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarNative
import all JainFirst.Native.CompactDiscWeakCompletion
import all JainFirst.DiscRotatingFredholm
import all JainFirst.DiscSobolev

/-! The integer index of the actual Cartesian moving line in the original
scalar raw completion, rather than merely the index of a weak surrogate. -/

public noncomputable section

open Complex Function MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 125000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "P" => roundTorusMovingHemisphereDiscScalarPlanes
local notation "W" => CompactDiscW1p (p := (q : ℝ≥0∞)) P
local notation "D" => compactDiscResidualL (p := (q : ℝ≥0∞)) P
local notation "K" => closedBall (0 : ℂ) 1
local notation "G" => roundTorusMovingHemisphereDiscScalarWeakEquiv

/-- Literal value of the underlying smooth native raw field on the whole
closed source. -/
def roundTorusMovingHemisphereDiscScalarValue (hq : 2 < q) : W →L[ℝ] C(K, ℂ) :=
  (representativeL hq).comp (compactDiscWeakL P)

theorem roundTorusMovingHemisphereDiscScalarResidual_read (hq : 2 < q) (x : W) :
    compactDiscLpRead (D x) = (-2 * I : ℂ) • rotatingDbarL hq 2 (G hq x) :=
  compactDiscResidualL_eq_dbarL P x

/-- Exactly the same actual homogeneous equation, with no supplied
identification of kernels. -/
theorem roundTorusMovingHemisphereDiscScalarResidual_zero_iff (hq : 2 < q) (x : W) :
    D x = 0 ↔ rotatingDbarL hq 2 (G hq x) = 0 :=
  compactDiscResidualL_eq_zero_iff P x

theorem roundTorusMovingHemisphereDiscScalarResidual_surjective (hq : 2 < q) :
    Surjective D := by
  intro f
  obtain ⟨u, hu⟩ := rotatingDbarL_surjective hq (k := 2) (by norm_num)
    ((-2 * I : ℂ)⁻¹ • compactDiscLpRead f)
  let x := (G hq).symm u
  refine ⟨x, ?_⟩
  apply compactDiscLpRead_injective
  rw [roundTorusMovingHemisphereDiscScalarResidual_read hq x, show G hq x = u from (G hq).apply_symm_apply u,
    hu, smul_smul, mul_inv_cancel₀ (mul_ne_zero (show (-2 : ℂ) ≠ 0 by norm_num) I_ne_zero), one_smul]

/-- At twist two the real native scalar Fredholm index is three. -/
theorem roundTorusMovingHemisphereDiscScalarResidual_regular (hq : 2 < q) :
    (D).IsFredholm ∧ (D).index = 3 ∧ Surjective (D) := by
  let A := (D).ker
  let B := (rotatingDbarL hq 2).ker
  have he : A.map (G hq).toLinearMap = B := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (roundTorusMovingHemisphereDiscScalarResidual_zero_iff hq v).1 hv
    · intro hx
      refine ⟨(G hq).symm x, ?_, (G hq).apply_symm_apply x⟩
      apply (roundTorusMovingHemisphereDiscScalarResidual_zero_iff hq ((G hq).symm x)).2
      rwa [(G hq).apply_symm_apply]
  let g := (G hq).ofSubmodules A B he
  let : FiniteDimensional ℝ B := finiteDimensional_rotatingDbarKernel hq 2
  let : FiniteDimensional ℝ A := @LinearEquiv.finiteDimensional ℝ (B : Type) _ _ _ (A : Type) _ _
    g.symm.toLinearEquiv inferInstance
  have hclosed : IsClosed (W :
      Set (Lp (ℂ × ℂ × ℂ) q (surfaceMeasure compactDiscNorm Floer.openDisc))) :=
    Submodule.isClosed_topologicalClosure _
  let : CompleteSpace W := hclosed.completeSpace_coe
  have hs := roundTorusMovingHemisphereDiscScalarResidual_surjective hq
  refine ⟨ContinuousLinearMap.IsFredholm.of_surjective hs, ?_, hs⟩
  have hf := (rotatingDbarL_isFredholm_index_of_neg_one_le hq (k := 2) (by norm_num)).2
  rw [ContinuousLinearMap.index_of_surjective _ hs, g.toLinearEquiv.finrank_eq,
    ← ContinuousLinearMap.index_of_surjective _ (rotatingDbarL_surjective hq (k := 2) (by norm_num)), hf]
  norm_num

end JainFirst.NativeInterface.V2
