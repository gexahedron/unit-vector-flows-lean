module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscPermutationIntrinsic
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! The derivative of the now permuted literal marked readout has the
same rank on the unchanged native state kernel. -/

public noncomputable section

open Function Manifold TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 550000

local notation "V" => (Fin 3 → EuclideanSpace ℝ (Fin 1))
local notation "L" => roundTorusMovingHemisphereDiscPermutationEvalLinear

/-- The state operator does not move; the evaluation is postcomposed with
the exact intrinsic linear permutation. -/
theorem roundTorusMovingHemisphereDiscPermutation_evalDerivative
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (σ : Equiv.Perm (Fin 3)) (A : W →L[ℝ] Y) (e : W → V)
    (he : HasFDerivAt e (fderiv ℝ e 0) 0)
    (hRank : ∀ a : V, ∃ x : W, A x = 0 ∧ fderiv ℝ e 0 x = a) :
    let e' : W → V := L σ ∘ e
    HasFDerivAt e' (fderiv ℝ e' 0) 0 ∧
      ∀ a : V, ∃ x : W, A x = 0 ∧ fderiv ℝ e' 0 x = a := by
  let e' : W → V := L σ ∘ e
  let G := (L σ).toContinuousLinearMap
  have hG : HasFDerivAt (G : V → V) G (e 0) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := V) (F := V) (x := e 0) G
  have hD : HasFDerivAt e' (G.comp (fderiv ℝ e 0)) 0 := hG.comp 0 he
  have hD' : HasFDerivAt e' (fderiv ℝ e' 0) 0 := by
    rw [hD.fderiv]
    exact hD
  refine ⟨hD', fun a ↦ ?_⟩
  obtain ⟨x, hx, hr⟩ := hRank ((L σ).symm a)
  refine ⟨x, hx, ?_⟩
  change fderiv ℝ e' 0 x = a
  rw [hD.fderiv]
  change L σ (fderiv ℝ e 0 x) = a
  rw [hr, ContinuousLinearEquiv.apply_symm_apply]

end JainFirst.NativeInterface.V2
