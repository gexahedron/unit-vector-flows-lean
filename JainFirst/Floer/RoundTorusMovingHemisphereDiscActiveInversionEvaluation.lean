module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscActiveInversionChart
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
local notation "L" => roundTorusMovingHemisphereDiscActiveInversionEvalLinear

/-- The state operator does not move; the evaluation is postcomposed with
the exact intrinsic linear chart change at the original carrier base. -/
theorem roundTorusMovingHemisphereDiscActiveInversion_evalDerivative
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Fin 3) (a₀ : Fin 3 → Circle) (A : W →L[ℝ] Y) (e : W → V)
    (he : HasFDerivAt e (fderiv ℝ e 0) 0)
    (hRank : ∀ a : V, ∃ x : W, A x = 0 ∧ fderiv ℝ e 0 x = a) :
    let e' : W → V := L i a₀ ∘ e
    HasFDerivAt e' (fderiv ℝ e' 0) 0 ∧
      ∀ a : V, ∃ x : W, A x = 0 ∧ fderiv ℝ e' 0 x = a := by
  let e' : W → V := L i a₀ ∘ e
  let G := (L i a₀).toContinuousLinearMap
  have hG : HasFDerivAt (G : V → V) G (e 0) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := V) (F := V) (x := e 0) G
  have hD : HasFDerivAt e' (G.comp (fderiv ℝ e 0)) 0 := hG.comp 0 he
  have hD' : HasFDerivAt e' (fderiv ℝ e' 0) 0 := by
    rw [hD.fderiv]
    exact hD
  refine ⟨hD', fun a ↦ ?_⟩
  obtain ⟨x, hx, hr⟩ := hRank ((L i a₀).symm a)
  refine ⟨x, hx, ?_⟩
  change fderiv ℝ e' 0 x = a
  rw [hD.fderiv]
  change L i a₀ (fderiv ℝ e 0 x) = a
  rw [hr, ContinuousLinearEquiv.apply_symm_apply]

end JainFirst.NativeInterface.V2
