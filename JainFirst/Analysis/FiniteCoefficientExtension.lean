module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Smooth extension of finitely many actual operator readings. -/

public noncomputable section

open Function Set
open scoped ContDiff

namespace JainFirst.Analysis

variable {X B V : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- To extend a coefficient valued in finite-input continuous linear maps,
it is enough to extend the values on an actual finite basis. -/
theorem exists_smoothOperator_extension_of_smooth_readings
    {s t : Set X} (K : X → B →L[ℝ] V)
    (h : ∀ b : B, ∃ f : X → V, ContDiffOn ℝ ∞ f s ∧ EqOn f (fun x ↦ K x b) t) :
    ∃ C : X → B →L[ℝ] V, ContDiffOn ℝ ∞ C s ∧ EqOn C K t := by
  classical
  let e := Module.finBasis ℝ B
  choose f hF hEq using fun i : Fin (Module.finrank ℝ B) ↦ h (e i)
  let C (x : X) := ∑ i, (e.coord i).toContinuousLinearMap.smulRight (f i x)
  refine ⟨C, ?_, ?_⟩
  · apply ContDiffOn.sum
    intro i _
    exact ((ContinuousLinearMap.smulRightL ℝ B V) (e.coord i).toContinuousLinearMap).contDiff.comp_contDiffOn
      (hF i)
  · intro x hx
    apply ContinuousLinearMap.ext
    intro b
    change (∑ i, (e.coord i).toContinuousLinearMap.smulRight (f i x)) b = K x b
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, hEq _ hx,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    simp_rw [← map_smul, ← map_sum, e.sum_repr]

end JainFirst.Analysis
