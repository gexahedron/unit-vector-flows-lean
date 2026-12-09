module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceFiniteCoefficientWindow

/-! Quantitative bounds from the true compact background and the exact
smaller physical fibre ball of a finite coefficient window. -/

@[expose] public noncomputable section

open Function Metric Set
open scoped ContDiff

namespace JainFirst.Unconditional.DiscNonlinear

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {B E : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {R r : ℝ} {G : B × E → E →L[ℝ] E} {Z : B × E → E}

/-- Keep the actual coefficient functions and their exact compact
background. The same bound controls the background, principal and
zeroth coefficient on every displacement in the designated ball. -/
theorem ActualFiniteFaceCoefficientWindow.exists_uniform_value_bound
    (K : ActualFiniteFaceCoefficientWindow R G Z) (hr : r < R) :
    ∃ C ≥ (0:ℝ), ∀ p ∈ K.compactBackground ×ˢ closedBall (0:E) r,
      ‖p.1‖ ≤ C ∧ ‖G p‖ ≤ C ∧ ‖Z p‖ ≤ C := by
  let S : Set (B × E) := K.compactBackground ×ˢ closedBall (0:E) r
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have hS : IsCompact S := K.compact.prod (isCompact_closedBall _ _)
  have hDom : S ⊆ K.openBackground ×ˢ ball (0:E) R :=
    fun _ hp ↦ ⟨K.subset_open hp.1,closedBall_subset_ball hr hp.2⟩
  obtain ⟨A,hA⟩ := hS.exists_bound_of_continuousOn
    (continuous_fst.continuousOn : ContinuousOn (Prod.fst : B × E → B) S)
  obtain ⟨P,hP⟩ := hS.exists_bound_of_continuousOn (K.principal_smooth.continuousOn.mono hDom)
  obtain ⟨Z₀,hZ⟩ := hS.exists_bound_of_continuousOn (K.zeroth_smooth.continuousOn.mono hDom)
  let C := max 0 (max A (max P Z₀))
  refine ⟨C,le_max_left _ _,fun p hp ↦ ?_⟩
  exact ⟨(hA p hp).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hP p hp).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (hZ p hp).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

end JainFirst.Unconditional.DiscNonlinear

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ActualFiniteFaceCoefficientWindow.exists_uniform_value_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ActualFiniteFaceCoefficientWindow.exists_uniform_value_bound
