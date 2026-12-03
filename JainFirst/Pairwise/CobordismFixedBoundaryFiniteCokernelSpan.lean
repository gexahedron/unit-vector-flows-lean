module

public import TauCeti.Analysis.Fredholm.ClosedRange
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Finite selection of actual column witnesses after a relative cokernel test. -/

public noncomputable section

open Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {X V T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If the span of allowed columns covers the cokernel of an actual
Fredholm operator, finitely many of the original witnesses already do so.
No closure replacement, choice of new abstract columns, or smoothness of
the family of all witnesses is needed for this selection. -/
theorem exists_cobordismFixedBoundary_finiteCokernelValues_of_span
    (A : X →L[ℝ] V) (hA : A.IsFredholm) (f : T → V)
    (hSurj : Surjective (A.coprod (Submodule.span ℝ (range f)).subtypeL)) :
    ∃ (n : ℕ) (g : Fin n → T), ∀ y : V, ∃ (x : X) (a : Fin n → ℝ),
      y = A x + ∑ j, a j • f (g j) := by
  classical
  let S := Submodule.span ℝ (range f)
  let Q : V →ₗ[ℝ] V ⧸ A.range := A.range.mkQ
  let _ : FiniteDimensional ℝ (V ⧸ A.range) := hA.finite_coker
  have hSQ : S.map Q = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨y, rfl⟩ := A.range.mkQ_surjective z
    obtain ⟨⟨x, b⟩, hxb⟩ := hSurj y
    change A x + (b : V) = y at hxb
    have hA0 : Q (A x) = 0 := (Submodule.Quotient.mk_eq_zero A.range).2 ⟨x, rfl⟩
    refine ⟨b, b.property, ?_⟩
    change Q (b : V) = Q y
    rw [← hxb, map_add, hA0, zero_add]
  have hTop : Submodule.span ℝ (range (Q ∘ f)) = ⊤ := by
    rw [range_comp, ← Submodule.map_span]
    exact hSQ
  obtain ⟨a, ha, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (range (Q ∘ f))
  choose g hg using ha
  refine ⟨_, g, fun y ↦ ?_⟩
  have hEy : Q y ∈ LinearMap.range (Fintype.linearCombination ℝ a) := by
    rw [Fintype.range_linearCombination, hspan, hTop]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := hEy
  have hC : Q (∑ j, c j • f (g j)) = Q y := by
    rw [map_sum]
    simp only [map_smul]
    simpa only [Fintype.linearCombination_apply, ← hg, Function.comp_apply] using hc
  have hker : y - ∑ j, c j • f (g j) ∈ A.range := by
    apply (Submodule.Quotient.mk_eq_zero A.range).1
    change Q (y - ∑ j, c j • f (g j)) = 0
    rw [map_sub, hC, sub_self]
  obtain ⟨x, hx⟩ := hker
  exact ⟨x, c, (eq_add_of_sub_eq hx.symm)⟩

end JainFirst.Pairwise
