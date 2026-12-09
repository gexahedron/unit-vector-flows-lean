module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin

/-! Choose a positive common radius over the literal finite paper
carriers, with the empty case handled without assuming any face exists. -/

public noncomputable section

namespace JainFirst.Unconditional.DiscNonlinear

set_option autoImplicit false

/-- Choose one strictly positive radius below every bound on a finite
original carrier. The inserted radius one handles an empty carrier
without selecting or discarding any face. -/
theorem exists_finite_retainedDisc_common_radius {C R : Type} [Finite C]
    [LinearOrder R] [Zero R] [One R] (h01 : (0 : R) < 1) (r : C → R)
    (hr : ∀ c, 0 < r c) : ∃ r₀ > (0 : R), ∀ c, r₀ ≤ r c := by
  classical
  let := Fintype.ofFinite C
  let S := insert 1 (Finset.univ.image r)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨S.min' hS, ?_, fun c ↦ Finset.min'_le S _ ?_⟩
  · have h := Finset.mem_insert.1 (Finset.min'_mem S hS)
    rcases h with h | h
    · rw [h]
      exact h01
    · obtain ⟨c, _, hc⟩ := Finset.mem_image.1 h
      rw [← hc]
      exact hr c
  · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨c, Finset.mem_univ c, rfl⟩)

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_finite_retainedDisc_common_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_finite_retainedDisc_common_radius

end JainFirst.Unconditional.DiscNonlinear
