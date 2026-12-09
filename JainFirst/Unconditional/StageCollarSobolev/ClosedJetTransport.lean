module

public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Analysis.Normed.Module.Basic

/-! A true equivalence of ambient jet carriers transports their exact
closed core spans, using both directions of raw core correspondence. -/

@[expose] public noncomputable section

open Set

namespace JainFirst.Unconditional.StageCollarSobolev

set_option autoImplicit false
set_option Elab.async false

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Passing to the completions does not require either generating core
to be closed or to be the entire ambient Lp space. -/
theorem closedJetSpan_map (e : X ≃L[ℝ] Y) {A : Set X} {B : Set Y}
    (hAB : MapsTo e A B) (hBA : MapsTo e.symm B A) :
    (Submodule.span ℝ A).topologicalClosure.map e.toLinearEquiv.toLinearMap =
      (Submodule.span ℝ B).topologicalClosure := by
  have he : e '' A = B := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact hAB hx
    · intro y hy
      exact ⟨e.symm y,hBA hy,e.apply_symm_apply y⟩
  apply SetLike.coe_injective
  change e '' closure (↑(Submodule.span ℝ A) : Set X) =
    closure (↑(Submodule.span ℝ B) : Set Y)
  rw [show e '' closure (↑(Submodule.span ℝ A) : Set X) =
      closure (e '' (↑(Submodule.span ℝ A) : Set X)) from e.toHomeomorph.image_closure _]
  congr 1
  change ↑((Submodule.span ℝ A).map e.toLinearEquiv.toLinearMap) =
    (↑(Submodule.span ℝ B) : Set Y)
  rw [Submodule.map_span, show e.toLinearEquiv.toLinearMap '' A = B from he]

/-- Exact restriction to the two fully completed closed jet cores. -/
def closedJetSpanEquiv (e : X ≃L[ℝ] Y) {A : Set X} {B : Set Y}
    (hAB : MapsTo e A B) (hBA : MapsTo e.symm B A) :
    (Submodule.span ℝ A).topologicalClosure ≃L[ℝ] (Submodule.span ℝ B).topologicalClosure :=
  e.ofSubmodules _ _ (closedJetSpan_map e hAB hBA)

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.closedJetSpan_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.closedJetSpan_map
