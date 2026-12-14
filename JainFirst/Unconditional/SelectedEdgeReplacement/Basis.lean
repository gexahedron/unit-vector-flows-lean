module

public import JainFirst.Unconditional.CylindricalEndBlocks.Main
public import JainFirst.Unconditional.MovingTotalHomotopy.Ends
public import JainFirst.Pairwise.RetractedEdgeComparison

/-! Transfer the kernel inclusion across chord relabellings and endpoint normalizations. -/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.SelectedEdgeReplacement

open JainFirst.Pairwise JainFirst.Pairwise.TwoBlockAcyclicity
  JainFirst.Unconditional.CylindricalEndBlocks
  JainFirst.Unconditional.MovingTotalHomotopy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {X Y k : Type} [Field k]

def ExactCount (A : X → X → Type) (w : ∀ {i o}, A i o → k) : Prop :=
  ∃ (fx : Fintype X) (fa : ∀ i o, Fintype (A i o)),
    let _ := fx
    let _ := fa
    Acyclic (count A w).mulVecLin

theorem read_count (A : X → X → Type) (w : ∀ {i o}, A i o → k)
    [fx : Fintype X] [fa : ∀ i o, Fintype (A i o)] :
    ExactCount A w ↔ Acyclic (count A w).mulVecLin := by
  refine ⟨?_,fun h ↦ ⟨fx,fa,h⟩⟩
  rintro ⟨fx',fa',h⟩
  cases Subsingleton.elim fx' fx
  cases Subsingleton.elim fa' fa
  exact h

theorem change_basis (e : X ≃ Y) (u : X → kˣ)
    (A : X → X → Type) (w : ∀ {i o}, A i o → k)
    (B : Y → Y → Type) (v : ∀ {i o}, B i o → k)
    (r : ∀ i o, A i o ≃ B (e i) (e o))
    (h : ∀ i o (q : A i o), v (r i o q) = (u o : k) * w q * (((u i)⁻¹ : kˣ) : k)) :
    ExactCount A w ↔ ExactCount B v := by
  classical
  have hc [Fintype X] [Fintype Y] [∀ i o, Fintype (A i o)] [∀ i o, Fintype (B i o)] :
      ExactCount A w ↔ ExactCount B v := by
    rw [read_count,read_count]
    exact (square_zero_and_acyclic_iff_of_equiv (gaugedChordEquiv e u)
      (weightedDifferential_congr_unit e u A w B v r h)).2
  constructor
  · rintro ⟨fx,fa,ha⟩
    let _ := Fintype.ofEquiv X e
    let _ : ∀ i o, Fintype (B i o) := by
      intro i o
      exact Fintype.ofEquiv _ ((r (e.symm i) (e.symm o)).trans
        (Equiv.cast (congrArg₂ B (e.apply_symm_apply i) (e.apply_symm_apply o))))
    exact hc.mp ⟨fx,fa,ha⟩
  rintro ⟨fy,fb,hb⟩
  let _ := Fintype.ofEquiv Y e.symm
  let _ : ∀ i o, Fintype (A i o) := fun i o ↦ Fintype.ofEquiv _ (r i o).symm
  exact hc.mpr ⟨fy,fb,hb⟩

end JainFirst.Unconditional.SelectedEdgeReplacement
