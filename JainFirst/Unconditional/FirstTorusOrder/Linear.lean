module

public import JainFirst.Pairwise.VertexOrderComparison
public import JainFirst.Unconditional.CylindricalEndBlocks.Main
public import Mathlib.Algebra.CharP.Two

/-! Transport a scalar square along the actual surjective torus map. -/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.FirstTorusOrder

open Function Matrix JainFirst.Pairwise.VertexOrder
  JainFirst.Unconditional.CylindricalEndBlocks

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {X Y k : Type} [Field k] [CharP k 2]

def Scalar [Fintype X] (d : Matrix X X k) (c : k) : Prop :=
  ∀ x : X → k, d *ᵥ d *ᵥ x = c • x

theorem scalar_equiv {d : (X → k) →ₗ[k] (X → k)}
    {u : (Y → k) →ₗ[k] (Y → k)} (e : (X → k) ≃ₗ[k] (Y → k))
    (h : ∀ x, e (d x) = u (e x)) (c : k) (hd : ∀ x, d (d x) = c • x) :
    ∀ y, u (u y) = c • y := by
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← h,← h,hd,map_smul]

variable [Fintype X] [Fintype Y]

theorem transfer_scalar [Nonempty X] (d h : Matrix X X k) (I : Matrix Y X k) (R : Matrix X Y k)
    (Q : Matrix Y Y k) (c : k)
    (hcard : Nat.card Y ≤ Nat.card X)
    (hd : Scalar d c)
    (hi : ∀ x, I *ᵥ d *ᵥ x = Q *ᵥ I *ᵥ x)
    (ht : ∀ x, x = R *ᵥ I *ᵥ x + (d *ᵥ h *ᵥ x + h *ᵥ d *ᵥ x))
    (ha : ∀ x, ¬ Relation.TransGen (fun u v ↦ (d * h + h * d) v u ≠ 0) x x) :
    Nonempty Y ∧ Scalar Q c := by
  classical
  have he : R * I = 1 + (d * h + h * d) := by
    apply Matrix.mulVec_injective
    funext x
    rw [add_mulVec,one_mulVec,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec]
    have hl := congrArg (fun a ↦ a + (d *ᵥ h *ᵥ x + h *ᵥ d *ᵥ x)) (ht x)
    have hz (v : X → k) : v + v = 0 := funext fun j ↦ CharTwo.add_self_eq_zero (v j)
    rw [add_assoc,hz,add_zero] at hl
    exact hl.symm
  simp only [Nat.card_eq_fintype_card] at hcard
  have hb := comparison_bijective d h I R he ha hcard
  constructor
  · by_contra hn
    have hh : (1 : X → k) = 0 := hb.1 (funext fun y ↦ (hn ⟨y⟩).elim)
    exact one_ne_zero (congrFun hh (Classical.choice ‹Nonempty X›))
  intro y
  obtain ⟨x,rfl⟩ := hb.2 y
  rw [← hi,← hi,hd x,mulVec_smul]

theorem unique_scalar [Nonempty X] {d : Matrix X X k} {a b : k}
    (h : Scalar d a) (h' : Scalar d b) : a = b := by
  obtain ⟨x⟩ := ‹Nonempty X›
  simpa using congrFun ((h (fun _ ↦ 1)).symm.trans (h' _)) x

end JainFirst.Unconditional.FirstTorusOrder
