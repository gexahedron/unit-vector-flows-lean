module

public import JainFirst.Floer.TorusHomotopyAcyclic
import Mathlib.Algebra.BigOperators.Fin

/-! A matched string has a finite enumeration in the order of its physical squares.
The output of the last map comes first in this enumeration. -/

@[expose] public noncomputable section

open JainFirst.Floer.TorusHomotopy

namespace JainFirst.Unconditional.SelectedTorusError

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {L : X → X → ℝ → ℤ → Prop}

def Word (L : X → X → ℝ → ℤ → Prop) (x y : X) (a : ℝ) (i : ℤ) : Prop :=
  ∃ (n : ℕ) (u v : Fin (n+1) → X) (s : Fin (n+1) → ℝ) (k : Fin (n+1) → ℤ),
    v 0 = y ∧ u (Fin.last n) = x ∧
    (∀ t : Fin n, u t.castSucc = v t.succ) ∧
    (∀ t, L (u t) (v t) (s t) (k t)) ∧ ∑ t, s t = a ∧ ∑ t, k t = i

variable {x y z : X} {a b : ℝ} {i j : ℤ}

theorem one (h : L x y a i) : Word L x y a i :=
  ⟨0,fun _ ↦ x,fun _ ↦ y,fun _ ↦ a,fun _ ↦ i,
    rfl,rfl,Fin.elim0,fun _ ↦ h,by simp,by simp⟩

theorem snoc (h : Word L x y a i) (h' : L y z b j) : Word L x z (a+b) (i+j) := by
  obtain ⟨n,u,v,s,k,hv,hu,hm,hL,ha,hi⟩ := h
  refine ⟨n+1,Fin.cons y u,Fin.cons z v,Fin.cons b s,Fin.cons j k,rfl,?_,?_,?_,?_,?_⟩
  · rw [show Fin.last (n+1) = (Fin.last n).succ from rfl,Fin.cons_succ,hu]
  · intro t
    cases t using Fin.cases with
    | zero => simpa only [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ] using hv.symm
    | succ r =>
      rw [← Fin.succ_castSucc,Fin.cons_succ,Fin.cons_succ]
      exact hm r
  · intro t
    cases t using Fin.cases with
    | zero => exact h'
    | succ r =>
      simp only [Fin.cons_succ]
      exact hL r
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rw [ha,add_comm]
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rw [hi,add_comm]

theorem enumerate (h : Matched L x y a i) : Word L x y a i := by
  suffices hh : Word L x y a i ∧
      ∀ {w c l}, Word L w x c l → Word L w y (c+a) (l+i) from hh.1
  induction h with
  | one h => exact ⟨one h,fun hw ↦ snoc hw h⟩
  | join _ _ h₁ h₂ =>
    refine ⟨h₂.2 h₁.1,?_⟩
    intro w c l hw
    rw [← add_assoc,← add_assoc]
    exact h₂.2 (h₁.2 hw)

end JainFirst.Unconditional.SelectedTorusError
