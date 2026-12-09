module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

/-!
# The top product in a nilpotent ideal depends only on the linear jet

For `n` factors in an ideal `I`, changing every factor modulo `I^2`
changes their product only modulo `I^(n+1)`. Thus in a finite square-zero
coordinate algebra, the image of the top monomial is determined entirely
by the linear terms of the images of the generators.

-/

@[expose] public section

namespace TopProductJet

variable {R : Type*} [CommRing R]

theorem prod_mem_pow (I : Ideal R) (n : ℕ) (f : Fin n → R)
    (hf : ∀ i, f i ∈ I) : (∏ i, f i) ∈ I ^ n := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (Ideal.prod_mem_prod (s := Finset.univ) (I := fun _ : Fin n => I)
      (x := f) (fun i _ => hf i))

/-- Multiplication of `n` first-order terms is insensitive modulo `I^(n+1)`
to all changes of order at least two in the individual terms. -/
theorem prod_sub_prod_mem (I : Ideal R) (n : ℕ) (f g : Fin n → R)
    (hf : ∀ i, f i ∈ I) (hg : ∀ i, g i ∈ I)
    (hfg : ∀ i, f i - g i ∈ I ^ 2) :
    (∏ i, f i) - (∏ i, g i) ∈ I ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have htail := ih (fun i => f i.succ) (fun i => g i.succ)
      (fun i => hf i.succ) (fun i => hg i.succ) (fun i => hfg i.succ)
    have h₁ := Ideal.mul_mem_mul (hfg 0)
      (prod_mem_pow I n (fun i => f i.succ) (fun i => hf i.succ))
    have h₂ := Ideal.mul_mem_mul (hg 0) htail
    have h₁' : (f 0 - g 0) * (∏ i : Fin n, f i.succ) ∈ I ^ (n + 1 + 1) := by
      simpa only [← pow_add, Nat.add_comm 2 n, Nat.add_assoc, Nat.reduceAdd] using h₁
    have h₂' : g 0 * ((∏ i : Fin n, f i.succ) - (∏ i : Fin n, g i.succ)) ∈
        I ^ (n + 1 + 1) := by
      simpa only [← pow_succ', Nat.add_assoc] using h₂
    convert (I ^ (n + 1 + 1)).add_mem h₁' h₂' using 1
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    ring

/-- If the next power vanishes, the top product is exactly its linear-jet product. -/
theorem prod_eq_of_nilpotent (I : Ideal R) (n : ℕ) (hI : I ^ (n + 1) = ⊥)
    (f g : Fin n → R) (hf : ∀ i, f i ∈ I) (hg : ∀ i, g i ∈ I)
    (hfg : ∀ i, f i - g i ∈ I ^ 2) :
    (∏ i, f i) = ∏ i, g i := by
  apply sub_eq_zero.mp
  simpa only [hI, Ideal.mem_bot] using prod_sub_prod_mem I n f g hf hg hfg

end TopProductJet
