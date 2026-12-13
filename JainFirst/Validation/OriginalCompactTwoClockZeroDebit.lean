module

public import JainFirst.Unconditional.FixedContinuationFiniteness.Cancellation

/-!
# State-zero debit on a ranked two-clock list

All signs, physical areas, the correction limit and the lower bound from
observation are inputs on the same list. Only the scalar accounting is done
here. Neither prescribed clock correction is required to vanish.
-/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Topology

namespace JainFirst.Unconditional.CompactRelativeEnergy

set_option autoImplicit false

/-- Cancel the cap costs and recover every state mark and the full energy sum
on the original two-clock tags, before eliminating any autonomous row. -/
theorem two_clock_zero_debit {X V : Type} [AddCommGroup V] {m N : ℕ}
    (e : Fin (m+1) ≃ (Bool ⊕ Fin N)) (area : V →ₗ[ℤ] ℝ) (cap : X → V)
    {o i : X} (out inp : Bool ⊕ Fin N → X)
    (ho : out (e 0) = o) (hi : inp (e (Fin.last m)) = i)
    (hm : ∀ t : Fin m, inp (e t.castSucc) = out (e t.succ))
    (src : ℕ → V) (block : Bool ⊕ Fin N → V) (k : Bool ⊕ Fin N → ℤ)
    (en corr : ℕ → ℝ) (w g : Bool ⊕ Fin N → ℝ)
    (hCorr : Tendsto corr atTop (𝓝 (∑ j, g j)))
    (hsrc : ∀ n, en n - corr n = area (src n) + area (cap i) - area (cap o))
    (hblock : ∀ j, w j - g j = area (block j) + area (cap (inp j)) - area (cap (out j)))
    (hdebit : ∀ n, area (src n - ∑ t, block (e t)) =
      Real.pi * ((0 - ∑ t, k (e t) : ℤ) : ℝ))
    (hk : ∀ j, 0 ≤ k j)
    (hseen : ∀ {L : ℝ}, Tendsto en atTop (𝓝 L) → (∑ j, w j) ≤ L) :
    (∀ j, k j = 0) ∧ Tendsto en atTop (𝓝 (∑ j, w j)) := by
  let γ := ∑ j, g j
  have hγ : Tendsto (fun n ↦ corr n - γ) atTop (𝓝 (γ - γ)) := hCorr.sub_const γ
  rw [sub_self] at hγ
  -- Only the centred correction has limit zero. The distinguished rank
  -- used by cancellation carries a zero scalar, not a designated profile.
  have hc : Tendsto (fun n ↦ en n - γ) atTop
      (𝓝 ((∑ t, (w (e t) - g (e t))) - Real.pi * ((∑ t, k (e t) : ℤ) : ℝ))) := by
    refine FixedContinuationFiniteness.limit_by_cancellation (N := m) 0 area
      (fun x ↦ area (cap x)) (o := o) (i := i)
      (a := fun t ↦ out (e t)) (b := fun t ↦ inp (e t)) ho hi hm
      src (fun t ↦ block (e t)) (fun t ↦ k (e t)) (fun n ↦ en n - γ)
      (fun t ↦ w (e t) - g (e t)) hγ ?_ ?_ ?_
    · intro n
      rw [← hsrc n, sub_add_sub_cancel]
    · intro t
      rw [← hblock (e t)]
      simp
    · intro n
      rw [hdebit n, zero_sub, Int.cast_neg, neg_mul, mul_neg]
  rw [Finset.sum_sub_distrib, e.sum_comp w, e.sum_comp g, e.sum_comp k] at hc
  have hlim : Tendsto en atTop (𝓝 ((∑ j, w j) - Real.pi * ((∑ j, k j : ℤ) : ℝ))) := by
    have h := hc.add_const (∑ j, g j)
    rw [sub_right_comm, sub_add_cancel] at h
    exact h.congr' (Eventually.of_forall fun n ↦ sub_add_cancel (en n) γ)
  have hsum : (∑ j, k j) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun j _ ↦ hk j)
    apply le_of_not_gt
    intro hp
    have hp' : (0 : ℝ) < ((∑ j, k j : ℤ) : ℝ) := by exact_mod_cast hp
    exact (sub_lt_self _ (mul_pos Real.pi_pos hp')).not_ge (hseen hlim)
  rw [hsum, Int.cast_zero, mul_zero, sub_zero] at hlim
  refine ⟨fun j ↦ le_antisymm ?_ (hk j), hlim⟩
  exact (Finset.single_le_sum (f := k) (fun t _ ↦ hk t) (Finset.mem_univ j)).trans hsum.le

end JainFirst.Unconditional.CompactRelativeEnergy

/-- info: 'JainFirst.Unconditional.CompactRelativeEnergy.two_clock_zero_debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactRelativeEnergy.two_clock_zero_debit
