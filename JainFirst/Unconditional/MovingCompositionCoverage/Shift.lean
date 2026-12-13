module

public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetDifference

/-! A fixed longitudinal shift preserves the outer profile and decay rate. -/

@[expose] public noncomputable section

open Set
open scoped Pointwise

namespace JainFirst.Unconditional.ContinuationNearbyCoordinates

set_option autoImplicit false

local notation "Point" => (ℝ × ℝ)

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Translating the end changes the multiplicative constant but leaves the
retained exponent and the full transverse profile unchanged. -/
theorem AmbientTailJets.longitudinal {f e : Point → A} {out : Bool} {rate : ℝ}
    (h : AmbientTailJets f e out rate) (a : ℝ)
    (he : ∀ z, e (z + (a, 0)) = e z) :
    AmbientTailJets (fun z ↦ f (z + (a, 0))) e out rate := by
  intro k
  obtain ⟨C, R, hC, hR, hB⟩ := h k
  have ha := abs_nonneg a
  refine ⟨C * Real.exp (|rate| * |a|), R + |a|, by positivity, by positivity, ?_⟩
  intro z hz hs
  have hset : ((a, (0 : ℝ)) : Point) +ᵥ Floer.closedStrip = Floer.closedStrip := by
    ext x
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    simp [Floer.closedStrip]
  have hdiff : (fun z ↦ f (z + (a, 0))) - e = fun z ↦ (f - e) (z + (a, 0)) := by
    funext y
    simp only [Pi.sub_apply, he]
  rw [hdiff, iteratedFDerivWithin_comp_add_right, hset]
  have hz' : z + (a, 0) ∈ Floer.closedStrip := by
    simpa [Floer.closedStrip] using hz
  have hs' : if out then (z + (a, 0)).1 ≤ -R else R ≤ (z + (a, 0)).1 := by
    cases out <;> simp only [Bool.false_eq_true, ite_false, ite_true, Prod.fst_add] at hs ⊢
    · linarith [neg_le_abs a]
    · linarith [le_abs_self a]
  refine (hB _ hz' hs').trans ?_
  rw [mul_assoc, ← Real.exp_add, Prod.fst_add]
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  change -rate * |z.1 + a| ≤ |rate| * |a| + -rate * |z.1|
  have h₁ : abs (|z.1| - |z.1 + a|) ≤ |a| := by
    simpa using abs_abs_sub_abs_le_abs_sub z.1 (z.1 + a)
  have h₂ := le_abs_self (rate * (|z.1| - |z.1 + a|))
  rw [abs_mul] at h₂
  linarith [h₂.trans (mul_le_mul_of_nonneg_left h₁ (abs_nonneg rate))]

end JainFirst.Unconditional.ContinuationNearbyCoordinates
