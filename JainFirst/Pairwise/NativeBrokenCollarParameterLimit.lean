module

public import JainFirst.Pairwise.NativeCoherentBrokenCollar

/-! Recover the original collar parameter from cofinal long-neck coverage.
The collar need only be injective; no extension at an excluded endpoint is used. -/

@[expose] public noncomputable section

open Filter Function Set Topology
open scoped Topology

namespace JainFirst.Analysis.NativeCoherentBrokenCollar

set_option autoImplicit false

/-- A sequence of points in a fixed injective collar has parameter tending
to zero if it is eventually represented in that same collar beyond each
prescribed neck bound. -/
theorem tendsto_parameter_zero_of_cofinal_neck {X : Type*} {N : ℝ} (hN : 0 < N)
    (g : Ioo (0 : ℝ) (1 / N) → X) (hg : Injective g)
    (s : ℕ → Ioo (0 : ℝ) (1 / N))
    (hcover : ∀ R₁ : ℝ, ∀ᶠ n in atTop, ∃ t,
      R₁ < (reciprocalNeckHomeomorph hN t).val ∧ g t = g (s n)) :
    Tendsto (fun n ↦ (s n).val) atTop (𝓝 (0 : ℝ)) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [hcover (1 / ε)] with n hn
  obtain ⟨t, ht, he⟩ := hn
  have heq : t = s n := hg he
  rw [← heq, Real.dist_eq, sub_zero, abs_of_pos t.property.1]
  rw [reciprocalNeckHomeomorph_apply] at ht
  simpa only [one_mul] using (div_lt_div_iff₀ hε t.property.1).mp ht

end JainFirst.Analysis.NativeCoherentBrokenCollar

/-- info: 'JainFirst.Analysis.NativeCoherentBrokenCollar.tendsto_parameter_zero_of_cofinal_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.NativeCoherentBrokenCollar.tendsto_parameter_zero_of_cofinal_neck
