module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassPackedRays

/-! Complete the finitely many missing positive real samples of a
literal root ray by one strict subsequence. Only those samples change;
the original attachment mark at infinity is unchanged. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false

theorem exists_complete_compact_chart_real_ray
    {M : Type*} [MetricSpace M] {K : Set M} (hK : IsCompact K)
    (F : Finset ℂ) (m : ℕ → ℝ → M) (v : ℝ → M)
    (hm : ∀ n t, m n t ∈ K)
    (hv : ∀ (t : ℝ), 0 < t → (t : ℂ) ∉ F → Tendsto (fun n ↦ m n t) atTop (𝓝 (v t))) :
    ∃ (τ : ℕ → ℕ) (v' : ℝ → M), StrictMono τ ∧
      (∀ t > 0, Tendsto (fun n ↦ m (τ n) t) atTop (𝓝 (v' t))) ∧ v' =ᶠ[atTop] v := by
  classical
  let R := F.image Complex.re
  let g (n : ℕ) (t : R) := m n t.val
  have hC : IsCompact (Set.pi univ (fun _ : R ↦ K)) := isCompact_univ_pi (fun _ ↦ hK)
  have hg (n : ℕ) : g n ∈ Set.pi univ (fun _ : R ↦ K) := fun t _ ↦ hm n t.val
  obtain ⟨q,_,τ,hτ,hlim⟩ := hC.tendsto_subseq hg
  let v' (t : ℝ) := if ht : t ∈ R then q ⟨t,ht⟩ else v t
  refine ⟨τ,v',hτ,?_,?_⟩
  · intro t hpos
    by_cases h : t ∈ R
    · simpa only [v',dite_eq_left h,g,Function.comp_def] using ((continuous_apply (⟨t,h⟩ : R)).tendsto q).comp hlim
    · have hnot : (t : ℂ) ∉ F := fun he ↦ h (by
        exact Finset.mem_image.2 ⟨(t:ℂ),he,Complex.ofReal_re t⟩)
      simpa only [v',dite_eq_right h,Function.comp_def] using (hv t hpos hnot).comp hτ.tendsto_atTop
  · obtain ⟨B,hB⟩ := R.bddAbove
    filter_upwards [eventually_gt_atTop B] with t ht
    have H : t ∉ R := fun h ↦ (not_lt_of_ge (hB h)) ht
    simp only [v',dite_eq_right H]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_complete_compact_chart_real_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_complete_compact_chart_real_ray
