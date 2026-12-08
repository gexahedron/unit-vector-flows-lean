module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckWindowsPair

/-! Compatibility of exact signed plane charts through several genuine
generations. The same finite attaching coordinate is inherited through an
ancestor, and subtrees at distinct ancestor points are physically distant. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

/-- Composition of two true finite attachments does not invent a new
ancestor-coordinate attachment; the grandchild is at the parent's
attaching point, and the signed relative scales multiply. -/
theorem finite_descendant_attachment_transitive
    {a b c : ℕ → ℂ} {r s t : ℕ → ℝ}
    (hr : ∀ n, r n ≠ 0) (hs : ∀ n, s n ≠ 0) {p q : ℂ}
    (hba : Tendsto (fun n ↦ (b n-a n)/(r n : ℂ)) atTop (𝓝 p))
    (hcb : Tendsto (fun n ↦ (c n-b n)/(s n : ℂ)) atTop (𝓝 q))
    (hsr : Tendsto (fun n ↦ s n/r n) atTop (𝓝 0))
    (hts : Tendsto (fun n ↦ t n/s n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (c n-a n)/(r n : ℂ)) atTop (𝓝 p) ∧
    Tendsto (fun n ↦ t n/r n) atTop (𝓝 0) := by
  refine ⟨?_,?_⟩
  · have h := hba.add (hcb.mul hsr.ofReal)
    simp only [Complex.ofReal_zero,mul_zero,add_zero] at h
    refine h.congr fun n ↦ ?_
    rw [Complex.ofReal_div]
    have hr' : (r n : ℂ) ≠ 0 := by exact_mod_cast hr n
    have hs' : (s n : ℂ) ≠ 0 := by exact_mod_cast hs n
    field_simp
    ring
  · have h := hts.mul hsr
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    field_simp [hr n,hs n]

/-- Two smaller charts attached at different finite points of the same
actual ancestor are distant at their larger scale. No choices of their
limits or extra trim regions enter this statement. -/
theorem descendants_at_distinct_ancestor_points_distant
    {a b c : ℕ → ℂ} {r s t : ℕ → ℝ}
    (hr : ∀ n, r n ≠ 0) (ht : ∀ n, t n ≠ 0) {p q : ℂ} (hpq : p ≠ q)
    (hba : Tendsto (fun n ↦ (b n-a n)/(r n : ℂ)) atTop (𝓝 p))
    (hca : Tendsto (fun n ↦ (c n-a n)/(r n : ℂ)) atTop (𝓝 q))
    (hsr : Tendsto (fun n ↦ s n/r n) atTop (𝓝 0))
    (htr : Tendsto (fun n ↦ t n/r n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ dist (b n) (c n) / max |s n| |t n|) atTop atTop := by
  let L := dist p q
  have hL : 0 < L := dist_pos.2 hpq
  let d (n : ℕ) := |r n| * L
  have hd (n : ℕ) : 0 < d n := mul_pos (abs_pos.2 (hr n)) hL
  have hDist : Tendsto (fun n ↦ dist (b n) (c n) / d n) atTop (𝓝 1) := by
    have h := ((hba.sub hca).norm).div_const L
    have h₀ : ‖p-q‖ / L = 1 := by rw [← dist_eq_norm,show dist p q = L by rfl,div_self hL.ne']
    rw [h₀] at h
    refine h.congr fun n ↦ ?_
    rw [← sub_div,sub_sub_sub_cancel_right,norm_div,norm_real,Real.norm_eq_abs,← dist_eq_norm,
      div_div]
  have hs : Tendsto (fun n ↦ |s n| / d n) atTop (𝓝 0) := by
    have h := hsr.abs.div_const L
    rw [abs_zero,zero_div] at h
    refine h.congr fun n ↦ ?_
    rw [abs_div,div_div]
  have ht' : Tendsto (fun n ↦ |t n| / d n) atTop (𝓝 0) := by
    have h := htr.abs.div_const L
    rw [abs_zero,zero_div] at h
    refine h.congr fun n ↦ ?_
    rw [abs_div,div_div]
  exact neck_charts_distant_at_larger_scale hd ht hDist hs ht'

/-- A chart already distant from an ancestor remains distant from a
genuine finite child of that ancestor. This closes the compatibility
case without adding a second attachment or counting duplicated windows. -/
theorem distant_chart_stays_distant_from_finite_child
    {a b c : ℕ → ℂ} {r s t : ℕ → ℝ}
    (hr : ∀ n, r n ≠ 0) (ht : ∀ n, t n ≠ 0) {p : ℂ}
    (hca : Tendsto (fun n ↦ (c n-a n)/(r n : ℂ)) atTop (𝓝 p))
    (htr : Tendsto (fun n ↦ t n/r n) atTop (𝓝 0))
    (hFar : Tendsto (fun n ↦ dist (a n) (b n) / max |r n| |s n|) atTop atTop) :
    Tendsto (fun n ↦ dist (c n) (b n) / max |s n| |t n|) atTop atTop := by
  have hpos : ∀ᶠ n in atTop, 0 < dist (a n) (b n) := by
    filter_upwards [hFar.eventually_ge_atTop 1] with n hn
    by_contra! he
    rw [le_antisymm he dist_nonneg,zero_div] at hn
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 hpos
  let κ (n : ℕ) := n+N
  have hκ : StrictMono κ := fun _ _ h ↦ Nat.add_lt_add_right h _
  have hTop := hκ.tendsto_atTop
  let d (n : ℕ) := dist (a (κ n)) (b (κ n))
  have hd (n : ℕ) : 0 < d n := hN _ (Nat.le_add_left _ _)
  have hmax : Tendsto (fun n ↦ max |r (κ n)| |s (κ n)| / d n) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (hFar.comp hTop)).congr fun n ↦ ?_
    simp only [Function.comp_apply,inv_div,d]
  have hr₀ : Tendsto (fun n ↦ |r (κ n)| / d n) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ div_nonneg (abs_nonneg _) (hd n).le)
      (fun n ↦ div_le_div_of_nonneg_right (le_max_left _ _) (hd n).le) hmax
  have hs₀ : Tendsto (fun n ↦ |s (κ n)| / d n) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ div_nonneg (abs_nonneg _) (hd n).le)
      (fun n ↦ div_le_div_of_nonneg_right (le_max_right _ _) (hd n).le) hmax
  have hsmall : Tendsto (fun n ↦ dist (c (κ n)) (a (κ n)) / d n) atTop (𝓝 0) := by
    have h := ((hca.comp hTop).norm).mul hr₀
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    rw [Function.comp_apply,norm_div,norm_real,Real.norm_eq_abs,← dist_eq_norm]
    field_simp [abs_ne_zero.2 (hr (κ n)),(hd n).ne']
  have ht₀ : Tendsto (fun n ↦ |t (κ n)| / d n) atTop (𝓝 0) := by
    have h := ((htr.comp hTop).abs).mul hr₀
    rw [abs_zero,mul_zero] at h
    refine h.congr fun n ↦ ?_
    rw [Function.comp_apply,abs_div]
    field_simp [abs_ne_zero.2 (hr (κ n)),(hd n).ne']
  have hD : Tendsto (fun n ↦ dist (c (κ n)) (b (κ n)) / d n) atTop (𝓝 1) := by
    exact neck_normalized_distance_tendsto_one hd hsmall (by
      simpa only [dist_self,zero_div] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0)))
  exact (tendsto_add_atTop_iff_nat N).1
    (neck_charts_distant_at_larger_scale hd (fun n ↦ ht (κ n)) hD hs₀ ht₀)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.finite_descendant_attachment_transitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.finite_descendant_attachment_transitive

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.descendants_at_distinct_ancestor_points_distant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.descendants_at_distinct_ancestor_points_distant

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.distant_chart_stays_distant_from_finite_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.distant_chart_stays_distant_from_finite_child
