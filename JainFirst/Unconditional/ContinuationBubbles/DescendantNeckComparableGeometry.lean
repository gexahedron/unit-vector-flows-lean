module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinementHeredity

/-! A comparable intermediate chart has scale comparable to the
annular radius. It is larger than the previous inner chart and smaller
than the old outer chart. The existing signed affine charts are not
moved; their actual finite attaching coordinates are computed. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4900000

/-- A genuinely intermediate signed scale gives two consecutive finite
attachments. The old inner has actual readback `offset/ratio` in the
new chart; the new chart retains the old outer attaching coordinate. -/
theorem comparable_neck_nested_signed_attachments
    {a b c : ℕ → ℂ} {r s t d : ℕ → ℝ}
    (hr : ∀ n, r n ≠ 0) (ht : ∀ n, t n ≠ 0) (hd : ∀ n, 0 < d n)
    {p offset : ℂ} {ratio : ℝ} (hRatio : ratio ≠ 0)
    (hOldPoint : Tendsto (fun n ↦ (b n-a n)/(r n : ℂ)) atTop (𝓝 p))
    (hOffset : Tendsto (fun n ↦ (b n-c n)/(d n : ℂ)) atTop (𝓝 offset))
    (hComparable : Tendsto (fun n ↦ t n/d n) atTop (𝓝 ratio))
    (hInner : Tendsto (fun n ↦ s n/d n) atTop (𝓝 0))
    (hDepth : Tendsto (fun n ↦ d n/|r n|) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (b n-c n)/(t n : ℂ)) atTop (𝓝 (offset/(ratio : ℂ))) ∧
    Tendsto (fun n ↦ s n/t n) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (c n-a n)/(r n : ℂ)) atTop (𝓝 p) ∧
    Tendsto (fun n ↦ t n/r n) atTop (𝓝 0) := by
  have hRatioC : (ratio : ℂ) ≠ 0 := by exact_mod_cast hRatio
  have hInPoint : Tendsto (fun n ↦ (b n-c n)/(t n : ℂ)) atTop (𝓝 (offset/(ratio : ℂ))) := by
    refine (hOffset.div hComparable.ofReal hRatioC).congr fun n ↦ ?_
    change ((b n-c n)/(d n : ℂ))/((t n/d n : ℝ) : ℂ) = _
    rw [Complex.ofReal_div]
    have ht' : (t n : ℂ) ≠ 0 := by exact_mod_cast ht n
    have hd' : (d n : ℂ) ≠ 0 := by exact_mod_cast (hd n).ne'
    field_simp
  have hInScale : Tendsto (fun n ↦ s n/t n) atTop (𝓝 0) := by
    have h := hInner.div hComparable hRatio
    rw [zero_div] at h
    refine h.congr fun n ↦ ?_
    change (s n/d n)/(t n/d n) = _
    field_simp [(hd n).ne',ht n]
  have hd' : Tendsto (fun n ↦ d n/r n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    exact hDepth.congr fun n ↦ by rw [Real.norm_eq_abs,abs_div,abs_of_pos (hd n)]
  have hOutScale : Tendsto (fun n ↦ t n/r n) atTop (𝓝 0) := by
    have h := hComparable.mul hd'
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    field_simp [(hd n).ne',hr n]
  have hDelta : Tendsto (fun n ↦ (b n-c n)/(r n : ℂ)) atTop (𝓝 0) := by
    have h := hInPoint.mul hOutScale.ofReal
    rw [Complex.ofReal_zero,mul_zero] at h
    refine h.congr fun n ↦ ?_
    rw [Complex.ofReal_div]
    have ht' : (t n : ℂ) ≠ 0 := by exact_mod_cast ht n
    have hr' : (r n : ℂ) ≠ 0 := by exact_mod_cast hr n
    field_simp
  refine ⟨hInPoint,hInScale,?_,hOutScale⟩
  have h := hOldPoint.sub hDelta
  rw [sub_zero] at h
  refine h.congr fun n ↦ ?_
  rw [← sub_div]
  congr 1
  ring

/-- When the comparable analytic chart is really centered at the old
inner physical anchor, rather than merely at a nearby Hofer point, its
inner attaching coordinate is exactly zero at every index. -/
theorem comparable_neck_centered_inner_coordinate
    (b : ℕ → ℂ) (t : ℕ → ℝ) :
    (fun n ↦ (b n-b n)/(t n : ℂ)) = fun _ ↦ 0 := by
  funext n
  simp

/-- From bounded actual annular displacement and truly comparable
signed scale, extract one common strict subsequence with the exact
inner coordinate in the new chart and the exact new coordinate in the
old outer chart. No chart is reselected on the subsequence. -/
theorem comparable_neck_signed_insertion_refinement
    {a b c : ℕ → ℂ} {r s t d : ℕ → ℝ}
    (hr : ∀ n, r n ≠ 0) (ht : ∀ n, t n ≠ 0) (hd : ∀ n, 0 < d n)
    {p : ℂ} {A lo hi : ℝ} (hlo : 0 < lo)
    (hOldPoint : Tendsto (fun n ↦ (b n-a n)/(r n : ℂ)) atTop (𝓝 p))
    (hOffset : ∀ᶠ n in atTop, dist (c n) (b n) / d n ≤ A)
    (hComparable : ∀ᶠ n in atTop, |t n|/d n ∈ Icc lo hi)
    (hInner : Tendsto (fun n ↦ s n/d n) atTop (𝓝 0))
    (hDepth : Tendsto (fun n ↦ d n/|r n|) atTop (𝓝 0)) :
    ∃ (κ : ℕ → ℕ) (q : ℂ) (ratio : ℝ), StrictMono κ ∧ lo ≤ |ratio| ∧
      Tendsto (fun n ↦ t (κ n)/d (κ n)) atTop (𝓝 ratio) ∧
      Tendsto (fun n ↦ (b (κ n)-c (κ n))/(t (κ n) : ℂ)) atTop (𝓝 q) ∧
      Tendsto (fun n ↦ s (κ n)/t (κ n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (c (κ n)-a (κ n))/(r (κ n) : ℂ)) atTop (𝓝 p) ∧
      Tendsto (fun n ↦ t (κ n)/r (κ n)) atTop (𝓝 0) := by
  let v (n : ℕ) : ℂ × ℝ := ((b n-c n)/(d n : ℂ),t n/d n)
  have hV : ∀ᶠ n in atTop, v n ∈ closedBall (0 : ℂ) A ×ˢ Icc (-hi) hi := by
    filter_upwards [hOffset,hComparable] with n hO hC
    refine ⟨mem_closedBall_zero_iff.2 ?_,abs_le.1 ?_⟩
    · dsimp [v]
      rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (hd n),← dist_eq_norm,dist_comm]
      exact hO
    · dsimp [v]
      rw [abs_div,abs_of_pos (hd n)]
      exact hC.2
  obtain ⟨w,_,κ,hκ,hw⟩ :=
    ((isCompact_closedBall (0 : ℂ) A).prod (isCompact_Icc (a := -hi) (b := hi))).tendsto_subseq'
      hV.frequently
  have hA : Tendsto (fun n ↦ (b (κ n)-c (κ n))/(d (κ n) : ℂ)) atTop (𝓝 w.1) :=
    (continuous_fst.tendsto w).comp hw
  have hR : Tendsto (fun n ↦ t (κ n)/d (κ n)) atTop (𝓝 w.2) :=
    (continuous_snd.tendsto w).comp hw
  have hW : lo ≤ |w.2| := by
    by_contra! hn
    obtain ⟨n,h1,h2⟩ := ((hR.abs.eventually (gt_mem_nhds hn)).and
      (hκ.tendsto_atTop.eventually hComparable)).exists
    change |t (κ n)/d (κ n)| < lo at h1
    rw [abs_div,abs_of_pos (hd (κ n))] at h1
    exact (not_lt_of_ge h2.1) h1
  have hNZ : w.2 ≠ 0 := abs_pos.1 (hlo.trans_le hW)
  have hT := hκ.tendsto_atTop
  obtain ⟨hP,hS,hOutP,hOutS⟩ := comparable_neck_nested_signed_attachments
    (fun n ↦ hr (κ n)) (fun n ↦ ht (κ n)) (fun n ↦ hd (κ n))
    hNZ (hOldPoint.comp hT) hA hR (hInner.comp hT) (hDepth.comp hT)
  exact ⟨κ,w.1/(w.2 : ℂ),w.2,hκ,hW,hR,hP,hS,hOutP,hOutS⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.comparable_neck_nested_signed_attachments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.comparable_neck_nested_signed_attachments

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.comparable_neck_centered_inner_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.comparable_neck_centered_inner_coordinate

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.comparable_neck_signed_insertion_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.comparable_neck_signed_insertion_refinement
