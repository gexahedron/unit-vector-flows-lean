module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckWindowsNative
public import JainFirst.StableExtraction2Rescaling

/-! At comparable ancestor scales there really is a finite attaching
coordinate, with its exact distance from the old attachment. If the
ancestor is smaller than the annular neck distance, the new chart is
distant from it as well. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open StableExtraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

/-- When the neck distance is bounded in ancestor units, extract the
actual finite attaching coordinate of the seed and normalized chart.
Distance from the previous attachment is exactly the limiting neck
distance in ancestor units, including the coalescing zero case. -/
theorem neck_child_comparable_ancestor_attachment
    {a b x c : ℕ → ℂ} {r ε : ℕ → ℝ}
    (hr : ∀ n, r n ≠ 0) (hd : ∀ n, 0 < dist (x n) (b n)) {p : ℂ} {L : ℝ}
    (hAncestor : Tendsto (fun n ↦ (b n-a n)/(r n : ℂ)) atTop (𝓝 p))
    (hc : Tendsto (fun n ↦ dist (c n) (x n) / dist (x n) (b n)) atTop (𝓝 0))
    (hDepth : Tendsto (fun n ↦ dist (x n) (b n) / |r n|) atTop (𝓝 L))
    (hNew : Tendsto (fun n ↦ |ε n| / dist (x n) (b n)) atTop (𝓝 0)) :
    ∃ (τ : ℕ → ℕ) (q : ℂ), StrictMono τ ∧ dist q p = L ∧
      Tendsto (fun n ↦ (x (τ n)-a (τ n))/(r (τ n) : ℂ)) atTop (𝓝 q) ∧
      Tendsto (fun n ↦ (c (τ n)-a (τ n))/(r (τ n) : ℂ)) atTop (𝓝 q) ∧
      Tendsto (fun n ↦ ε (τ n)/r (τ n)) atTop (𝓝 0) := by
  let v (n : ℕ) := (x n-b n)/(r n : ℂ)
  have hv : Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 L) := hDepth.congr fun n ↦ by
    dsimp [v]
    rw [norm_div,norm_real,Real.norm_eq_abs,dist_eq_norm]
  have hV : ∀ᶠ n in atTop, v n ∈ closedBall 0 (L+1) :=
    (hv.eventually (gt_mem_nhds (lt_add_one L))).mono fun n hn ↦
      mem_closedBall_zero_iff.2 hn.le
  obtain ⟨w,_,τ,hτ,hw⟩ := (isCompact_closedBall (0 : ℂ) (L+1)).tendsto_subseq' hV.frequently
  have hNorm : ‖w‖ = L := tendsto_nhds_unique hw.norm (hv.comp hτ.tendsto_atTop)
  let q := w+p
  have hx : Tendsto (fun n ↦ (x (τ n)-a (τ n))/(r (τ n) : ℂ)) atTop (𝓝 q) := by
    refine (hw.add (hAncestor.comp hτ.tendsto_atTop)).congr fun n ↦ ?_
    change ((x (τ n)-b (τ n))/(r (τ n) : ℂ)) + ((b (τ n)-a (τ n))/(r (τ n) : ℂ)) = _
    rw [← add_div]
    congr 1
    ring
  have hcx : Tendsto (fun n ↦ (c n-x n)/(r n : ℂ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have h := hc.mul hDepth
    rw [zero_mul] at h
    refine h.congr fun n ↦ ?_
    rw [norm_div,norm_real,Real.norm_eq_abs,← dist_eq_norm]
    field_simp [(hd n).ne',abs_ne_zero.2 (hr n)]
  refine ⟨τ,q,hτ,by rw [dist_eq_norm,show q-p = w by simp [q],hNorm],hx,?_,?_⟩
  · have h := (hcx.comp hτ.tendsto_atTop).add hx
    rw [zero_add] at h
    refine h.congr fun n ↦ ?_
    change ((c (τ n)-x (τ n))/(r (τ n) : ℂ)) + ((x (τ n)-a (τ n))/(r (τ n) : ℂ)) = _
    rw [← add_div]
    congr 1
    ring
  · have hrel : Tendsto (fun n ↦ ε n/r n) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.2
      have h := hNew.mul hDepth
      rw [zero_mul] at h
      refine h.congr fun n ↦ ?_
      rw [Real.norm_eq_abs,abs_div]
      field_simp [(hd n).ne',abs_ne_zero.2 (hr n)]
    exact hrel.comp hτ.tendsto_atTop

/-- Genuine ancestor incidence after one common strict refinement: a
finite attachment in the ancestor (at the old point exactly when the
neck lies at smaller scale), or actual physical separation at the
larger width. Neither continuation source track is changed. -/
theorem neck_child_ancestor_incidence_refinement
    {a b x c : ℕ → ℂ} {r ε : ℕ → ℝ}
    (hr : ∀ n, r n ≠ 0) (hε : ∀ n, ε n ≠ 0) (hd : ∀ n, 0 < dist (x n) (b n)) {p : ℂ}
    (hAncestor : Tendsto (fun n ↦ (b n-a n)/(r n : ℂ)) atTop (𝓝 p))
    (hc : Tendsto (fun n ↦ dist (c n) (x n) / dist (x n) (b n)) atTop (𝓝 0))
    (hNew : Tendsto (fun n ↦ |ε n| / dist (x n) (b n)) atTop (𝓝 0)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ((∃ q : ℂ, Tendsto (fun n ↦ dist (x (τ n)) (b (τ n)) / |r (τ n)|) atTop (𝓝 (dist q p)) ∧
        Tendsto (fun n ↦ (x (τ n)-a (τ n))/(r (τ n) : ℂ)) atTop (𝓝 q) ∧
        Tendsto (fun n ↦ (c (τ n)-a (τ n))/(r (τ n) : ℂ)) atTop (𝓝 q) ∧
        Tendsto (fun n ↦ ε (τ n)/r (τ n)) atTop (𝓝 0)) ∨
      Tendsto (fun n ↦ dist (c (τ n)) (a (τ n)) / max |r (τ n)| |ε (τ n)|) atTop atTop) := by
  obtain ⟨κ,hκ,hD | hD⟩ := exists_subseq_finite_or_infinite
    (a := fun n ↦ dist (x n) (b n) / |r n|) (fun _ ↦ div_nonneg dist_nonneg (abs_nonneg _))
  · obtain ⟨L,_,hL⟩ := hD
    have hT := hκ.tendsto_atTop
    obtain ⟨υ,q,hυ,hq,hx,hc',hs⟩ :=
      neck_child_comparable_ancestor_attachment (fun n ↦ hr (κ n)) (fun n ↦ hd (κ n))
        (hAncestor.comp hT) (hc.comp hT) hL (hNew.comp hT)
    refine ⟨κ ∘ υ,hκ.comp hυ,Or.inl ⟨q,?_,hx,hc',hs⟩⟩
    rw [hq]
    exact hL.comp hυ.tendsto_atTop
  · have hOut : Tendsto (fun n ↦ |r (κ n)| / dist (x (κ n)) (b (κ n))) atTop (𝓝 0) := by
      refine (tendsto_inv_atTop_zero.comp hD).congr fun n ↦ ?_
      simp only [Function.comp_apply,inv_div]
    exact ⟨κ,hκ,Or.inr (neck_child_separated_from_finite_ancestor (fun n ↦ hr (κ n))
      (fun n ↦ hε (κ n)) (fun n ↦ hd (κ n)) (hAncestor.comp hκ.tendsto_atTop)
      (hc.comp hκ.tendsto_atTop) hOut (hNew.comp hκ.tendsto_atTop))⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.neck_child_comparable_ancestor_attachment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.neck_child_comparable_ancestor_attachment

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.neck_child_ancestor_incidence_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.neck_child_ancestor_incidence_refinement
