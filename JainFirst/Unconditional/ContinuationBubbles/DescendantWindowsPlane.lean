module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantWindowsBranches

/-! Source branch selection for a normalized native descendant uses the
same original strip. Both choices keep the paid window separate from
the trimmed parent and retain the finite recorded attachment. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open StripCompactness StableExtraction

set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- The actual plane window lies in the original open strip and has
physical support disjoint from the trimmed parent window. -/
theorem descendant_plane_separated_windows
    {a c : ℕ → ℂ} {r ε : ℕ → ℝ} (hr : ∀ n, r n ≠ 0)
    (hε : ∀ n, 0 < ε n) {p : ℂ}
    (hAtt : Tendsto (fun n ↦ (c n-a n)/(r n : ℂ)) atTop (𝓝 p))
    (hRel : Tendsto (fun n ↦ ε n/|r n|) atTop (𝓝 0))
    (hLo : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (hHi : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
    {A : Set ℂ} {δ : ℝ} (hδ : 0 < δ) (hA : Disjoint A (ball p δ)) (L : ℝ) :
    ∀ᶠ n in atTop,
      MapsTo (planeRescale (c n) (ε n)) (closedBall 0 L)
        {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∧
      Disjoint (ContinuationBubbles.affineFootprint (a n) (r n) A)
        (planeRescale (c n) (ε n) '' closedBall 0 L) := by
  have hr' : Tendsto (fun n ↦ ε n/r n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    exact hRel.congr fun n ↦ by rw [Real.norm_eq_abs,abs_div,abs_of_pos (hε n)]
  have hB : Bornology.IsBounded (closedBall (0 : ℂ) L) := isBounded_closedBall
  have hSep := affineFootprint_disjoint_child_eventually hδ hA hB
    (Eventually.of_forall hr) hAtt hr'
  filter_upwards [eventually_planeAffine_maps_openStrip hε hLo hHi L,hSep] with n hS hD
  refine ⟨hS,?_⟩
  have hEq : planeRescale (c n) (ε n) '' closedBall 0 L =
      ContinuationBubbles.affineFootprint (c n) (ε n) (closedBall 0 L) := by
    unfold ContinuationBubbles.affineFootprint
    apply congrArg (fun f : ℂ → ℂ ↦ f '' closedBall 0 L)
    funext z
    rw [planeRescale,Complex.real_smul]
  rwa [hEq]

/-- One strict further refinement picks the source geometry of the
already-normalized child and keeps the relative attachment and relative
smallness. The plane and either signed boundary chart give the exact
original domains and genuinely separate physical windows. -/
theorem descendant_original_window_branch_refinement
    {a c : ℕ → ℂ} {r ε R : ℕ → ℝ} (hr : ∀ n, r n ≠ 0)
    (hc : ∀ n, c n ∈ complexStrip) (hε : ∀ n, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hR : Tendsto R atTop atTop) {p : ℂ}
    (hAtt : Tendsto (fun n ↦ (c n-a n)/(r n : ℂ)) atTop (𝓝 p))
    (hRel : Tendsto (fun n ↦ ε n/|r n|) atTop (𝓝 0)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      Tendsto (fun n ↦ (c (κ n)-a (κ n))/(r (κ n) : ℂ)) atTop (𝓝 p) ∧
      Tendsto (fun n ↦ ε (κ n)/|r (κ n)|) atTop (𝓝 0) ∧
      ((∀ {A : Set ℂ} {δ : ℝ}, 0 < δ → Disjoint A (ball p δ) → ∀ L : ℝ,
        ∀ᶠ n in atTop,
          MapsTo (planeRescale (c (κ n)) (ε (κ n))) (closedBall 0 L)
            {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∧
          Disjoint (ContinuationBubbles.affineFootprint (a (κ n)) (r (κ n)) A)
            (planeRescale (c (κ n)) (ε (κ n)) '' closedBall 0 L)) ∨
      (∃ (upper : Bool) (b : ℝ), 0 ≤ b ∧
        Tendsto (fun n ↦ (if upper then 1-(c (κ n)).im else (c (κ n)).im)/ε (κ n))
          atTop (𝓝 b) ∧
        ∀ {A : Set ℂ} {δ : ℝ}, 0 < δ → Disjoint A (ball p δ) → ∀ L : ℝ,
          ∀ᶠ n in atTop,
            MapsTo (boundaryAffine upper (c (κ n)).re (ε (κ n)))
              (boundaryHalfPlane ∩ closedBall 0 L) complexStrip ∧
            Disjoint (ContinuationBubbles.affineFootprint (a (κ n)) (r (κ n)) A)
              (boundaryAffine upper (c (κ n)).re (ε (κ n)) '' (boundaryHalfPlane ∩ closedBall 0 L)))) := by
  obtain ⟨κ,hκ,hPlane | hLower | hUpper⟩ := exists_strip_rescaling_trichotomy hc hε hε₀
  · have hT := hκ.tendsto_atTop
    refine ⟨κ,hκ,hAtt.comp hT,hRel.comp hT,Or.inl fun hδ hA L ↦ ?_⟩
    exact descendant_plane_separated_windows (fun n ↦ hr (κ n)) (fun n ↦ hε (κ n))
      (hAtt.comp hT) (hRel.comp hT) hPlane.1 hPlane.2 hδ hA L
  · obtain ⟨b,hb,hGap,_⟩ := hLower
    have hT := hκ.tendsto_atTop
    refine ⟨κ,hκ,hAtt.comp hT,hRel.comp hT,Or.inr ⟨false,b,hb,hGap,fun hδ hA L ↦ ?_⟩⟩
    exact descendant_boundary_separated_windows false (fun n ↦ hr (κ n)) (fun n ↦ hc (κ n))
      (fun n ↦ hε (κ n)) (hε₀.comp hT) (hR.comp hT) (hAtt.comp hT) (hRel.comp hT) hGap hδ hA L
  · obtain ⟨b,hb,hGap,_⟩ := hUpper
    have hT := hκ.tendsto_atTop
    refine ⟨κ,hκ,hAtt.comp hT,hRel.comp hT,Or.inr ⟨true,b,hb,hGap,fun hδ hA L ↦ ?_⟩⟩
    exact descendant_boundary_separated_windows true (fun n ↦ hr (κ n)) (fun n ↦ hc (κ n))
      (fun n ↦ hε (κ n)) (hε₀.comp hT) (hR.comp hT) (hAtt.comp hT) (hRel.comp hT) hGap hδ hA L

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.descendant_plane_separated_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.descendant_plane_separated_windows

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.descendant_original_window_branch_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.descendant_original_window_branch_refinement
