module

public import JainFirst.Floer.V4.PairExistence.ChordStripWindowJets
import all JainFirst.Floer.V4.PairExistence.ChordStripWindowJets

/-!
# Fixed windows up to the sides of a closed strip

The horizontal affine shift of any point in the window is bounded by one.
Consequently the exponential scale measured at the window center is uniform
across its whole image, for either end of the strip.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace JainFirst.Floer.V4

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "H" => boundaryHalfPlane
local notation "F" out => ite (out = true) (atBot : Filter ℝ) atTop
/-- The closed length ray at the selected end. -/
@[expose] def stripEndRay (out : Bool) (r : ℝ) : Set ℝ := if out then Iic (-r) else Ici r

private theorem tail_eventually_exists (out : Bool) {p : ℝ → Prop} (h : ∀ᶠ s in F out, p s) :
    ∃ r ≥ (0 : ℝ), ∀ s ∈ stripEndRay out r, p s := by
  cases out
  · obtain ⟨a, ha⟩ := eventually_atTop.1 h
    exact ⟨max 0 a, le_max_left _ _, fun s hs ↦ ha s ((le_max_right _ _).trans hs)⟩
  · obtain ⟨a, ha⟩ := eventually_atBot.1 h
    refine ⟨max 0 (-a), le_max_left _ _, fun s hs ↦ ha s (hs.trans ?_)⟩
    simpa only [neg_neg] using neg_le_neg (le_max_right 0 (-a))

private theorem chordStripWindow_fst_dist_le (reverse : Bool) (s c : ℝ) {z : ℂ}
    (hz : |z.re| ≤ 1) : |(chordStripWindow reverse (s, c) z).1 - s| ≤ 1 := by
  cases reverse <;>
    simpa [chordStripWindow_apply, Prod.fst_add] using hz

/-- On any fixed reflected or interior window, quantitative `C¹` decay gives
all within jets with the same rate along every vertical line in its covered region. -/
theorem exists_stripEnd_window_jets {Ω : Opens ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ (Ω : Set ℂ) ∩ H) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hwidth : ∀ z ∈ Ω, |z.re| ≤ 1) (reverse : Bool) (c : ℝ)
    (hshape : ∀ s : ℝ, (Ω : Set ℂ) ∩ H = (Ω : Set ℂ) ∩ chordStripWindow reverse (s, c) ⁻¹' S)
    {times : Set ℝ} (hcover : ∀ t ∈ times, ∃ z ∈ K, chordStripWindow reverse (0, c) z = (0, t))
    {R : V ≃ₗᵢ[ℝ] V} (hR : Involutive R)
    {J : V → V →L[ℝ] V} (hJ : ContDiff ℝ ∞ J)
    {f : ℝ × ℝ → V} (out : Bool) {r : ℝ}
    (hf : ContDiffOn ℝ ∞ f ((stripEndRay out r) ×ˢ T))
    (hcr : ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
      fderivWithin ℝ f S (s, t) (1, 0) + J (f (s, t)) (fderivWithin ℝ f S (s, t) (0, 1)) = 0)
    (hJsq : ∀ᶠ s : ℝ in F out, ∀ t ∈ T, let B := J (f (s, t)); B * B = -1)
    (hreal : ∀ᶠ s : ℝ in F out, ∀ y : ℝ, (y : ℂ) ∈ Ω →
      R (f (s, c)) = f (s, c) ∧ ∀ w, R (J (f (s, c)) w) = -J (f (s, c)) (R w))
    {rate C : ℝ} (hrate : 0 < rate) (hC : 0 ≤ C)
    (hdec : ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
      ‖f (s, t)‖ + ‖fderivWithin ℝ f S (s, t)‖ ≤ C * Real.exp (-rate * |s|))
    (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℝ in F out, ∀ t ∈ times,
      ‖iteratedFDerivWithin ℝ k f S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  obtain ⟨a, ha, hstart⟩ := tail_eventually_exists out
    (((hcr.and hJsq).and hreal).and hdec)
  let b := max r a + 2
  let ι := stripEndRay out b
  let p (s : ι) : ℝ × ℝ := (s.val, c)
  let scale (s : ι) := Real.exp (-rate * |s.val|)
  let Q := (stripEndRay out r) ×ˢ T
  let U := (Ω : Set ℂ) ∩ H
  let q (s : ι) := chordStripWindow reverse (p s)
  have htail (s : ι) {z : ℂ} (hz : z ∈ U) :
      (q s z).1 ∈ stripEndRay out a ∧ stripEndRay out r ∈ 𝓝 (q s z).1 ∧ q s z ∈ S := by
    have hd := abs_le.1 (chordStripWindow_fst_dist_le reverse (s : ℝ) c (hwidth z hz.1))
    have hs := s.property
    have hz' : q s z ∈ S := ((hshape s) ▸ (show z ∈ (Ω : Set ℂ) ∩ H from hz)).2
    have hr : r + 1 < b := by dsimp [b]; linarith [le_max_left r a]
    have hab : a + 1 < b := by dsimp [b]; linarith [le_max_right r a]
    cases out
    · change b ≤ (s : ℝ) at hs
      refine ⟨?_, Ici_mem_nhds ?_, hz'⟩
      · change a ≤ (q s z).1
        linarith [hd.1]
      · linarith [hd.1]
    · change (s : ℝ) ≤ -b at hs
      refine ⟨?_, Iic_mem_nhds ?_, hz'⟩
      · change (q s z).1 ≤ -a
        linarith [hd.2]
      · linarith [hd.2]
  have hloc (s : ι) (z : ℂ) (hz : z ∈ U) : Q ∈ 𝓝[S] (q s z) := by
    have hA : Prod.fst ⁻¹' (stripEndRay out r) ∈ 𝓝 (q s z) :=
      continuous_fst.continuousAt.preimage_mem_nhds (htail s hz).2.1
    have he : Q = S ∩ Prod.fst ⁻¹' (stripEndRay out r) := by
      ext w
      exact ⟨fun hw ↦ ⟨⟨mem_univ _, hw.2⟩, hw.1⟩, fun hw ↦ ⟨hw.2, hw.1.2⟩⟩
    rw [he]
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hA)
  have hmap (s : ι) : MapsTo (q s) U Q := fun _ hz ↦
    ⟨mem_of_mem_nhds (htail s hz).2.1, (htail s hz).2.2.2⟩
  have hnear (s : ι) (z : ℂ) (hz : z ∈ U) := hstart _ (htail s hz).1
  have hJ' (s : ι) (z : ℝ) (hz : (z : ℂ) ∈ Ω) :
      R (f (q s z)) = f (q s z) ∧ ∀ w, R (J (f (q s z)) w) = -J (f (q s z)) (R w) := by
    have hz' : (z : ℂ) ∈ U := ⟨hz, by simp [boundaryHalfPlane]⟩
    have hy := (hnear s z hz').1.2 z hz
    have hcoord : (q s z).2 = c := by cases reverse <;> simp [q, p, chordStripWindow_apply]
    simpa only [← hcoord, Prod.mk.eta] using hy
  have hscale (s : ι) (z : ℂ) (hz : z ∈ U) :
      Real.exp (-rate * |(q s z).1|) ≤ Real.exp rate * scale s := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hdist := chordStripWindow_fst_dist_le reverse (s : ℝ) c (hwidth z hz.1)
    have h := abs_add_le (q s z).1 ((s : ℝ) - (q s z).1)
    rw [show (q s z).1 + ((s : ℝ) - (q s z).1) = s from by ring, abs_sub_comm] at h
    have hdq : |(q s z).1 - (s : ℝ)| ≤ 1 := hdist
    have hs := h.trans (show |(q s z).1| + |(q s z).1 - (s : ℝ)| ≤ |(q s z).1| + 1 from by gcongr)
    change -rate * |(q s z).1| ≤ rate + -rate * |(s : ℝ)|
    nlinarith [mul_le_mul_of_nonneg_left hs hrate.le]
  obtain ⟨B, hB, hjet⟩ := exists_scaled_stripWindow_jets hR hΩ reverse p
    (fun s ↦ hshape s) (J := fun p : ℂ × V ↦ J p.2) (hJ.comp contDiff_snd)
    (a := scale) (fun _ ↦ Real.exp_pos _) (fun _ ↦ Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hrate.le) (abs_nonneg _)))
    hf hmap hloc
    (fun s z hz ↦ (hnear s z hz).1.1.1 _ (htail s hz).2.2.2)
    (fun s z hz ↦ (hnear s z hz).1.1.2 _ (htail s hz).2.2.2)
    (fun s z hz ↦ (hJ' s z hz).1) (fun s z hz ↦ (hJ' s z hz).2)
    (C := C * Real.exp rate) (mul_nonneg hC (Real.exp_pos _).le)
    (fun s z hz ↦ by
      have h := (hnear s z hz).2 _ (htail s hz).2.2.2
      have hh := h.trans (mul_le_mul_of_nonneg_left (hscale s z hz) hC)
      rw [← mul_assoc] at hh
      exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hh, (le_add_of_nonneg_left (norm_nonneg _)).trans hh⟩)
    hK hKU k
  have hcenters : ∀ᶠ s : ℝ in F out, s ∈ ι := by
    cases out
    · exact eventually_ge_atTop b
    · exact eventually_le_atBot (-b)
  refine ⟨B, hB, hcenters.mono fun s hs t ht ↦ ?_⟩
  obtain ⟨z, hz, he⟩ := hcover t ht
  have hpoint : q (⟨s, hs⟩ : ι) z = (s, t) := by
    rw [chordStripWindow_apply] at he
    cases reverse <;> simp [q, p, chordStripWindow_apply] at he ⊢ <;> tauto
  simpa only [q, hpoint, scale] using hjet (⟨s, hs⟩ : ι) z hz

end JainFirst.Floer.V4
