module

public import JainFirst.Floer.V4.PairExistence.ChordStripWindowJets

/-!
# Three affine windows across the closed strip

The lower and upper windows meet their corresponding real traces. The interior
window has a reflected copy below the real axis, which keeps the half-plane
bootstrap applicable while avoiding the real boundary.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti TopologicalSpace
open scoped ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

namespace JainFirst.Floer.V4

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "H" => boundaryHalfPlane

/-- The time interval controlled by each of the three windows. -/
@[expose] def chordWindowTimes : Option Bool → Set ℝ
  | none => Icc (1 / 4) (3 / 4)
  | some false => Icc 0 (1 / 4)
  | some true => Icc (3 / 4) 1

/-- The fixed vertical origin is the upper side only for the reversed window. -/
@[expose] def chordWindowBase (kind : Option Bool) : ℝ := if kind.getD false then 1 else 0

/-- The three windows together cover both sides and the interior. -/
theorem chordWindowTimes_cover (t : ℝ) (ht : t ∈ T) : ∃ kind, t ∈ chordWindowTimes kind := by
  by_cases h₀ : t ≤ 1 / 4
  · exact ⟨some false, ht.1, h₀⟩
  by_cases h₁ : 3 / 4 ≤ t
  · exact ⟨some true, h₁, ht.2⟩
  exact ⟨none, (lt_of_not_ge h₀).le, (lt_of_not_ge h₁).le⟩

/-- The compact vertical window is contained in the exact affine preimage
of the strip. The middle window has no points on the real trace. -/
theorem exists_chordStripWindow_geometry (kind : Option Bool) :
    ∃ (Ω : Opens ℂ) (K : Set ℂ),
      IsCompact K ∧ K ⊆ (Ω : Set ℂ) ∩ H ∧ MapsTo (starRingEnd ℂ) Ω Ω ∧
      (∀ z ∈ Ω, |z.re| ≤ 1) ∧
      (∀ s : ℝ, (Ω : Set ℂ) ∩ H = (Ω : Set ℂ) ∩
        chordStripWindow (kind.getD false) (s, chordWindowBase kind) ⁻¹' S) ∧
      (∀ t ∈ chordWindowTimes kind, ∃ z ∈ K,
        chordStripWindow (kind.getD false) (0, chordWindowBase kind) z = (0, t)) ∧
      (∀ y : ℝ, (y : ℂ) ∈ Ω → kind ≠ none) := by
  let J : Set ℝ := if kind = none then Ioo (1 / 8) (7 / 8) else Iio (1 / 2)
  let Ω : Opens ℂ := ⟨{z | |z.re| < 1 ∧ |z.im| ∈ J},
    (isOpen_lt continuous_re.abs continuous_const).inter
      ((show IsOpen J from by dsimp [J]; split <;> first | exact isOpen_Ioo | exact isOpen_Iio).preimage continuous_im.abs)⟩
  let K₀ : Set ℝ := if kind = none then Icc (1 / 4) (3 / 4) else Icc 0 (1 / 4)
  let g (t : ℝ) : ℂ := (t : ℂ) * I
  let K := g '' K₀
  have hK : IsCompact K :=
    (show IsCompact K₀ from by dsimp only [K₀]; split <;> exact isCompact_Icc).image
      (Complex.continuous_ofReal.mul continuous_const)
  have hxy (t : ℝ) : (g t).re = 0 ∧ (g t).im = t := by
    simp [g, Complex.mul_re, Complex.mul_im]
  refine ⟨Ω, K, hK, ?_, ?_, fun z hz ↦ hz.1.le, ?_, ?_, ?_⟩
  · rintro z ⟨t, ht, rfl⟩
    have h0 : 0 ≤ t := by
      dsimp only [K₀] at ht
      split at ht
      · exact (by norm_num : (0 : ℝ) ≤ 1 / 4).trans ht.1
      · exact ht.1
    refine ⟨?_, ?_⟩
    · change |(g t).re| < 1 ∧ |(g t).im| ∈ J
      rw [(hxy t).1, (hxy t).2, abs_of_nonneg h0]
      by_cases hkind : kind = none
      · have ht' : t ∈ Icc (1 / 4 : ℝ) (3 / 4) := by simpa [K₀, hkind] using ht
        change |(0 : ℝ)| < 1 ∧ t ∈ J
        rw [show J = _ from ite_eq_left hkind]
        exact ⟨by norm_num, by constructor <;> linarith [ht'.1, ht'.2]⟩
      · have ht' : t ∈ Icc (0 : ℝ) (1 / 4) := by simpa [K₀, hkind] using ht
        change |(0 : ℝ)| < 1 ∧ t ∈ J
        rw [show J = _ from ite_eq_right hkind]
        exact ⟨by norm_num, ht'.2.trans_lt (by norm_num)⟩
    · change 0 ≤ (g t).im
      simpa only [(hxy t).2] using h0
  · intro z hz
    change |(starRingEnd ℂ z).re| < 1 ∧ |(starRingEnd ℂ z).im| ∈ J
    change |z.re| < 1 ∧ |z.im| ∈ J at hz
    simpa only [conj_re, conj_im, abs_neg] using hz
  · intro s
    ext z
    refine and_congr_right fun hz ↦ ?_
    have hi : |z.im| < 1 := by
      have h : |z.im| ∈ J := hz.2
      dsimp only [J] at h
      split at h
      · exact h.2.trans (by norm_num)
      · exact h.trans (by norm_num)
    change 0 ≤ z.im ↔ chordStripWindow (kind.getD false) (s, chordWindowBase kind) z ∈ S
    rw [chordStripWindow_apply]
    have hlow (a : ℝ) : 0 ≤ z.im ↔ (a, z.im) ∈ S :=
      ⟨fun hp ↦ ⟨mem_univ _, hp, (le_abs_self _).trans hi.le⟩, fun hp ↦ hp.2.1⟩
    cases kind with
    | none => simpa [chordWindowBase] using hlow (s + z.re)
    | some upper =>
      cases upper
      · simpa [chordWindowBase] using hlow (s + z.re)
      · change 0 ≤ z.im ↔ (s + -z.re, 1 + -z.im) ∈ S
        constructor
        · intro hu
          exact ⟨mem_univ _, by linarith [(le_abs_self z.im).trans hi.le], by linarith⟩
        · intro hu
          linarith [hu.2.2]
  · intro t ht
    cases kind with
    | none =>
      refine ⟨g t, ⟨t, ht, rfl⟩, ?_⟩
      rw [chordStripWindow_apply]
      simp [chordWindowBase, (hxy t).1, (hxy t).2]
    | some upper =>
      cases upper
      · refine ⟨g t, ⟨t, ht, rfl⟩, ?_⟩
        rw [chordStripWindow_apply]
        simp [chordWindowBase, (hxy t).1, (hxy t).2]
      · refine ⟨g (1 - t), ⟨1 - t, ?_, rfl⟩, ?_⟩
        · change 1 - t ∈ Icc (0 : ℝ) (1 / 4)
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
        · rw [chordStripWindow_apply]
          simp [chordWindowBase, (hxy (1 - t)).1, (hxy (1 - t)).2]
  · intro y hy he
    have hh : |(y : ℂ).im| ∈ J := hy.2
    rw [Complex.ofReal_im, abs_zero] at hh
    change 0 ∈ (if kind = none then Ioo (1 / 8 : ℝ) (7 / 8) else Iio (1 / 2)) at hh
    rw [ite_eq_left he] at hh
    linarith [hh.1]

end JainFirst.Floer.V4
