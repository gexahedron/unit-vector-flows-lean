module

public import JainFirst.StableExtraction2Rescaling
import Mathlib.Analysis.Complex.Basic

/-!
# Hofer rescaling on the closed strip

The closed-source Hofer lemma applies to the strip without extending a within derivative
across its sides. At a shrinking scale there are three alternatives: both sides escape,
the lower side stays at finite distance, or the upper side stays at finite distance.
The two sides cannot both stay at finite distance because their original separation is one.

Affine holomorphic coordinates at either side exhaust the upper half-plane; coordinates
centred at an interior rescaling point exhaust the plane when both sides escape. These are
source geometry statements. Extraction of a limiting map, its equation, and conservation of
energy are separate obligations.
-/

public noncomputable section

open Complex Filter Function Metric Set
open scoped Topology

namespace JainFirst.StripCompactness

/-- The strip of height one in complex coordinates, including both boundary lines. -/
def complexStrip : Set ℂ := {z | z.im ∈ Icc (0 : ℝ) 1}

/-- The closed strip is a complete source for Hofer's lemma. -/
theorem isClosed_complexStrip : IsClosed complexStrip :=
  isClosed_Icc.preimage continuous_im

/-- Hofer normalization at any finite concentration point of the closed strip. -/
theorem exists_normalized_strip_scales
    {ϕ : ℕ → ℂ → ℝ} (hϕ : ∀ n, ContinuousOn (ϕ n) complexStrip)
    (hϕ₀ : ∀ n z, z ∈ complexStrip → 0 ≤ ϕ n z)
    {z : ℕ → ℂ} {z₀ : ℂ} (hz : ∀ n, z n ∈ complexStrip)
    (hz₀ : z₀ ∈ complexStrip) (hlim : Tendsto z atTop (𝓝 z₀))
    (hblow : Tendsto (fun n ↦ ϕ n (z n)) atTop atTop) :
    ∃ (c : ℕ → ℂ) (ε R : ℕ → ℝ),
      (∀ n, c n ∈ complexStrip) ∧ (∀ n, 0 < ε n) ∧
      Tendsto c atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto R atTop atTop ∧ Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ε n * ϕ n (c n) = 1 ∧
        ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n → ε n * ϕ n y ≤ 2 :=
  StableExtraction.exists_normalized_scales_on_closedSource isClosed_complexStrip
    hϕ hϕ₀ hz hz₀ hlim hblow

private theorem not_both_distances_finite {c : ℕ → ℂ} {ε : ℕ → ℝ} {b t : ℝ}
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop (𝓝 b))
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop (𝓝 t)) : False := by
  have h := (hb.add ht).mul hε₀
  have heq (n : ℕ) : ((c n).im / ε n + (1 - (c n).im) / ε n) * ε n = 1 := by
    field_simp [(hε n).ne']
    ring
  simp only [heq, mul_zero] at h
  have : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  exact one_ne_zero this

/-- Every shrinking strip rescaling has a subsequence in exactly one of the three source
geometries. A finite lower distance forces the upper distance to infinity, and conversely. -/
theorem exists_strip_rescaling_trichotomy {c : ℕ → ℂ} {ε : ℕ → ℝ}
    (hc : ∀ n, c n ∈ complexStrip) (hε : ∀ n, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((Tendsto (fun n ↦ (c (σ n)).im / ε (σ n)) atTop atTop ∧
        Tendsto (fun n ↦ (1 - (c (σ n)).im) / ε (σ n)) atTop atTop) ∨
      (∃ b ≥ 0, Tendsto (fun n ↦ (c (σ n)).im / ε (σ n)) atTop (𝓝 b) ∧
        Tendsto (fun n ↦ (1 - (c (σ n)).im) / ε (σ n)) atTop atTop) ∨
      (∃ t ≥ 0, Tendsto (fun n ↦ (1 - (c (σ n)).im) / ε (σ n)) atTop (𝓝 t) ∧
        Tendsto (fun n ↦ (c (σ n)).im / ε (σ n)) atTop atTop)) := by
  obtain ⟨σ, hσ, hb⟩ := StableExtraction.exists_subseq_finite_or_infinite
    (fun n ↦ div_nonneg (hc n).1 (hε n).le)
  obtain ⟨τ, hτ, ht⟩ := StableExtraction.exists_subseq_finite_or_infinite
    (fun n ↦ div_nonneg (sub_nonneg.2 (hc (σ n)).2) (hε (σ n)).le)
  refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
  rcases hb with ⟨b, hb₀, hb⟩ | hb
  · rcases ht with ⟨t, _, ht⟩ | ht
    · exact (not_both_distances_finite (fun n ↦ hε (σ (τ n)))
        (hε₀.comp (hσ.comp hτ).tendsto_atTop) (hb.comp hτ.tendsto_atTop) ht).elim
    · exact Or.inr (Or.inl ⟨b, hb₀, hb.comp hτ.tendsto_atTop, ht⟩)
  · rcases ht with ⟨t, ht₀, ht⟩ | ht
    · exact Or.inr (Or.inr ⟨t, ht₀, ht, hb.comp hτ.tendsto_atTop⟩)
    · exact Or.inl ⟨hb.comp hτ.tendsto_atTop, ht⟩

/-- Finite rescaled distance to the lower side identifies the limiting boundary line. -/
theorem im_eq_zero_of_finite_lower_distance {c : ℕ → ℂ} {z₀ : ℂ}
    {ε : ℕ → ℝ} {b : ℝ} (hc : Tendsto c atTop (𝓝 z₀))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop (𝓝 b)) : z₀.im = 0 := by
  have h : Tendsto (fun n ↦ (c n).im) atTop (𝓝 0) := by
    simpa only [div_mul_cancel₀ _ (hε _).ne', mul_zero] using hb.mul hε₀
  exact tendsto_nhds_unique (continuous_im.tendsto z₀ |>.comp hc) h

/-- Finite rescaled distance to the upper side identifies the limiting boundary line. -/
theorem im_eq_one_of_finite_upper_distance {c : ℕ → ℂ} {z₀ : ℂ}
    {ε : ℕ → ℝ} {t : ℝ} (hc : Tendsto c atTop (𝓝 z₀))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop (𝓝 t)) : z₀.im = 1 := by
  have h : Tendsto (fun n ↦ 1 - (c n).im) atTop (𝓝 0) := by
    simpa only [div_mul_cancel₀ _ (hε _).ne', mul_zero] using ht.mul hε₀
  have heq := tendsto_nhds_unique
    ((continuous_im.tendsto z₀ |>.comp hc).const_sub 1) h
  linarith

/-- An interior concentration point forces both sides to escape at the blow-up scale. -/
theorem exists_interior_strip_rescaling {c : ℕ → ℂ} {z₀ : ℂ} {ε : ℕ → ℝ}
    (hc : ∀ n, c n ∈ complexStrip) (hz₀ : z₀.im ∈ Ioo (0 : ℝ) 1)
    (hlim : Tendsto c atTop (𝓝 z₀)) (hε : ∀ n, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n ↦ (c (σ n)).im / ε (σ n)) atTop atTop ∧
      Tendsto (fun n ↦ (1 - (c (σ n)).im) / ε (σ n)) atTop atTop := by
  obtain ⟨σ, hσ, hp | hb | ht⟩ := exists_strip_rescaling_trichotomy hc hε hε₀
  · exact ⟨σ, hσ, hp⟩
  · obtain ⟨b, _, hb, _⟩ := hb
    have := im_eq_zero_of_finite_lower_distance (hlim.comp hσ.tendsto_atTop)
      (fun n ↦ hε (σ n)) (hε₀.comp hσ.tendsto_atTop) hb
    linarith [hz₀.1]
  · obtain ⟨t, _, ht, _⟩ := ht
    have := im_eq_one_of_finite_upper_distance (hlim.comp hσ.tendsto_atTop)
      (fun n ↦ hε (σ n)) (hε₀.comp hσ.tendsto_atTop) ht
    linarith [hz₀.2]

/-- In the plane branch, each fixed rescaled ball eventually lies in the original strip. -/
theorem eventually_mapsTo_plane_rescaling {c : ℕ → ℂ} {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n)
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop) (R : ℝ) :
    ∀ᶠ n in atTop, MapsTo (fun w ↦ c n + ε n • w)
      (closedBall (0 : ℂ) R) complexStrip := by
  filter_upwards [hb.eventually_ge_atTop R, ht.eventually_ge_atTop R] with n hbn htn w hw
  have hbw : ε n * R ≤ (c n).im := by
    simpa only [mul_comm] using (le_div_iff₀ (hε n)).1 hbn
  have htw : ε n * R ≤ 1 - (c n).im := by
    simpa only [mul_comm] using (le_div_iff₀ (hε n)).1 htn
  have hwR : ‖w‖ ≤ R := mem_closedBall_zero_iff.1 hw
  have him := abs_le.mp (abs_im_le_norm w |>.trans hwR)
  have hmul := mul_le_mul_of_nonneg_left him.1 (hε n).le
  have hmul' := mul_le_mul_of_nonneg_left him.2 (hε n).le
  change 0 ≤ (c n + ε n • w).im ∧ (c n + ε n • w).im ≤ 1
  simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  constructor <;> nlinarith

/-- Holomorphic coordinates from the upper half-plane at the lower boundary. -/
def lowerRescale (s ε : ℝ) (w : ℂ) : ℂ := (s : ℂ) + ε • w

/-- Holomorphic coordinates at the upper boundary rotate the half-plane by pi. -/
def upperRescale (s ε : ℝ) (w : ℂ) : ℂ := (s : ℂ) + I - ε • w

/-- Every bounded half-plane region is eventually carried into the strip at its lower side. -/
theorem eventually_mapsTo_lower_rescaling {s ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0)) (R : ℝ) :
    ∀ᶠ n in atTop, MapsTo (lowerRescale (s n) (ε n))
      ({w : ℂ | 0 ≤ w.im} ∩ closedBall (0 : ℂ) R) complexStrip := by
  have hsmall : ∀ᶠ n in atTop, ε n * R < 1 :=
    (hε₀.mul_const R).eventually (gt_mem_nhds (by simp))
  filter_upwards [hsmall] with n hn w hw
  have hwR : w.im ≤ R :=
    (le_abs_self w.im).trans (abs_im_le_norm w |>.trans (mem_closedBall_zero_iff.1 hw.2))
  change 0 ≤ (lowerRescale (s n) (ε n) w).im ∧ _ ≤ 1
  simp only [lowerRescale, add_im, ofReal_im, zero_add, real_smul, mul_im, ofReal_re,
    zero_mul, add_zero]
  exact ⟨mul_nonneg (hε n).le hw.1,
    (mul_le_mul_of_nonneg_left hwR (hε n).le).trans hn.le⟩

/-- Every bounded half-plane region is eventually carried into the strip at its upper side. -/
theorem eventually_mapsTo_upper_rescaling {s ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0)) (R : ℝ) :
    ∀ᶠ n in atTop, MapsTo (upperRescale (s n) (ε n))
      ({w : ℂ | 0 ≤ w.im} ∩ closedBall (0 : ℂ) R) complexStrip := by
  have hsmall : ∀ᶠ n in atTop, ε n * R < 1 :=
    (hε₀.mul_const R).eventually (gt_mem_nhds (by simp))
  filter_upwards [hsmall] with n hn w hw
  have hwR : w.im ≤ R :=
    (le_abs_self w.im).trans (abs_im_le_norm w |>.trans (mem_closedBall_zero_iff.1 hw.2))
  have hnonneg := mul_nonneg (hε n).le hw.1
  have hle := (mul_le_mul_of_nonneg_left hwR (hε n).le).trans hn.le
  change 0 ≤ (upperRescale (s n) (ε n) w).im ∧ _ ≤ 1
  simp only [upperRescale, sub_im, add_im, ofReal_im, I_im, zero_add, real_smul,
    mul_im, ofReal_re, zero_mul, add_zero]
  constructor <;> linarith

/-- Strip time freezes at the concentration time under affine rescaling. This is the
parameter limit needed to identify the almost complex structure of an interior bubble. -/
theorem tendsto_rescaled_time {c : ℕ → ℂ} {ε : ℕ → ℝ} {t : ℝ}
    (hc : Tendsto (fun n ↦ (c n).im) atTop (𝓝 t))
    (hε : Tendsto ε atTop (𝓝 0)) (w : ℂ) :
    Tendsto (fun n ↦ (c n + ε n • w).im) atTop (𝓝 t) := by
  simpa using hc.add (hε.mul_const w.im)

end JainFirst.StripCompactness
