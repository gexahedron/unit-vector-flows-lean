module

public import JainFirst.StripEndscEnergy
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Pointwise decay from square-integral bounds in closed strip windows

A uniform Lipschitz bound and an exponentially decaying square integral control
the value at each point, including at the sides. Applied to the derivative
field once its uniform Lipschitz bound is known, this gives gradient decay.
-/

public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped NNReal Topology

namespace JainFirst.Floer.V4

variable {V : Type*} [NormedAddCommGroup V]

local notation "T" => Icc (0 : ℝ) 1

/-- The fourth power of a pointwise norm on the closed transverse interval
is bounded by the square integral in the adjacent unit strip rectangle. -/
theorem stripWindow_norm_pow_four_le_integral_sq
    {f : ℝ × ℝ → V} {s t B : ℝ} {L : ℝ≥0}
    (ht : t ∈ T) (hB : ‖f (s, t)‖ ≤ B)
    (hL : LipschitzOnWith L f (Icc s (s + 1) ×ˢ T))
    (hi : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (Icc s (s + 1) ×ˢ T)) :
    ‖f (s, t)‖ ^ 4 ≤ (16 * (1 + max 0 B + (L : ℝ)) ^ 2) *
      (∫ z in Icc s (s + 1) ×ˢ T, ‖f z‖ ^ 2) := by
  let M := ‖f (s, t)‖
  let P := 1 + max 0 B + (L : ℝ)
  have hP : 0 < P := by dsimp [P]; positivity
  have hLP : (L : ℝ) ≤ P := by dsimp [P]; linarith [le_max_left 0 B]
  have hMP : M ≤ P := (hB.trans (le_max_right 0 B)).trans (by
    dsimp [P]
    linarith [show 0 ≤ (L : ℝ) from L.2])
  let r := M / (2 * P)
  have hr : 0 ≤ r := div_nonneg (norm_nonneg _) (by positivity)
  have hrhalf : r ≤ 1 / 2 := by
    apply (div_le_iff₀ (show 0 < 2 * P by positivity)).2
    linarith only [hMP]
  let b := if t ≤ 1 / 2 then t else t - r
  have hb₀ : 0 ≤ b := by
    dsimp only [b]
    split <;> linarith [ht.1]
  have hb₁ : b + r ≤ 1 := by
    dsimp only [b]
    split <;> linarith [ht.2]
  have hbt : t ∈ Icc b (b + r) := by
    dsimp only [b]
    split <;> constructor <;> linarith
  let Q := Icc s (s + 1) ×ˢ T
  let R := Icc s (s + r) ×ˢ Icc b (b + r)
  have hRQ : R ⊆ Q := by
    intro z hz
    exact ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, ⟨hb₀.trans hz.2.1, hz.2.2.trans hb₁⟩⟩
  have hloc z (hz : z ∈ R) : M / 2 ≤ ‖f z‖ := by
    have hdist : dist z (s, t) ≤ r := by
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
      exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
        ⟨by linarith [hz.2.1, hbt.2], by linarith [hz.2.2, hbt.1]⟩⟩
    have hp : (s, t) ∈ Q := ⟨left_mem_Icc.mpr (by linarith), ht⟩
    have hd' : dist (f z) (f (s, t)) ≤ (L : ℝ) * r :=
      (hL.dist_le_mul z (hRQ hz) (s, t) hp).trans
        (mul_le_mul_of_nonneg_left hdist L.2)
    have hPr : P * r = M / 2 := by
      dsimp only [r]
      field_simp [hP.ne']
    have hLr := (mul_le_mul_of_nonneg_right hLP hr).trans_eq hPr
    have hn : M - ‖f z‖ ≤ dist (f z) (f (s, t)) := by
      rw [dist_eq_norm, norm_sub_rev]
      exact norm_sub_norm_le (f (s, t)) (f z)
    linarith only [hn.trans (hd'.trans hLr)]
  have hRmeas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hRvol : (volume : Measure (ℝ × ℝ)).real R = r ^ 2 := by
    simp only [R, Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, add_sub_cancel_left, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr]
    ring
  have hRconst : (∫ z in R, (M / 2) ^ 2) = M ^ 4 / (16 * P ^ 2) := by
    rw [setIntegral_const, smul_eq_mul, hRvol]
    dsimp only [r]
    field_simp [hP.ne']
    ring
  have hiR : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) R := hi.mono_set hRQ
  have hfin : (volume : Measure (ℝ × ℝ)) R ≠ ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hlo : (∫ z in R, (M / 2) ^ 2) ≤ ∫ z in R, ‖f z‖ ^ 2 :=
    setIntegral_mono_on (integrableOn_const hfin) hiR hRmeas
      (fun z hz ↦ pow_le_pow_left₀ (by positivity) (hloc z hz) 2)
  have hhi : (∫ z in R, ‖f z‖ ^ 2) ≤ ∫ z in Q, ‖f z‖ ^ 2 :=
    setIntegral_mono_set hi (Filter.Eventually.of_forall fun z ↦ sq_nonneg ‖f z‖)
      (Filter.Eventually.of_forall (show R ⊆ Q from hRQ))
  rw [hRconst] at hlo
  change M ^ 4 ≤ (16 * P ^ 2) * (∫ z in Q, ‖f z‖ ^ 2)
  exact ((div_le_iff₀ (by positivity : 0 < 16 * P ^ 2)).1 (hlo.trans hhi)).trans_eq
    (mul_comm _ _)

/-- Exponential local square-integral decay and eventual uniform Lipschitz
bounds give one fourth of the square-integral rate at every point of the strip. -/
theorem stripWindow_eventually_norm_le_exp_of_integral_sq
    {f : ℝ × ℝ → V} {L : ℝ≥0} {B A α : ℝ} (hA : 0 ≤ A)
    (h : ∀ᶠ s : ℝ in atTop,
      (∀ t ∈ T, ‖f (s, t)‖ ≤ B) ∧
      LipschitzOnWith L f (Icc s (s + 1) ×ˢ T) ∧
      IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (Icc s (s + 1) ×ˢ T) ∧
      (∫ z in Icc s (s + 1) ×ˢ T, ‖f z‖ ^ 2) ≤ A * Real.exp (-α * s)) :
    ∃ C > 0, ∀ᶠ s : ℝ in atTop, ∀ t ∈ T,
      ‖f (s, t)‖ ≤ C * Real.exp (-(α / 4) * s) := by
  let D := 16 * (1 + max 0 B + (L : ℝ)) ^ 2
  let C := 1 + D * A
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hDA : 0 ≤ D * A := mul_nonneg hD hA
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hDA' : D * A ≤ C ^ 4 := by
    have h₁ := le_self_pow₀ hC (show (4 : ℕ) ≠ 0 by decide)
    dsimp only [C] at h₁ ⊢
    linarith
  refine ⟨C, lt_of_lt_of_le one_pos hC, ?_⟩
  filter_upwards [h] with s hs t ht
  have hv := (stripWindow_norm_pow_four_le_integral_sq ht (hs.1 t ht) hs.2.1 hs.2.2.1).trans
    (mul_le_mul_of_nonneg_left hs.2.2.2 hD)
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity)
    (show (4 : ℕ) ≠ 0 by decide)).1
  rw [mul_pow, ← Real.exp_nat_mul,
    show ((4 : ℕ) : ℝ) * (-(α / 4) * s) = -α * s from by push_cast; ring]
  calc
    _ ≤ D * (A * Real.exp (-α * s)) := hv
    _ = (D * A) * Real.exp (-α * s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hDA' (Real.exp_nonneg _)

end JainFirst.Floer.V4
