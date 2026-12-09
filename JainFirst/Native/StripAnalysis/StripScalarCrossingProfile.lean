module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! A single smooth scalar crossing, with genuinely constant ends. -/

public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff Topology

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- The smooth step in the scalar trajectory operator. -/
def scalarStripCrossing (a : ℝ) (s : ℝ) : ℝ :=
  a * (1 - 2 * TauCeti.Floer.pregluingCutoff s)

theorem contDiff_scalarStripCrossing (a : ℝ) : ContDiff ℝ ∞ (scalarStripCrossing a) :=
  contDiff_const.mul (contDiff_const.sub (contDiff_const.mul TauCeti.Floer.contDiff_pregluingCutoff))

theorem scalarStripCrossing_left (a : ℝ) {s : ℝ} (hs : s ≤ -1) :
    scalarStripCrossing a s = -a := by
  rw [scalarStripCrossing, TauCeti.Floer.pregluingCutoff_of_le_neg_one hs]
  ring

theorem scalarStripCrossing_right (a : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    scalarStripCrossing a s = a := by
  rw [scalarStripCrossing, TauCeti.Floer.pregluingCutoff_of_one_le hs]
  ring

theorem norm_scalarStripCrossing_le {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    ‖scalarStripCrossing a s‖ ≤ a := by
  rw [scalarStripCrossing, norm_mul, Real.norm_of_nonneg ha, Real.norm_eq_abs]
  have h : |1 - 2 * TauCeti.Floer.pregluingCutoff s| ≤ 1 := abs_le.mpr
    ⟨by linarith [TauCeti.Floer.pregluingCutoff_le_one s],
      by linarith [TauCeti.Floer.pregluingCutoff_nonneg s]⟩
  exact (mul_le_mul_of_nonneg_left h ha).trans_eq (mul_one _)

/-- The same scalar potential as a bounded continuous coefficient. -/
@[expose] def scalarStripCrossingPotential (a : ℝ) (ha : 0 ≤ a) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (scalarStripCrossing a)
    (contDiff_scalarStripCrossing a).continuous a (norm_scalarStripCrossing_le ha)

theorem scalarStripCrossingPotential_apply (a : ℝ) (ha : 0 ≤ a) (s : ℝ) :
    scalarStripCrossingPotential a ha s = scalarStripCrossing a s := rfl

private theorem hasDerivAt_integral_from {f : ℝ → ℝ} (hf : Continuous f) (x s : ℝ) :
    HasDerivAt (fun y ↦ ∫ t in x..y, f t) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem contDiff_integral_from {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    ContDiff ℝ ∞ (fun y ↦ ∫ t in x..y, f t) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun s ↦ (hasDerivAt_integral_from hf.continuous x s).differentiableAt, ?_⟩
  have h : deriv (fun y ↦ ∫ t in x..y, f t) = f :=
    funext fun s ↦ (hasDerivAt_integral_from hf.continuous x s).deriv
  rw [h]
  exact hf

/-- The normalized integrating factor for the native crossing kernel. -/
def scalarStripCrossingPrimitive (a s : ℝ) : ℝ := ∫ t in 0..s, scalarStripCrossing a t

theorem hasDerivAt_scalarStripCrossingPrimitive (a s : ℝ) :
    HasDerivAt (scalarStripCrossingPrimitive a) (scalarStripCrossing a s) s :=
  hasDerivAt_integral_from (contDiff_scalarStripCrossing a).continuous 0 s

theorem scalarStripCrossingPrimitive_right (a : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    scalarStripCrossingPrimitive a s = scalarStripCrossingPrimitive a 1 + (s - 1) * a := by
  have h := (contDiff_scalarStripCrossing a).continuous
  rw [scalarStripCrossingPrimitive, scalarStripCrossingPrimitive,
    ← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 1)
      (h.intervalIntegrable 1 s)]
  congr 1
  rw [show (∫ t in (1 : ℝ)..s, scalarStripCrossing a t) = (∫ _ in (1 : ℝ)..s, a) by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    exact fun _ ht ↦ scalarStripCrossing_right a ht.1]
  simp only [intervalIntegral.integral_const, smul_eq_mul]

theorem scalarStripCrossingPrimitive_left (a : ℝ) {s : ℝ} (hs : s ≤ -1) :
    scalarStripCrossingPrimitive a s = scalarStripCrossingPrimitive a (-1) + (s + 1) * (-a) := by
  have h := (contDiff_scalarStripCrossing a).continuous
  rw [scalarStripCrossingPrimitive, scalarStripCrossingPrimitive,
    ← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 (-1))
      (h.intervalIntegrable (-1) s)]
  congr 1
  rw [show (∫ t in (-1 : ℝ)..s, scalarStripCrossing a t) = (∫ _ in (-1 : ℝ)..s, -a) by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge hs]
    exact fun _ ht ↦ scalarStripCrossing_left a ht.2]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add]

/-- The physical zero-mode solution of the positive crossing. -/
def scalarStripCrossingProfile (a s : ℝ) : ℝ := Real.exp (-scalarStripCrossingPrimitive a s)

theorem contDiff_scalarStripCrossingProfile (a : ℝ) : ContDiff ℝ ∞ (scalarStripCrossingProfile a) :=
  (contDiff_integral_from (contDiff_scalarStripCrossing a) 0).neg.exp

theorem scalarStripCrossingProfile_pos (a s : ℝ) : 0 < scalarStripCrossingProfile a s :=
  Real.exp_pos _

theorem scalarStripCrossingProfile_zero (a : ℝ) : scalarStripCrossingProfile a 0 = 1 := by
  simp [scalarStripCrossingProfile, scalarStripCrossingPrimitive]

theorem hasDerivAt_scalarStripCrossingProfile (a s : ℝ) :
    HasDerivAt (scalarStripCrossingProfile a)
      (-(scalarStripCrossing a s) * scalarStripCrossingProfile a s) s := by
  change HasDerivAt (fun t : ℝ ↦ Real.exp (-scalarStripCrossingPrimitive a t))
    (-(scalarStripCrossing a s) * Real.exp (-scalarStripCrossingPrimitive a s)) s
  simpa only [Pi.neg_apply, mul_comm] using
    (hasDerivAt_scalarStripCrossingPrimitive a s).neg.exp

/-- Both the value and the first ordinary derivative decay at the actual end rate. -/
theorem exists_scalarStripCrossingProfile_exp_decay {a : ℝ} (ha : 0 < a) :
    ∃ C ≥ (0 : ℝ), ∀ s, 1 ≤ |s| →
      ‖scalarStripCrossingProfile a s‖ + ‖deriv (scalarStripCrossingProfile a) s‖ ≤
        C * Real.exp (-(a * |s|)) := by
  let C₀ := Real.exp (a - scalarStripCrossingPrimitive a (-1))
  let C₁ := Real.exp (a - scalarStripCrossingPrimitive a 1)
  let C := max C₀ C₁
  have hC : 0 ≤ C := (Real.exp_pos _).le.trans (le_max_left _ _)
  refine ⟨(1 + a) * C, by positivity, fun s hs ↦ ?_⟩
  have hu : scalarStripCrossingProfile a s ≤ C * Real.exp (-(a * |s|)) := by
    by_cases hz : 0 ≤ s
    · rw [abs_of_nonneg hz] at hs ⊢
      have he : -(scalarStripCrossingPrimitive a 1 + (s - 1) * a) =
          (a - scalarStripCrossingPrimitive a 1) + -(a * s) := by ring
      rw [scalarStripCrossingProfile, scalarStripCrossingPrimitive_right a hs, he, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (le_max_right C₀ C₁) (Real.exp_pos _).le
    · have hneg := lt_of_not_ge hz
      rw [abs_of_neg hneg] at hs ⊢
      have hleft : s ≤ -1 := by linarith
      have he : -(scalarStripCrossingPrimitive a (-1) + (s + 1) * (-a)) =
          (a - scalarStripCrossingPrimitive a (-1)) + -(a * -s) := by ring
      rw [scalarStripCrossingProfile, scalarStripCrossingPrimitive_left a hleft, he, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) (Real.exp_pos _).le
  rw [(hasDerivAt_scalarStripCrossingProfile a s).deriv, norm_mul, norm_neg,
    Real.norm_of_nonneg (scalarStripCrossingProfile_pos a s).le]
  calc
    _ ≤ scalarStripCrossingProfile a s + a * scalarStripCrossingProfile a s :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (norm_scalarStripCrossing_le ha.le s)
        (scalarStripCrossingProfile_pos a s).le)
    _ = (1 + a) * scalarStripCrossingProfile a s := by ring
    _ ≤ (1 + a) * (C * Real.exp (-(a * |s|))) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring

end JainFirst.Native.StripAnalysis

