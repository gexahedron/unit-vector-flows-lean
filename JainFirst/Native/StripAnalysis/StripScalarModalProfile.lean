module

public import JainFirst.Native.StripAnalysis.StripRealBoundaryModes
public import JainFirst.Native.StripAnalysis.StripScalarModeForcing
import all JainFirst.Native.StripAnalysis.StripScalarModeForcing
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval

/-! The exact real scalar trajectories of a smooth plateau potential. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

/-- The longitudinal coefficient seen by one integer transverse mode. -/
@[expose] def scalarStripModePotential (q : ℝ → ℝ) (k : ℤ) (s : ℝ) : ℝ :=
  scalarStripModeRate k + q s

/-- The normalized primitive of the actual scalar trajectory coefficient. -/
@[expose] def scalarStripModePrimitive (q : ℝ → ℝ) (k : ℤ) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, scalarStripModePotential q k t

theorem contDiff_scalarStripModePrimitive {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (k : ℤ) :
    ContDiff ℝ ∞ (scalarStripModePrimitive q k) :=
  contDiff_primitive (contDiff_const.add hq) 0

theorem hasDerivAt_scalarStripModePrimitive {q : ℝ → ℝ} (hq : Continuous q) (k : ℤ) (s : ℝ) :
    HasDerivAt (scalarStripModePrimitive q k) (scalarStripModePotential q k s) s :=
  hasDerivAt_primitive (continuous_const.add hq) 0 s

theorem scalarStripModePrimitive_left {q : ℝ → ℝ} (hq : Continuous q) (k : ℤ) {R left s : ℝ}
    (hleft : ∀ t ≤ -R, q t = left) (hs : s ≤ -R) :
    scalarStripModePrimitive q k s =
      scalarStripModePrimitive q k (-R) + (s + R) * (scalarStripModeRate k + left) := by
  have h := primitive_eq_add_of_constant (continuous_const.add hq) 0 (-R) s
    (scalarStripModeRate k + left) (f := scalarStripModePotential q k) (by
      rw [uIcc_of_ge hs]
      intro t ht
      rw [scalarStripModePotential, hleft t ht.2])
  simpa only [scalarStripModePrimitive, sub_neg_eq_add] using h

theorem scalarStripModePrimitive_right {q : ℝ → ℝ} (hq : Continuous q) (k : ℤ) {R right s : ℝ}
    (hright : ∀ t ≥ R, q t = right) (hs : R ≤ s) :
    scalarStripModePrimitive q k s =
      scalarStripModePrimitive q k R + (s - R) * (scalarStripModeRate k + right) := by
  apply primitive_eq_add_of_constant (f := scalarStripModePotential q k) (continuous_const.add hq)
  rw [uIcc_of_le hs]
  intro t ht
  rw [scalarStripModePotential, hright t ht.1]

/-- Integer modes decaying along both ends of the forward scalar trajectory. -/
@[expose] def scalarStripForwardModes (left right : ℝ) : Set ℤ :=
  {k | scalarStripModeRate k + left < 0 ∧ 0 < scalarStripModeRate k + right}

/-- Integer modes decaying along both ends of the reversed scalar trajectory. -/
@[expose] def scalarStripReverseModes (left right : ℝ) : Set ℤ :=
  scalarStripForwardModes right left

theorem finite_scalarStripForwardModes (left right : ℝ) : (scalarStripForwardModes left right).Finite := by
  let B := (|left| + |right|) / Real.pi
  let N := ⌈B⌉
  refine (Set.finite_Icc (-N) N).subset ?_
  intro k hk
  have hkL : -B ≤ (k : ℝ) := by
    rw [show -B = (-(|left| + |right|)) / Real.pi from by dsimp only [B]; ring,
      div_le_iff₀ Real.pi_pos]
    change scalarStripModeRate k + left < 0 ∧ 0 < scalarStripModeRate k + right at hk
    unfold scalarStripModeRate at hk
    nlinarith [abs_nonneg left, le_abs_self right, hk.2]
  have hkR : (k : ℝ) ≤ B := by
    apply (le_div_iff₀ Real.pi_pos).2
    change scalarStripModeRate k + left < 0 ∧ 0 < scalarStripModeRate k + right at hk
    unfold scalarStripModeRate at hk
    nlinarith [neg_abs_le left, abs_nonneg right, hk.1]
  have hN : B ≤ (N : ℝ) := Int.le_ceil B
  exact ⟨by exact_mod_cast (show -(N : ℝ) ≤ (k : ℝ) from (neg_le_neg hN).trans hkL),
    by exact_mod_cast hkR.trans hN⟩

theorem finite_scalarStripReverseModes (left right : ℝ) : (scalarStripReverseModes left right).Finite :=
  finite_scalarStripForwardModes right left

/-- An affine primitive with the forward decay signs yields an exponentially
decaying first jet of its actual integrating-factor solution. -/
theorem exists_scalarExp_firstJet_decay_of_affineTails (B b : ℝ → ℝ)
    (hB : ∀ s, HasDerivAt B (b s) s)
    {R left right rate : ℝ}
    (hLeft : left ≤ -rate) (hRight : rate ≤ right)
    (hBL : ∀ s ≤ -R, B s = B (-R) + (s + R) * left)
    (hBR : ∀ s ≥ R, B s = B R + (s - R) * right)
    (hbL : ∀ s ≤ -R, b s = left) (hbR : ∀ s ≥ R, b s = right) :
    ∃ C ≥ (0 : ℝ), ∀ s, R ≤ |s| →
      ‖Real.exp (-B s)‖ + ‖deriv (fun t ↦ Real.exp (-B t)) s‖ ≤ C * Real.exp (-(rate * |s|)) := by
  let C₀ := Real.exp (-B (-R) - R * left)
  let C₁ := Real.exp (-B R + R * right)
  have hD (s : ℝ) : deriv (fun t ↦ Real.exp (-B t)) s = Real.exp (-B s) * -b s :=
    (hB s).neg.exp.deriv
  refine ⟨(1 + ‖left‖ + ‖right‖) * (C₀ + C₁), by positivity, fun s hs ↦ ?_⟩
  have h0 : 0 ≤ C₀ := (Real.exp_pos _).le
  have h1 : 0 ≤ C₁ := (Real.exp_pos _).le
  have hv : Real.exp (-B s) ≤ (C₀ + C₁) * Real.exp (-(rate * |s|)) := by
    by_cases h : 0 ≤ s
    · have hRs : R ≤ s := by rwa [abs_of_nonneg h] at hs
      calc
        _ = C₁ * Real.exp (-s * right) := by
          dsimp only [C₁]
          rw [hBR s hRs, ← Real.exp_add]
          congr 1
          ring
        _ ≤ C₁ * Real.exp (-(rate * |s|)) := by
          apply mul_le_mul_of_nonneg_left _ h1
          rw [abs_of_nonneg h, Real.exp_le_exp]
          linarith [mul_le_mul_of_nonneg_left hRight h]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h0) (Real.exp_pos _).le
    · have h' := (lt_of_not_ge h).le
      have hRs : s ≤ -R := by rw [abs_of_nonpos h'] at hs; linarith
      calc
        _ = C₀ * Real.exp (-s * left) := by
          dsimp only [C₀]
          rw [hBL s hRs, ← Real.exp_add]
          congr 1
          ring
        _ ≤ C₀ * Real.exp (-(rate * |s|)) := by
          apply mul_le_mul_of_nonneg_left _ h0
          rw [abs_of_nonpos h', Real.exp_le_exp]
          linarith [mul_le_mul_of_nonneg_left hLeft (neg_nonneg.mpr h')]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h1) (Real.exp_pos _).le
  have hb : ‖b s‖ ≤ ‖left‖ + ‖right‖ := by
    by_cases h : 0 ≤ s
    · rw [abs_of_nonneg h] at hs
      rw [hbR s hs]
      exact le_add_of_nonneg_left (norm_nonneg _)
    · rw [abs_of_nonpos (lt_of_not_ge h).le] at hs
      rw [hbL s (by linarith)]
      exact le_add_of_nonneg_right (norm_nonneg _)
  rw [hD, norm_mul, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ Real.exp (-B s) + Real.exp (-B s) * (‖left‖ + ‖right‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
    _ = (1 + ‖left‖ + ‖right‖) * Real.exp (-B s) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring)

end JainFirst.Native.StripAnalysis

