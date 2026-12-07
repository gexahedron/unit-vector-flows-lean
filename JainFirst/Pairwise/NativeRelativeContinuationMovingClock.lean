module

public import JainFirst.Floer.PlanarGraphContinuation
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

/-!
# The original moving-boundary round-trip clock

The clock is the paper's difference of two translated cutoffs. It is zero at
neck zero, agrees with the original forward and reverse clocks on the separated
windows, and has total variation at most two at every neck. No continuation
member, end path, boundary graph or target window is selected here.
-/

@[expose] public noncomputable section

open MeasureTheory Set TauCeti
open scoped ContDiff Interval

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open JainFirst.Floer

/-- The gate makes the finite end of the actual selected-data round trip the
literal identity; it is one throughout the separated-neck region. -/
def gate (T : ℝ) : ℝ := Real.smoothTransition T

@[simp] theorem gate_zero : gate 0 = 0 :=
  Real.smoothTransition.zero_of_nonpos le_rfl

theorem gate_eq_one {T : ℝ} (hT : 1 ≤ T) : gate T = 1 :=
  Real.smoothTransition.one_of_one_le hT

theorem gate_mem_Icc (T : ℝ) : gate T ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg T, Real.smoothTransition.le_one T⟩

theorem contDiff_gate : ContDiff ℝ ∞ gate :=
  Real.smoothTransition.contDiff

/-- The original round-trip boundary clock, for every real neck parameter. -/
def clock (T s : ℝ) : ℝ :=
  PlanarGraphContinuation.roundTrip Real.smoothTransition T s

theorem clock_apply (T s : ℝ) :
    clock T s = Real.smoothTransition (s + T) -
      Real.smoothTransition (s - T) := rfl

@[simp] theorem clock_zero (s : ℝ) : clock 0 s = 0 := by
  simp [clock, PlanarGraphContinuation.roundTrip]

theorem contDiff_clock :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ clock q.1 q.2) := by
  exact (Real.smoothTransition.contDiff.comp
    (contDiff_snd.add contDiff_fst)).sub
      (Real.smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_fst))

theorem contDiff_clock_neck (T : ℝ) : ContDiff ℝ ∞ (clock T) :=
  contDiff_clock.comp (contDiff_const.prodMk contDiff_id)

theorem clock_mem_Icc {T : ℝ} (hT : 0 ≤ T) (s : ℝ) :
    clock T s ∈ Icc (0 : ℝ) 1 :=
  PlanarGraphContinuation.roundTrip_mem_Icc Real.smoothTransition.monotone
    gate_mem_Icc hT s

/-- On the whole entering window the clock is the same forward cutoff,
translated by the original neck parameter. -/
theorem clock_left {T s : ℝ} (hs : s ≤ T) :
    clock T s = Real.smoothTransition (s + T) := by
  have hz : Real.smoothTransition (s - T) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [clock_apply, hz, sub_zero]

/-- On the whole leaving window the clock is the same reverse cutoff. -/
theorem clock_right {T s : ℝ} (hs : 1 - T ≤ s) :
    clock T s = 1 - Real.smoothTransition (s - T) := by
  have ho : Real.smoothTransition (s + T) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [clock_apply, ho]

theorem clock_middle {T s : ℝ} (hs : s ∈ Icc (1 - T) T) :
    clock T s = 1 := by
  have ho : Real.smoothTransition (s + T) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith [hs.1])
  rw [clock_left hs.2, ho]

theorem clock_negative_tail {T s : ℝ} (hT : 0 ≤ T) (hs : s ≤ -T) :
    clock T s = 0 := by
  have hz : Real.smoothTransition (s + T) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [clock_left (by linarith), hz]

theorem clock_positive_tail {T s : ℝ} (hT : 0 ≤ T) (hs : T + 1 ≤ s) :
    clock T s = 0 := by
  have ho : Real.smoothTransition (s - T) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [clock_right (by linarith), ho, sub_self]

/-- This bound uses one constant before all neck lengths and finite cuts. -/
theorem clock_totalVariation_le_two (T : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ s in a..b, |deriv (clock T) s|) ≤ 2 :=
  PlanarGraphContinuation.integral_abs_deriv_roundTrip_le_two
    Real.smoothTransition.contDiff Real.smoothTransition.monotone gate_mem_Icc T hab

/-- The same primitive bound controls every original graph collar and every
neck; it does not depend on derivatives of the actual boundary path. -/
theorem exists_uniform_clock_collar_bound {σ₀ σ₁ : ℝ → ℝ}
    (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁) (R : ℝ) :
    ∃ B > (0 : ℝ), ∀ T ≥ 0, ∀ {x : ℝ → ℝ}, ContDiff ℝ 1 x →
      ∀ {a b : ℝ}, a ≤ b → (∀ s ∈ Icc a b, x s ∈ Icc (-R) R) →
        |PlanarGraphContinuation.collarArea σ₀ σ₁ (clock T) x a b| ≤ B :=
  PlanarGraphContinuation.exists_uniform_roundTrip_collar_bound h₀ h₁
    Real.smoothTransition.contDiff Real.smoothTransition.monotone gate_mem_Icc R

end JainFirst.Pairwise.NativeRelativeContinuationMoving
