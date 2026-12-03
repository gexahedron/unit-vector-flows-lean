module

public import JainFirst.Pairwise.HamiltonianImageContinuationCurvature
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The actual long round trip between independent fixed-boundary data

The continuation equation leaves the original datum, agrees exactly with the
independent datum across an arbitrarily long central strip, and returns to the
original datum. The two transition regions have fixed width, and the total
curvature allowance remains at most twice the Hamiltonian difference. This
constructs the data for neck stretching, not its moduli-space limits or gluing.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The clock is linear with slopes `1` and `-1` on the two outside regions.
The smooth bend lies inside the central plateau of the actual profile. -/
def cylindricalRoundTripClock (R s : ℝ) : ℝ :=
  s + (R + 1) - 2 * s * Real.smoothTransition s

theorem contDiff_cylindricalRoundTripClock (R : ℝ) :
    ContDiff ℝ ∞ (cylindricalRoundTripClock R) := by
  unfold cylindricalRoundTripClock
  exact (contDiff_id.add contDiff_const).sub
    ((contDiff_const.mul contDiff_id).mul Real.smoothTransition.contDiff)

/-- On the entering side the round-trip clock is the ordinary cutoff
shifted to a fixed-width window past `-R`. -/
theorem cylindricalRoundTripClock_of_nonpos (R : ℝ) {s : ℝ} (hs : s ≤ 0) :
    cylindricalRoundTripClock R s = s + (R + 1) := by
  rw [cylindricalRoundTripClock, Real.smoothTransition.zero_of_nonpos hs, mul_zero, sub_zero]

/-- On the leaving side the clock runs backwards through a fixed-width window. -/
theorem cylindricalRoundTripClock_of_one_le (R : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    cylindricalRoundTripClock R s = (R + 1) - s := by
  rw [cylindricalRoundTripClock, Real.smoothTransition.one_of_one_le hs, mul_one]
  ring

private theorem le_roundTripClock_on_bend (R : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    R ≤ cylindricalRoundTripClock R s := by
  have h := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one s)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs.1)
  unfold cylindricalRoundTripClock
  linarith [hs.2]

/-- Every length in the central window has traversed the entire cutoff. -/
theorem one_le_cylindricalRoundTripClock {R s : ℝ} (hR : 1 ≤ R)
    (hs : s ∈ Icc (-R) R) : 1 ≤ cylindricalRoundTripClock R s := by
  by_cases h₀ : s ≤ 0
  · rw [cylindricalRoundTripClock_of_nonpos R h₀]
    linarith [hs.1]
  by_cases h₁ : 1 ≤ s
  · rw [cylindricalRoundTripClock_of_one_le R h₁]
    linarith [hs.2]
  exact hR.trans (le_roundTripClock_on_bend R ⟨le_of_not_ge h₀, le_of_not_ge h₁⟩)

private theorem roundTripProfile_deriv_majorized {R : ℝ} (hR : 1 < R) (s : ℝ) :
    |deriv (fun r ↦ Real.smoothTransition (cylindricalRoundTripClock R r)) s| ≤
      deriv Real.smoothTransition (s + (R + 1)) + deriv Real.smoothTransition ((R + 1) - s) := by
  let β := Real.smoothTransition
  have hn (t : ℝ) : 0 ≤ deriv β t := Real.smoothTransition.monotone.deriv_nonneg
  have hd : Differentiable ℝ β := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  by_cases h₀ : s < 0
  · have he : (fun r ↦ β (cylindricalRoundTripClock R r)) =ᶠ[𝓝 s]
        fun r ↦ β (r + (R + 1)) := by
      filter_upwards [gt_mem_nhds h₀] with r hr
      rw [cylindricalRoundTripClock_of_nonpos R hr.le]
    rw [he.deriv_eq]
    have he' : deriv (fun r ↦ β (r + (R + 1))) s = deriv β (s + (R + 1)) := by
      have hg := (hd (s + (R + 1))).hasDerivAt.comp s
        ((hasDerivAt_id s).add_const (R + 1))
      simpa only [Function.comp_def, id_eq, mul_one] using hg.deriv
    rw [he', abs_of_nonneg (hn _)]
    exact le_add_of_nonneg_right (hn _)
  by_cases h₁ : 1 < s
  · have he : (fun r ↦ β (cylindricalRoundTripClock R r)) =ᶠ[𝓝 s]
        fun r ↦ β ((R + 1) - r) := by
      filter_upwards [lt_mem_nhds h₁] with r hr
      rw [cylindricalRoundTripClock_of_one_le R hr.le]
    rw [he.deriv_eq]
    have he' : deriv (fun r ↦ β ((R + 1) - r)) s = -deriv β ((R + 1) - s) := by
      have hg := (hd ((R + 1) - s)).hasDerivAt.comp s
        ((hasDerivAt_id s).const_sub (R + 1))
      simpa only [Function.comp_def, id_eq, mul_neg, mul_one] using hg.deriv
    rw [he', abs_neg, abs_of_nonneg (hn _)]
    exact le_add_of_nonneg_left (hn _)
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨le_of_not_gt h₀, le_of_not_gt h₁⟩
  have hs' : 1 < cylindricalRoundTripClock R s := hR.trans_le (le_roundTripClock_on_bend R hs)
  have hneigh : cylindricalRoundTripClock R ⁻¹' Ioi (1 : ℝ) ∈ 𝓝 s :=
    (isOpen_Ioi.preimage (contDiff_cylindricalRoundTripClock R).continuous).mem_nhds hs'
  have he : (fun r ↦ β (cylindricalRoundTripClock R r)) =ᶠ[𝓝 s] fun _ ↦ 1 := by
    filter_upwards [hneigh] with r hr
    exact Real.smoothTransition.one_of_one_le (le_of_lt (show 1 < cylindricalRoundTripClock R r from hr))
  rw [he.deriv_eq, deriv_const, abs_zero]
  exact add_nonneg (hn _) (hn _)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Real native round-trip continuation with original data on both ends. -/
def cylindricalContinuationRoundTrip (P Q : StripData form) (R : ℝ) : ContinuationData form :=
  cylindricalInterpolation P Q (cylindricalRoundTripClock R) (contDiff_cylindricalRoundTripClock R)

/-- Both round-trip tails are the original datum, including its full
almost complex structure. -/
theorem cylindricalContinuationRoundTrip_outside (P Q : StripData form) {R s : ℝ}
    (hR : 1 ≤ R) (hs : s ≤ -(R + 1) ∨ R + 1 ≤ s) :
    (∀ t x, (cylindricalContinuationRoundTrip P Q R).hamiltonian ((s, t), x) =
      P.hamiltonian (t, x)) ∧
    (∀ t x, (cylindricalContinuationRoundTrip P Q R).complexStructure.tangentEndomorphism
      ((s, t), x) = P.complexStructure.tangentEndomorphism (t, x)) := by
  apply cylindricalInterpolation_negative
  rcases hs with hl | hr
  · rw [cylindricalRoundTripClock_of_nonpos R (by linarith)]
    linarith
  · rw [cylindricalRoundTripClock_of_one_le R (by linarith)]
    linarith

/-- The increasingly long central region is exactly the independent datum. -/
theorem cylindricalContinuationRoundTrip_inside (P Q : StripData form) {R s : ℝ}
    (hR : 1 ≤ R) (hs : s ∈ Icc (-R) R) :
    (∀ t x, (cylindricalContinuationRoundTrip P Q R).hamiltonian ((s, t), x) =
      Q.hamiltonian (t, x)) ∧
    (∀ t x, (cylindricalContinuationRoundTrip P Q R).complexStructure.tangentEndomorphism
      ((s, t), x) = Q.complexStructure.tangentEndomorphism (t, x)) :=
  cylindricalInterpolation_positive P Q (cylindricalRoundTripClock R)
    (contDiff_cylindricalRoundTripClock R) (one_le_cylindricalRoundTripClock hR hs)

/-- The actual round trip costs at most twice the end Hamiltonian gap,
uniformly for arbitrary lengths of its central region. -/
theorem cylindricalContinuationRoundTrip_curvatureCost_le (P Q : StripData form)
    {R : ℝ} (hR : 1 < R)
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip (cylindricalContinuationRoundTrip P Q R) lower upper input output)
    {B : ℝ} (hH : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      |Q.hamiltonian (t, x) - P.hamiltonian (t, x)| ≤ B) :
    (∫ z in openStrip, |(cylindricalContinuationRoundTrip P Q R).curvature z (stripMap u.map z)|) ≤
      2 * B := by
  have hends : (cylindricalContinuationRoundTrip P Q R).CylindricalEnds (R + 1)
      (fun t x ↦ P.hamiltonian (t, x)) (fun t x ↦ P.hamiltonian (t, x)) :=
    ⟨fun s hs ↦ (cylindricalContinuationRoundTrip_outside P Q hR.le (Or.inl hs.le)).1,
      fun s hs ↦ (cylindricalContinuationRoundTrip_outside P Q hR.le (Or.inr hs.le)).1⟩
  let β := Real.smoothTransition
  have h₀ : Integrable (fun s : ℝ ↦ deriv β (s + (R + 1))) :=
    Real.smoothTransition.integrable_deriv.comp_add_right (R + 1)
  have h₁ : Integrable (fun s : ℝ ↦ deriv β ((R + 1) - s)) :=
    Real.smoothTransition.integrable_deriv.comp_sub_left (R + 1)
  have hv : (∫ s : ℝ, deriv β (s + (R + 1)) + deriv β ((R + 1) - s)) = 2 := by
    rw [integral_add h₀ h₁, integral_add_right_eq_self (deriv β), integral_sub_left_eq_self (deriv β)]
    change (∫ s, deriv Real.smoothTransition s) + (∫ s, deriv Real.smoothTransition s) = 2
    rw [Real.smoothTransition.integral_deriv]
    norm_num
  have hc := cylindricalInterpolation_curvatureCost_le P Q (cylindricalRoundTripClock R)
    (contDiff_cylindricalRoundTripClock R) hends u hH
    (m := fun s ↦ deriv β (s + (R + 1)) + deriv β ((R + 1) - s))
    (h₀.add h₁) (roundTripProfile_deriv_majorized hR)
  simpa only [cylindricalContinuationRoundTrip, hv, mul_comm B 2] using hc

end JainFirst.Floer
