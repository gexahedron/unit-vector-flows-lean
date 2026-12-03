module

public import JainFirst.Pairwise.HamiltonianImageContinuationEndWindows
public import JainFirst.Native.StripAnalysis.StripPlateauCompactification
import Mathlib.Tactic.Ring

/-!
# A bounded physical length coordinate for the genuine continuation data

The longitudinal coordinate stays unchanged on the compact core; outside,
the new coordinate never leaves the same ordinary collar as the original.
Thus both actual coefficients, including the Hamiltonian and variable
almost-complex operator, are unchanged under the finite feature readout.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2300000

def continuationLengthBoundRight (R s : ℝ) : ℝ :=
  s + Real.smoothTransition (s - R) * (R + 1 - s)

private theorem contDiff_continuationLengthBoundRight (R : ℝ) : ContDiff ℝ ∞ (continuationLengthBoundRight R) :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_const.sub contDiff_id))

private theorem continuationLengthBoundRight_of_le {R s : ℝ} (h : s ≤ R) : continuationLengthBoundRight R s = s := by
  rw [continuationLengthBoundRight, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), zero_mul, add_zero]

private theorem continuationLengthBoundRight_of_add_one_le {R s : ℝ} (h : R + 1 ≤ s) : continuationLengthBoundRight R s = R + 1 := by
  rw [continuationLengthBoundRight, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  ring

private theorem le_continuationLengthBoundRight {R s : ℝ} (h : R ≤ s) : R ≤ continuationLengthBoundRight R s := by
  have hh : continuationLengthBoundRight R s - R =
      (1 - Real.smoothTransition (s - R)) * (s - R) + Real.smoothTransition (s - R) := by
    unfold continuationLengthBoundRight
    ring
  exact sub_nonneg.mp (hh ▸ add_nonneg
    (mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (sub_nonneg.mpr h))
    (Real.smoothTransition.nonneg _))

private theorem lt_continuationLengthBoundRight {R s : ℝ} (h : R < s) : R < continuationLengthBoundRight R s := by
  have hh : continuationLengthBoundRight R s - R =
      (1 - Real.smoothTransition (s - R)) * (s - R) + Real.smoothTransition (s - R) := by
    unfold continuationLengthBoundRight
    ring
  apply sub_pos.mp
  rw [hh]
  by_cases h₀ : Real.smoothTransition (s - R) = 0
  · rw [h₀, sub_zero, one_mul, add_zero]
    exact sub_pos.mpr h
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (sub_nonneg.mpr h.le))
      (lt_of_le_of_ne (Real.smoothTransition.nonneg _) (Ne.symm h₀))

/-- Smooth longitudinal compression, used only to read coefficient families.
It is not a reparametrization of the solution map or its derivatives. -/
def continuationBoundedLength (R s : ℝ) : ℝ := -continuationLengthBoundRight R (-continuationLengthBoundRight R s)

theorem contDiff_continuationBoundedLength (R : ℝ) :
    ContDiff ℝ ∞ (continuationBoundedLength R) :=
  ((contDiff_continuationLengthBoundRight R).comp (contDiff_continuationLengthBoundRight R).neg).neg

theorem continuationBoundedLength_eq_of_mem {R s : ℝ} (h : s ∈ Icc (-R) R) :
    continuationBoundedLength R s = s := by
  rw [continuationBoundedLength, continuationLengthBoundRight_of_le h.2, continuationLengthBoundRight_of_le (by linarith [h.1]), neg_neg]

theorem continuationBoundedLength_le_left {R s : ℝ} (hR : 0 ≤ R) (h : s ≤ -R) :
    continuationBoundedLength R s ≤ -R := by
  have hs : s ≤ R := by linarith
  have he : R ≤ -s := by linarith
  rw [continuationBoundedLength, continuationLengthBoundRight_of_le hs]
  exact neg_le_neg (le_continuationLengthBoundRight he)

theorem continuationBoundedLength_lt_left {R s : ℝ} (hR : 0 ≤ R) (h : s < -R) :
    continuationBoundedLength R s < -R := by
  have hs : s ≤ R := by linarith
  have he : R < -s := by linarith
  rw [continuationBoundedLength, continuationLengthBoundRight_of_le hs]
  exact neg_lt_neg (lt_continuationLengthBoundRight he)

theorem le_continuationBoundedLength_right {R s : ℝ} (hR : 0 ≤ R) (h : R ≤ s) :
    R ≤ continuationBoundedLength R s := by
  have hcut := le_continuationLengthBoundRight h
  rw [continuationBoundedLength, continuationLengthBoundRight_of_le (by linarith), neg_neg]
  exact hcut

theorem lt_continuationBoundedLength_right {R s : ℝ} (hR : 0 ≤ R) (h : R < s) :
    R < continuationBoundedLength R s := by
  have hcut := lt_continuationLengthBoundRight h
  rw [continuationBoundedLength, continuationLengthBoundRight_of_le (by linarith), neg_neg]
  exact hcut

theorem continuationBoundedLength_left_const {R s : ℝ} (hR : 0 ≤ R) (h : s ≤ -(R + 1)) :
    continuationBoundedLength R s = -(R + 1) := by
  have hs : s ≤ R := by linarith
  have he : R + 1 ≤ -s := by linarith
  rw [continuationBoundedLength, continuationLengthBoundRight_of_le hs, continuationLengthBoundRight_of_add_one_le he]

theorem continuationBoundedLength_right_const {R s : ℝ} (hR : 0 ≤ R) (h : R + 1 ≤ s) :
    continuationBoundedLength R s = R + 1 := by
  rw [continuationBoundedLength, continuationLengthBoundRight_of_add_one_le h, continuationLengthBoundRight_of_le (by linarith), neg_neg]

/-- The compactified finite clock is literally the smooth bounded field on
the actual cylinder and has two specified constant end values. -/
theorem exists_continuationBoundedLength_compactification {R : ℝ} (hR : 0 ≤ R) :
    ∃ c : C(ChordInterval, ℝ), (∀ s, c (stripParameter s) = continuationBoundedLength R s) ∧
      c chordStart = -(R + 1) ∧ c chordFinish = R + 1 :=
  exists_stripPlateauCompactification _ (contDiff_continuationBoundedLength R).continuous
    (-(R + 1)) (R + 1) (R + 1)
    (fun _ hs ↦ continuationBoundedLength_left_const hR hs)
    (fun _ hs ↦ continuationBoundedLength_right_const hR hs)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The compact feature reads the genuine independent-data coefficients at
every source and every displaced target. No equation or derivative of a
candidate strip is reparametrized. -/
theorem ContinuationData.coefficients_at_boundedLength
    (D : ContinuationData form) {P Q : StripData form} {R : ℝ} (hR : 0 ≤ R)
    (hP : D.ExactOnStripData P (Iic (-R))) (hQ : D.ExactOnStripData Q (Ici R))
    (w : ℝ × ℝ) (x : M) :
    D.hamiltonian ((continuationBoundedLength R w.1,w.2),x) = D.hamiltonian (w,x) ∧
    D.complexStructure.tangentEndomorphism ((continuationBoundedLength R w.1,w.2),x) =
      D.complexStructure.tangentEndomorphism (w,x) := by
  by_cases h₀ : w.1 ≤ -R
  · have hL := continuationBoundedLength_le_left hR h₀
    exact ⟨(hP.hamiltonian _ hL w.2 x).trans (hP.hamiltonian _ h₀ w.2 x).symm,
      (hP.complexStructure _ hL w.2 x).trans (hP.complexStructure _ h₀ w.2 x).symm⟩
  by_cases h₁ : R ≤ w.1
  · have hL := le_continuationBoundedLength_right hR h₁
    exact ⟨(hQ.hamiltonian _ hL w.2 x).trans (hQ.hamiltonian _ h₁ w.2 x).symm,
      (hQ.complexStructure _ hL w.2 x).trans (hQ.complexStructure _ h₁ w.2 x).symm⟩
  · rw [continuationBoundedLength_eq_of_mem ⟨le_of_not_ge h₀,le_of_not_ge h₁⟩, Prod.eta]
    exact ⟨rfl,rfl⟩

variable [FiniteDimensional ℝ E]

/-- In particular, the actual interpolation between independent endpoint
data has this literal compact feature for every core containing its transition. -/
theorem cylindricalContinuationBetween_coefficients_at_boundedLength
    (P Q : StripData form) {R : ℝ} (hR : 1 ≤ R) (w : ℝ × ℝ) (x : M) :
    let D := cylindricalContinuationBetween P Q
    D.hamiltonian ((continuationBoundedLength R w.1,w.2),x) = D.hamiltonian (w,x) ∧
    D.complexStructure.tangentEndomorphism ((continuationBoundedLength R w.1,w.2),x) =
      D.complexStructure.tangentEndomorphism (w,x) := by
  intro D
  have h₀ := cylindricalContinuationBetween_exact_negative P Q
  have h₁ := cylindricalContinuationBetween_exact_positive P Q
  apply D.coefficients_at_boundedLength (zero_le_one.trans hR)
    (P := P) (Q := Q)
  · have hs₀ (s : ℝ) (hs : s ∈ Iic (-R)) : s ∈ Iic (0 : ℝ) :=
      (show s ≤ -R from hs).trans (by linarith)
    exact ⟨fun s hs ↦ h₀.hamiltonian s (hs₀ s hs), fun s hs ↦ h₀.complexStructure s (hs₀ s hs)⟩
  · exact ⟨fun s hs ↦ h₁.hamiltonian s (hR.trans hs),
      fun s hs ↦ h₁.complexStructure s (hR.trans hs)⟩

end JainFirst.Floer
