module

public import JainFirst.NativeInterface.V2.AffineDomainTransportFields
import all JainFirst.NativeInterface.V2.AffineDomainTransportFields
import all JainFirst.Floer.AffineAnchoredEndCharts

/-! The actual whole-plane map carrying fixed affine end coordinates to moving ones. -/

open Complex Function Set
open scoped BigOperators

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

/-- An actual reference disc and a family of discs equipped with the selected
positive affine radii. The parameter space carries no conditions here. -/
structure MovingAffineEnds (P : Type*) (n : ℕ) (hn : 1 ≤ n) where
  reference : Domain n
  domain : P → Domain n
  referenceRadii : AffineEndRadii reference hn
  radii : ∀ p, AffineEndRadii (domain p) hn

namespace MovingAffineEnds

variable {P : Type*} {n : ℕ} {hn : 1 ≤ n} (A : MovingAffineEnds P n hn)

/-- Scale of the affine map between the two output half-strips. -/
def collarScale (p : P) (i : Fin (n+1)) : ℝ :=
  (A.radii p).radius i / A.referenceRadii.radius i

theorem collarScale_pos (p : P) (i : Fin (n+1)) : 0 < A.collarScale p i :=
  div_pos ((A.radii p).radius_pos i) (A.referenceRadii.radius_pos i)

/-- Real intercept of the output half-strip map, used throughout the bulk. -/
def outputIntercept (p : P) : ℝ :=
  (A.radii p).center 0 - A.collarScale p 0 * A.referenceRadii.center 0

/-- Relative change of scale after removing the output affine map. -/
def inputDilation (p : P) (i : Fin n) : ℝ := A.collarScale p i.succ / A.collarScale p 0 - 1

/-- Relative translation after removing the output affine map. -/
def inputTranslation (p : P) (i : Fin n) : ℝ :=
  ((A.radii p).center i.succ - A.outputIntercept p) / A.collarScale p 0 -
    A.referenceRadii.center i.succ

private def correctionTerm (p : P) (i : Fin n) (w : ℂ) : ℂ :=
  A.inputDilation p i • A.referenceRadii.collarDilationField i w +
    A.inputTranslation p i • A.referenceRadii.collarTranslationField i w

/-- Compactly supported deviation from the identity after output normalization. -/
def planeCorrection (x : P × ℂ) : ℂ := ∑ i : Fin n, A.correctionTerm x.1 i x.2

/-- Map in the finite half-plane coordinates. It uses the output affine map
outside the finite caps and the appropriate input affine map inside each cap. -/
def planeTransport (p : P) (w : ℂ) : ℂ :=
  A.collarScale p 0 • (w + A.planeCorrection (p,w)) + (A.outputIntercept p : ℂ)

private theorem correctionTerm_zero (p : P) (i : Fin n) (w : ℂ)
    (h : A.referenceRadii.collarCutoff i.succ w = 0) : A.correctionTerm p i w = 0 := by
  simp [correctionTerm, AffineEndRadii.collarDilationField, AffineEndRadii.collarTranslationField, h]

private theorem planeCorrection_eq_zero (p : P) (w : ℂ)
    (h : ∀ i : Fin n, A.referenceRadii.collarCutoff i.succ w = 0) :
    A.planeCorrection (p,w) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ A.correctionTerm_zero p i w (h i)

private theorem planeCorrection_eq_single (p : P) (w : ℂ) (i : Fin n)
    (h : A.referenceRadii.collarCutoff i.succ w ≠ 0) :
    A.planeCorrection (p,w) = A.correctionTerm p i w := by
  unfold planeCorrection
  apply Finset.sum_eq_single_of_mem _ (Finset.mem_univ i)
  intro j _ hji
  exact A.correctionTerm_zero p j w (A.referenceRadii.collarCutoff_other_zero
    (fun he ↦ hji (Fin.succ_injective _ he).symm) h)

/-- On the full closed selected cap for either end the transport is exactly affine. -/
theorem planeTransport_eq_affine_of_cutoff_one (p : P) (w : ℂ) (i : Fin (n+1))
    (h : A.referenceRadii.collarCutoff i w = 1) :
    A.planeTransport p w = ((A.radii p).center i : ℂ) +
      A.collarScale p i • (w - (A.referenceRadii.center i : ℂ)) := by
  have hne : A.referenceRadii.collarCutoff i w ≠ 0 := by rw [h]; exact one_ne_zero
  cases i using Fin.cases with
  | zero =>
    rw [planeTransport, A.planeCorrection_eq_zero p w (fun j ↦
      A.referenceRadii.collarCutoff_other_zero (Fin.succ_ne_zero j).symm hne), add_zero]
    simp only [outputIntercept, real_smul, ofReal_sub, ofReal_mul]
    ring
  | succ j =>
    rw [planeTransport, A.planeCorrection_eq_single p w j hne]
    have hMul : ((A.collarScale p 0 : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (A.collarScale_pos p 0).ne'
    simp only [correctionTerm, AffineEndRadii.collarDilationField,
      AffineEndRadii.collarTranslationField, h, one_smul, ofReal_one,
      mul_one, inputDilation, inputTranslation, real_smul, ofReal_sub, ofReal_div,
      AffineEndRadii.center, Fin.cases_succ]
    field_simp [hMul]
    ring

/-- Every finite mark is mapped to the mark with its original index. -/
theorem planeTransport_mark (p : P) (i : Fin n) :
    A.planeTransport p (finiteCoordinate A.reference i : ℂ) =
      (finiteCoordinate (A.domain p) i : ℂ) := by
  have h : ‖(finiteCoordinate A.reference i : ℂ) - (finiteCoordinate A.reference i : ℂ)‖ ≤
      A.referenceRadii.input i := by simpa only [sub_self, norm_zero] using (A.referenceRadii.input_pos i).le
  have he := A.planeTransport_eq_affine_of_cutoff_one p _ i.succ
      (A.referenceRadii.collarCutoff_one_on_inputCap i h)
  simpa only [AffineEndRadii.center, Fin.cases_succ, sub_self, smul_zero, add_zero] using he

/-- The full original half-strip is sent to the same coordinates of the
moving half-strip, already before returning to the disc. -/
theorem planeTransport_chart (p : P) (i : Fin (n+1)) {q : ℝ × ℝ}
    (hq : q ∈ Floer.endHalfStrip (decide (i = 0))) :
    A.planeTransport p (outputHalfPlaneCoordinate A.reference ((A.referenceRadii.chart i).toFun q)) =
      outputHalfPlaneCoordinate (A.domain p) (((A.radii p).chart i).toFun q) := by
  rw [A.planeTransport_eq_affine_of_cutoff_one p _ i (A.referenceRadii.collarCutoff_on_chart i hq),
    A.referenceRadii.chart_apply i hq.2, (A.radii p).chart_apply i hq.2,
    A.referenceRadii.strip_coordinate i hq.2, (A.radii p).strip_coordinate i hq.2,
    add_sub_cancel_left, real_smul, collarScale, ofReal_div, ← mul_assoc,
    div_mul_cancel₀ _ (ofReal_ne_zero.mpr (A.referenceRadii.radius_pos i).ne')]

/-- The transport preserves the two half-planes and the real axis pointwise
as half-plane types because the imaginary multiplier is positive. -/
theorem exists_pos_im_planeTransport (p : P) (w : ℂ) :
    ∃ a > 0, (A.planeTransport p w).im = a * w.im := by
  by_cases h : ∃ i : Fin n, A.referenceRadii.collarCutoff i.succ w ≠ 0
  · obtain ⟨i,hi⟩ := h
    let c := A.referenceRadii.collarCutoff i.succ w
    let a := A.collarScale p 0
    let b := A.collarScale p i.succ
    have ha : 0 < a := A.collarScale_pos p 0
    have hb : 0 < b := A.collarScale_pos p i.succ
    have hc : 0 < c := lt_of_le_of_ne (A.referenceRadii.collarCutoff_nonneg _ _) (Ne.symm hi)
    have hc₁ : c ≤ 1 := A.referenceRadii.collarCutoff_le_one _ _
    have hm : 0 < 1 - c + (b / a) * c :=
      add_pos_of_nonneg_of_pos (sub_nonneg.mpr hc₁) (mul_pos (div_pos hb ha) hc)
    refine ⟨a * (1 - c + (b / a) * c), mul_pos ha hm, ?_⟩
    rw [planeTransport, A.planeCorrection_eq_single p w i hi]
    simp only [correctionTerm, AffineEndRadii.collarDilationField, AffineEndRadii.collarTranslationField,
      add_im, smul_im, ofReal_im, sub_im, sub_zero, inputDilation]
    simp only [smul_eq_mul, mul_zero, add_zero]
    change a * (w.im + (b / a - 1) * (c * w.im)) = a * (1 - c + b / a * c) * w.im
    ring
  · have hz : ∀ i : Fin n, A.referenceRadii.collarCutoff i.succ w = 0 := by
      intro i; by_contra hi; exact h ⟨i,hi⟩
    refine ⟨_, A.collarScale_pos p 0, ?_⟩
    rw [planeTransport, A.planeCorrection_eq_zero p w hz]
    simp only [add_zero, add_im, smul_im, ofReal_im, smul_eq_mul]

theorem planeTransport_im_nonneg_iff (p : P) (w : ℂ) :
    0 ≤ (A.planeTransport p w).im ↔ 0 ≤ w.im := by
  obtain ⟨a,ha,h⟩ := A.exists_pos_im_planeTransport p w
  rw [h, mul_nonneg_iff_of_pos_left ha]

theorem planeTransport_im_eq_zero_iff (p : P) (w : ℂ) :
    (A.planeTransport p w).im = 0 ↔ w.im = 0 := by
  obtain ⟨a,ha,h⟩ := A.exists_pos_im_planeTransport p w
  rw [h, mul_eq_zero, or_iff_right ha.ne']

end MovingAffineEnds
end JainFirst.NativeInterface.V2.MarkedAffineSplice
