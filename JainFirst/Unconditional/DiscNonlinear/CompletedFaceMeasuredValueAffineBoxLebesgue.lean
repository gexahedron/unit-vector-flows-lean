module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredValueAffineBox
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Measure

/-! Exact Lebesgue pushforward on the already constructed original
strip comparison box. -/

@[expose] public noncomputable section

open Function MeasureTheory Metric Set
open scoped ENNReal

namespace JainFirst.Unconditional.DiscNonlinear

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)

/-- Isotropic dilation in two dimensions and translation give the
actual pushforward of Lebesgue measure; no choice of normalized area. -/
theorem faceValueBoxAffine_map_volume (below : Bool) (z : Point) {ρ : ℝ} (hρ : 0 < ρ) :
    (volume : Measure Point).map (faceValueBoxAffine below z hρ) =
      ENNReal.ofReal ((ρ^2)⁻¹) • (volume : Measure Point) := by
  let : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have hDim : Module.finrank ℝ Point = 2 := by rw [Module.finrank_prod]; norm_num
  have h : ⇑(faceValueBoxAffine below z hρ) =
      (· + faceValueBoxBase below z ρ) ∘ (ρ • ·) := funext (faceValueBoxAffine_apply below z hρ)
  let b := faceValueBoxBase below z ρ
  have hb : Measurable (fun p : Point ↦ p+b) := measurable_add_const b
  have hρm : Measurable (fun p : Point ↦ ρ • p) := measurable_const_smul ρ
  have hPos : 0 < (ρ^2)⁻¹ := inv_pos.mpr (pow_pos hρ 2)
  have hShift : (volume : Measure Point).map (fun p ↦ p+b) = volume := by
    rw [show (fun p : Point ↦ p+b) = (fun p ↦ b+p) from funext (fun p ↦ add_comm p b)]
    exact map_add_left_eq_self (volume : Measure Point) b
  rw [h, ← Measure.map_map hb hρm, Measure.map_addHaar_smul _ hρ.ne', hDim,
    abs_of_pos hPos, Measure.map_smul _ hb.aemeasurable, hShift]

theorem faceValueBoxAffine_map_restrict (below : Bool) (z : Point) {ρ : ℝ} (hρ : 0 < ρ) :
    ((volume : Measure Point).restrict faceValueUnitBox).map (faceValueBoxAffine below z hρ) =
      ENNReal.ofReal ((ρ^2)⁻¹) • (volume : Measure Point).restrict (faceValueBoxOpen below z ρ) := by
  have h := Measure.restrict_map (μ := (volume : Measure Point))
    (faceValueBoxAffine below z hρ).measurable (faceValueBoxOpen_isOpen below z ρ).measurableSet
  rw [faceValueBoxAffine_preimage_open below z hρ,faceValueBoxAffine_map_volume below z hρ,
    Measure.restrict_smul] at h
  exact h.symm

/-- info: 'JainFirst.Unconditional.DiscNonlinear.faceValueBoxAffine_map_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms faceValueBoxAffine_map_restrict

end JainFirst.Unconditional.DiscNonlinear
