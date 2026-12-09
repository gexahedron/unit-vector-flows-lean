module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredValueAffineBoxLebesgue
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalTarget

/-! The affinely rescaled Lebesgue comparison box is dominated by the
actual measured source density whenever its exact native conformal
factor is comparable with the chosen physical radius. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal

namespace JainFirst.Unconditional.DiscNonlinear

open TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)

/-- Pushforward of the literal comparison-box measure, dominated by
the original measured `a⁻² dvol` for either disc and box orientation.
The local hypothesis is the actual factor inequality, not an assumed
equivalence of the source norms. -/
theorem faceValueBoxAffine_map_le_conformalMeasure
    (side below : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {z : Point} (hz : z ∈ Floer.closedStrip)
    {ρ : ℝ} (hρ : 0 < ρ) (hFit : if below then ρ ≤ z.2 else z.2 + ρ ≤ 1)
    {C : ℝ} (hComp : ∀ w ∈ faceValueBoxOpen below z ρ, faceSourceFactor side node ε w ≤ C*ρ) :
    ((volume : Measure Point).restrict faceValueUnitBox).map (faceValueBoxAffine below z hρ) ≤
      ENNReal.ofReal (C^2) • faceConformalMeasure side node ε := by
  let Ω := faceValueBoxOpen below z ρ
  let ν : Measure Point := (volume : Measure Point).restrict Floer.openStrip
  let a := faceSourceFactor side node ε
  let d : Point → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((a w)⁻¹ ^ 2)
  let c : ℝ≥0∞ := ENNReal.ofReal (C^2)
  have hΩm : MeasurableSet Ω := (faceValueBoxOpen_isOpen below z ρ).measurableSet
  have hΩs : Ω ⊆ Floer.openStrip := (faceValueBox_physical_geometry below hz hρ hFit).2.2.1
  have hνΩ : ν.restrict Ω = (volume : Measure Point).restrict Ω :=
    Measure.restrict_restrict_of_subset hΩs
  have hMeasure : faceConformalMeasure side node ε = ν.withDensity d :=
    faceConformalMeasure_exact side node hε
  have hD : ∀ᵐ w ∂((volume : Measure Point).restrict Ω),
      ENNReal.ofReal ((ρ^2)⁻¹) ≤ (c • d) w := by
    filter_upwards [ae_restrict_mem hΩm] with w hw
    have ha : 0 < a w := faceSourceFactor_pos side node hε w
    have hA : a w ≤ C*ρ := hComp w hw
    have hInv : ρ⁻¹ ≤ C*(a w)⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ ha).2
      rw [mul_comm ρ⁻¹ (a w),← div_eq_mul_inv]
      exact (div_le_iff₀ hρ).2 hA
    have hReal : (ρ^2)⁻¹ ≤ C^2 * (a w)⁻¹ ^ 2 := by
      simpa only [inv_pow,mul_pow] using pow_le_pow_left₀ (inv_nonneg.mpr hρ.le) hInv 2
    change ENNReal.ofReal ((ρ^2)⁻¹) ≤ ENNReal.ofReal (C^2) * ENNReal.ofReal ((a w)⁻¹ ^ 2)
    rw [← ENNReal.ofReal_mul (sq_nonneg C)]
    exact ENNReal.ofReal_le_ofReal hReal
  have hM : ((volume : Measure Point).restrict Ω).withDensity
      (fun _ ↦ ENNReal.ofReal ((ρ^2)⁻¹)) ≤ ((volume : Measure Point).restrict Ω).withDensity (c • d) :=
    withDensity_mono hD
  rw [withDensity_const,withDensity_smul' c d ENNReal.ofReal_ne_top] at hM
  have hR : ((volume : Measure Point).restrict Ω).withDensity d =
      (faceConformalMeasure side node ε).restrict Ω := by
    rw [hMeasure, restrict_withDensity hΩm, hνΩ]
  rw [faceValueBoxAffine_map_restrict]
  calc
    ENNReal.ofReal ((ρ^2)⁻¹) • (volume : Measure Point).restrict Ω
        ≤ c • ((volume : Measure Point).restrict Ω).withDensity d := hM
    _ = c • (faceConformalMeasure side node ε).restrict Ω := by rw [hR]
    _ ≤ c • faceConformalMeasure side node ε := by
      refine Measure.le_iff'.2 (fun s ↦ ?_)
      have hle : (faceConformalMeasure side node ε).restrict Ω s ≤
          faceConformalMeasure side node ε s :=
        (Measure.le_iff'.1 Measure.restrict_le_self) s
      simpa only [smul_apply,smul_eq_mul] using mul_le_mul_right hle c

/-- info: 'JainFirst.Unconditional.DiscNonlinear.faceValueBoxAffine_map_le_conformalMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms faceValueBoxAffine_map_le_conformalMeasure

end JainFirst.Unconditional.DiscNonlinear
