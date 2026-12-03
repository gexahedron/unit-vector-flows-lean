module

public import JainFirst.Floer.BoundaryScaleCayleyReadback
import all JainFirst.Floer.BoundaryScaleDiscCap
public import JainFirst.Floer.BoundaryScaleLens
import all JainFirst.Floer.BoundaryScaleLens

/-!
# The true finite cap sends a tail into the same tail

The Cayley numerator stays in place and the denominator is scaled by
the actual cutoff coefficient, lying in the unit interval. The whole
relative deformation therefore never pulls outer radial values into the
protected core.
-/

public noncomputable section

open Complex Metric Set

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

/-- At every deformation time the actual outer normalized region is
preserved, including the marked point and the terminal constant region. -/
theorem boundaryScaleDeformation_maps_exterior {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (τ : ChordInterval) (w : closedDisc) (hw : w ∈ boundaryScaleExterior r) :
    boundaryScaleDeformation hr hrR (τ,w) ∈ boundaryScaleExterior r := by
  let k := capCoefficient r R τ w
  let N := capNum k w.val
  let D := capDen k w.val
  have hD : D ≠ 0 := capDen_ne_zero hr hrR τ w
  have hk := capCoefficient_mem hrR τ w
  have hplus : 1 + N / D = 2 * (1+w.val) / D := by
    field_simp [hD]
    dsimp [N,D,capNum,capDen]
    ring
  have hminus : 1 - N / D = 2 * ((k : ℂ) * (1 - w.val)) / D := by
    field_simp [hD]
    dsimp [N,D,capNum,capDen]
    ring
  change r * ‖1 - N/D‖ ≤ ‖1 + N/D‖
  change r * ‖1 - w.val‖ ≤ ‖1 + w.val‖ at hw
  rw [hplus, hminus, norm_div, norm_div, norm_mul, norm_mul,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.1]
  have hle : r * (k * ‖1 - w.val‖) ≤ ‖1+w.val‖ := by
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hk.2) hr).trans hw
  calc
    r * (‖(2 : ℂ)‖ * (k * ‖1-w.val‖) / ‖D‖) =
        ‖(2 : ℂ)‖ * (r * (k * ‖1-w.val‖)) / ‖D‖ := by ring
    _ ≤ ‖(2 : ℂ)‖ * ‖1+w.val‖ / ‖D‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (norm_nonneg _)) (norm_nonneg _)

end JainFirst.Floer
