module

public import JainFirst.Floer.BoundaryScaleCayleyReadback
import all JainFirst.Floer.BoundaryScaleDiscCap
import all TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# The finite closed Cayley lens of an actual boundary-scale patch

A finite normalized half-disc is exactly a closed lens in the compact
Cayley coordinate. Its inverse map is continuous even at the real
boundary. A boundary radius cannot contain the pole, and the actual
labelled real line is recovered at every boundary point of the lens.
-/

public noncomputable section

open Complex Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Floer

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

/-- The closed normalized source window in its compact Cayley coordinate. -/
@[expose] def boundaryScaleLens (R : ℝ) : Set closedDisc :=
  {w | ‖1 + w.val‖ ≤ R * ‖1 - w.val‖}

/-- The closed exterior overlaps the lens along the genuine radius circle. -/
@[expose] def boundaryScaleExterior (R : ℝ) : Set closedDisc :=
  {w | R * ‖1 - w.val‖ ≤ ‖1 + w.val‖}

theorem isClosed_boundaryScaleLens (R : ℝ) : IsClosed (boundaryScaleLens R) :=
  isClosed_le (by fun_prop) (by fun_prop)

theorem isClosed_boundaryScaleExterior (R : ℝ) : IsClosed (boundaryScaleExterior R) :=
  isClosed_le (by fun_prop) (by fun_prop)

theorem boundaryScaleLens_mono {r R : ℝ} (h : r ≤ R) : boundaryScaleLens r ⊆ boundaryScaleLens R :=
  fun w hw ↦ hw.trans (mul_le_mul_of_nonneg_right h (norm_nonneg (1 - w.val)))

/-- No finite affine radius reaches the point at infinity. -/
theorem boundaryScaleLens_ne_one {R : ℝ} {w : closedDisc} (hw : w ∈ boundaryScaleLens R) : w.val ≠ 1 := by
  intro e
  change ‖1 + w.val‖ ≤ R * ‖1 - w.val‖ at hw
  rw [e] at hw
  norm_num at hw

/-- Strictly separated radial scales have no shared point on the inner and
outer closed regions. -/
theorem disjoint_boundaryScaleLens_exterior {r R : ℝ} (hrR : r < R) :
    Disjoint (boundaryScaleLens r) (boundaryScaleExterior R) := by
  rw [Set.disjoint_left]
  intro w hi ho
  have hw : 0 < ‖1 - w.val‖ := norm_pos_iff.2 (sub_ne_zero.mpr (Ne.symm (boundaryScaleLens_ne_one hi)))
  exact (mul_lt_mul_of_pos_right hrR hw).not_ge (ho.trans hi)

/-- The literal inverse Cayley coordinate on the retained finite window. -/
def boundaryScaleLensRead (R : ℝ) : C(boundaryScaleLens R, ℂ) :=
  ⟨fun w ↦ Complex.I * (1 + w.val.val) / (1 - w.val.val),
    (continuous_const.mul (continuous_const.add (continuous_subtype_val.comp continuous_subtype_val))).div
      (continuous_const.sub (continuous_subtype_val.comp continuous_subtype_val))
      (fun w ↦ sub_ne_zero.mpr (Ne.symm (boundaryScaleLens_ne_one w.property)))⟩

/-- The readback lies in the same closed half-plane as `boundaryAffine`. -/
theorem boundaryScaleLensRead_halfPlane (R : ℝ) (w : boundaryScaleLens R) :
    boundaryScaleLensRead R w ∈ boundaryHalfPlane :=
  bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff.mapsTo
    ⟨w.val.property, boundaryScaleLens_ne_one w.property⟩

theorem boundaryScaleLensRead_norm_le (R : ℝ) (w : boundaryScaleLens R) :
    ‖boundaryScaleLensRead R w‖ ≤ R := by
  have hd : 0 < ‖1 - w.val.val‖ := norm_pos_iff.2 (sub_ne_zero.mpr (Ne.symm (boundaryScaleLens_ne_one w.property)))
  change ‖Complex.I * (1 + w.val.val) / (1 - w.val.val)‖ ≤ R
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, div_le_iff₀ hd]
  exact w.property

theorem boundaryScaleLensRead_cayley (R : ℝ) (w : boundaryScaleLens R) :
    boundaryScaleCayley (boundaryScaleLensRead R w) (boundaryScaleLensRead_halfPlane R w) = w.val := by
  apply Subtype.ext
  rw [boundaryScaleCayley_coe]
  exact (sub_I_div_add_I_inverse (boundaryScaleLens_ne_one w.property)).2

theorem boundaryScaleLensRead_cayley_inv (R : ℝ) {z : ℂ}
    (hz : z ∈ boundaryHalfPlane) (hzR : ‖z‖ ≤ R) :
    boundaryScaleLensRead R ⟨boundaryScaleCayley z hz, by
      change ‖1 + (boundaryScaleCayley z hz).val‖ ≤ R * ‖1 - (boundaryScaleCayley z hz).val‖
      rw [boundaryScaleCayley_radius z hz]
      exact mul_le_mul_of_nonneg_right hzR (norm_nonneg _)⟩ = z := by
  change Complex.I * (1 + (boundaryScaleCayley z hz).val) / (1 - (boundaryScaleCayley z hz).val) = z
  rw [boundaryScaleCayley_coe]
  exact I_mul_one_add_sub_I_div_add_I_div_one_sub (add_I_ne_zero_of_im_nonneg hz)

/-- A point on the boundary of the actual closing disc is read at a real
half-plane point, so each original (t=0) or (t=1) label is retained. -/
theorem boundaryScaleLensRead_im_zero (R : ℝ) (w : boundaryScaleLens R) (hw : w.val.val ∈ discBoundary) :
    (boundaryScaleLensRead R w).im = 0 := by
  let z := boundaryScaleLensRead R w
  have hz : 0 ≤ z.im := boundaryScaleLensRead_halfPlane R w
  by_contra hb
  have hp : 0 < z.im := lt_of_le_of_ne hz (Ne.symm hb)
  have H := (norm_sub_I_div_add_I_lt_one_iff (add_I_ne_zero_of_im_nonneg hz)).2 hp
  have he : (z - Complex.I) / (z + Complex.I) = w.val.val := by
    rw [← boundaryScaleCayley_coe z hz, boundaryScaleLensRead_cayley R w]
  rw [he, mem_sphere_zero_iff_norm.1 hw] at H
  exact (lt_irrefl _) H

end JainFirst.Floer
