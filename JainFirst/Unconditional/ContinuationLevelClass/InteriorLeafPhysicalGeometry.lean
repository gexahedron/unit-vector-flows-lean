module

public import JainFirst.Unconditional.ContinuationLevelClass.InteriorClippedSupportReadback
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorNativeCircleCoordinates
import all JainFirst.Unconditional.ContinuationLevelClass.InteriorClippedSupportReadback
import Mathlib.Tactic.Linarith

/-! A positive surgery radius and the true signed native rescaling
are affine identifications of the same physical centre. Both native
vertical margins are large in that actual scale. -/

@[expose] public noncomputable section

open Complex Filter Metric Set Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "L" => Complex.equivRealProdCLM

theorem interiorPhysicalRadius_eq_native_norm (c z : ℂ) :
    interiorPhysicalRadius c.re c.im (L z) = ‖z-c‖ := by
  change ‖(↑(z.re-c.re):ℂ) + (↑(z.im-c.im):ℂ)*Complex.I‖ = _
  rw [← Complex.sub_re,← Complex.sub_im,Complex.re_add_im]

theorem native_physical_radius_at_signed_scale (c : ℂ) (r : ℝ) (z : ℂ) :
    interiorPhysicalRadius c.re c.im (L (c+(r:ℂ)*z)) = |r| * ‖z‖ := by
  rw [interiorPhysicalRadius_eq_native_norm,add_sub_cancel_left,norm_mul,norm_real,Real.norm_eq_abs]

theorem nativeCircleWrite_mul_signed_ratio (c : ℂ) {d : ℝ} (hd : d ≠ 0)
    (r : ℝ) (z : ℂ) :
    nativeCircleWrite c.re c.im d ((↑(r/d):ℂ)*z) = L (c+(r:ℂ)*z) := by
  apply Prod.ext
  · change c.re + d * ((↑(r/d):ℂ)*z).re = (c+(r:ℂ)*z).re
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [← mul_assoc,mul_comm d,div_mul_cancel₀ _ hd]
  · change c.im + d * ((↑(r/d):ℂ)*z).im = (c+(r:ℂ)*z).im
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    rw [← mul_assoc,mul_comm d,div_mul_cancel₀ _ hd]

theorem native_plane_scale_eventually_fits_true_edges {c : ℕ → ℂ} {r : ℕ → ℝ}
    (hR : ∀ᶠ n in atTop, r n ≠ 0)
    (hC : Tendsto (fun n ↦ (c n).im / |r n|) atTop atTop ∧
      Tendsto (fun n ↦ (1-(c n).im) / |r n|) atTop atTop) (B : ℝ) :
    ∀ᶠ n in atTop, (B * |r n| < (c n).im) ∧ ((c n).im+B * |r n| < 1) := by
  filter_upwards [hR,hC.1.eventually_gt_atTop B,hC.2.eventually_gt_atTop B] with n hn hl hu
  refine ⟨(lt_div_iff₀ (abs_pos.2 hn)).1 hl,?_⟩
  have h := (lt_div_iff₀ (abs_pos.2 hn)).1 hu
  linarith

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.interiorPhysicalRadius_eq_native_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.interiorPhysicalRadius_eq_native_norm
/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.native_physical_radius_at_signed_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.native_physical_radius_at_signed_scale
/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.nativeCircleWrite_mul_signed_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.nativeCircleWrite_mul_signed_ratio
/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.native_plane_scale_eventually_fits_true_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.native_plane_scale_eventually_fits_true_edges
