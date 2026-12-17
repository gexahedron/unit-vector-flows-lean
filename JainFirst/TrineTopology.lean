module

public import JainFirst.TrineLagrangian
public import TauCeti.Geometry.Manifold.Instances.Stiefel.SpecialOrthogonal
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Topology.Algebra.OrthogonalGroup
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# The topology of the trine level

Gram--Schmidt on the first two entries of a trine gives a smooth orthonormal pair.
Its inverse forms the vectors at angles of 120 and 240 degrees to the first
vector in the plane of the pair. The standard cross-product completion
identifies the space of pairs with the rotation group.
-/

public noncomputable section

open Metric Matrix TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

namespace JainFirst

private abbrev TwoFrame := stiefel Vec3 2

private abbrev rootThree : ℝ := Real.sqrt 3

private theorem rootThree_ne_zero : rootThree ≠ 0 := by positivity

private theorem sq_rootThree : rootThree ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private theorem trineSum (p : TrineLevel) :
    (p.val.1 : Vec3) + (p.val.2.1 : Vec3) + (p.val.2.2 : Vec3) = 0 := by
  rw [add_assoc]
  exact (trineMoment_eq_zero_iff p.val).1
    ((trineMomentCoordinates_eq_zero_iff p.val).1 p.property)

private theorem inner_trinePair (p : TrineLevel) :
    ⟪(p.val.1 : Vec3), (p.val.2.1 : Vec3)⟫ = -(1 / 2) :=
  inner_eq_of_unit_add_add_eq_zero
    (mem_sphere_zero_iff_norm.mp p.val.1.property)
    (mem_sphere_zero_iff_norm.mp p.val.2.1.property)
    (mem_sphere_zero_iff_norm.mp p.val.2.2.property)
    (trineSum p)

private def trinePerp (p : TrineLevel) : Vec3 :=
  rootThree⁻¹ • ((p.val.1 : Vec3) + (2 : ℝ) • (p.val.2.1 : Vec3))

private theorem norm_trinePerp (p : TrineLevel) : ‖trinePerp p‖ = 1 := by
  have hx := mem_sphere_zero_iff_norm.mp p.val.1.property
  have hy := mem_sphere_zero_iff_norm.mp p.val.2.1.property
  have hsq : ‖(p.val.1 : Vec3) + (2 : ℝ) • (p.val.2.1 : Vec3)‖ ^ 2 = 3 := by
    rw [norm_add_sq_real, real_inner_smul_right, inner_trinePair, norm_smul, hx, hy]
    norm_num
  have hnorm : ‖(p.val.1 : Vec3) + (2 : ℝ) • (p.val.2.1 : Vec3)‖ = rootThree :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hsq)
  rw [trinePerp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hnorm]
  exact inv_mul_cancel₀ rootThree_ne_zero

private theorem inner_trinePerp (p : TrineLevel) : ⟪(p.val.1 : Vec3), trinePerp p⟫ = 0 := by
  have hx := mem_sphere_zero_iff_norm.mp p.val.1.property
  rw [trinePerp, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_smul_right, hx, inner_trinePair]
  norm_num

private def frameOfTrine (p : TrineLevel) : TwoFrame :=
  ⟨![(p.val.1 : Vec3), trinePerp p], mem_stiefel_two_iff.mpr
    ⟨mem_sphere_zero_iff_norm.mp p.val.1.property, norm_trinePerp p, inner_trinePerp p⟩⟩

private theorem norm_smul_add_smul_of_frame (f : TwoFrame) (a b : ℝ)
    (h : a ^ 2 + b ^ 2 = 1) : ‖a • f.val 0 + b • f.val 1‖ = 1 := by
  obtain ⟨hx, hy, hxy⟩ := mem_stiefel_two_iff.mp f.property
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_add_sq_real,
    real_inner_smul_left, real_inner_smul_right, hxy, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, hx, hy]
  simpa only [mul_zero, mul_one, add_zero, sq_abs] using h

private def frameSecond (f : TwoFrame) : Vec3 :=
  (-(1 / 2) : ℝ) • f.val 0 + (rootThree / 2) • f.val 1

private def frameThird (f : TwoFrame) : Vec3 :=
  -(f.val 0 + frameSecond f)

private theorem norm_frameSecond (f : TwoFrame) : ‖frameSecond f‖ = 1 :=
  norm_smul_add_smul_of_frame f _ _ (by nlinarith [sq_rootThree])

private theorem norm_frameThird (f : TwoFrame) : ‖frameThird f‖ = 1 := by
  have heq : frameThird f = (-(1 / 2) : ℝ) • f.val 0 + (-(rootThree / 2)) • f.val 1 := by
    unfold frameThird frameSecond
    module
  rw [heq]
  exact norm_smul_add_smul_of_frame f _ _ (by nlinarith [sq_rootThree])

private def trineOfFrame (f : TwoFrame) : TrineLevel := by
  let x : UnitSphere := ⟨f.val 0, mem_sphere_zero_iff_norm.mpr
    ((mem_stiefel_two_iff.mp f.property).1)⟩
  let y : UnitSphere := ⟨frameSecond f, mem_sphere_zero_iff_norm.mpr (norm_frameSecond f)⟩
  let z : UnitSphere := ⟨frameThird f, mem_sphere_zero_iff_norm.mpr (norm_frameThird f)⟩
  refine ⟨(x, y, z), ?_⟩
  apply (trineMomentCoordinates_eq_zero_iff _).2
  apply (trineMoment_eq_zero_iff _).2
  change f.val 0 + (frameSecond f + -(f.val 0 + frameSecond f)) = 0
  rw [← add_assoc, add_neg_cancel]

private theorem frameSecond_frameOfTrine (p : TrineLevel) :
    frameSecond (frameOfTrine p) = (p.val.2.1 : Vec3) := by
  change (-(1 / 2) : ℝ) • (p.val.1 : Vec3) + (rootThree / 2) • trinePerp p = _
  have hr : rootThree / 2 * rootThree⁻¹ = 1 / 2 := by field_simp [rootThree_ne_zero]
  rw [trinePerp, smul_smul, hr]
  module

private theorem trinePerp_trineOfFrame (f : TwoFrame) :
    trinePerp (trineOfFrame f) = f.val 1 := by
  change rootThree⁻¹ • (f.val 0 + (2 : ℝ) • frameSecond f) = f.val 1
  have hy : f.val 0 + (2 : ℝ) • frameSecond f = rootThree • f.val 1 := by
    unfold frameSecond
    module
  rw [hy, smul_smul, inv_mul_cancel₀ rootThree_ne_zero, one_smul]

private theorem trineOfFrame_frameOfTrine (p : TrineLevel) :
    trineOfFrame (frameOfTrine p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> apply Subtype.ext
    · exact frameSecond_frameOfTrine p
    · change -((p.val.1 : Vec3) + frameSecond (frameOfTrine p)) = (p.val.2.2 : Vec3)
      rw [frameSecond_frameOfTrine]
      exact (eq_neg_of_add_eq_zero_right (trineSum p)).symm

private theorem frameOfTrine_trineOfFrame (f : TwoFrame) :
    frameOfTrine (trineOfFrame f) = f := by
  apply Subtype.ext
  funext i
  fin_cases i
  · rfl
  · exact trinePerp_trineOfFrame f

local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "Iₛ" => 𝓘(ℝ, Fin (2 * Module.finrank ℝ Vec3 - Nat.choose (2 + 1) 2) → ℝ)

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩

private theorem contMDiff_frameOfTrine : ContMDiff Iₜ Iₛ ∞ frameOfTrine := by
  have h := isLagrangianEmbedding_trineLevel.isSmoothEmbedding.contMDiff
  have hx : ContMDiff Iₜ 𝓘(ℝ, Vec3) ∞ (fun p : TrineLevel => (p.val.1 : Vec3)) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp h)
  have hy : ContMDiff Iₜ 𝓘(ℝ, Vec3) ∞ (fun p : TrineLevel => (p.val.2.1 : Vec3)) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp (contMDiff_snd.comp h))
  unfold frameOfTrine
  refine ContMDiff.codRestrict_stiefel (contMDiff_pi_module_iff.2 fun i => ?_) _
  fin_cases i
  · exact hx
  · exact (contMDiff_const (I' := 𝓘(ℝ)) (c := rootThree⁻¹)).smul
      (hx.add ((contMDiff_const (I' := 𝓘(ℝ)) (c := (2 : ℝ))).smul hy))

private theorem contMDiff_trineOfFrame : ContMDiff Iₛ Iₜ ∞ trineOfFrame := by
  apply (isLagrangianEmbedding_trineLevel.isSmoothEmbedding.contMDiff_iff_comp).2
  have h (L : (Fin 2 → Vec3) →L[ℝ] Vec3) :
      ContMDiff Iₛ 𝓘(ℝ, Vec3) ∞ (fun f : TwoFrame => L f.val) :=
    L.contMDiff.comp (contMDiff_coe_stiefel Vec3 2)
  have hx : ContMDiff Iₛ 𝓘(ℝ, Vec3) ∞ (fun f : TwoFrame => f.val 0) :=
    h (ContinuousLinearMap.proj 0)
  have hv : ContMDiff Iₛ 𝓘(ℝ, Vec3) ∞ (fun f : TwoFrame => f.val 1) :=
    h (ContinuousLinearMap.proj 1)
  have hy : ContMDiff Iₛ 𝓘(ℝ, Vec3) ∞ frameSecond := by
    unfold frameSecond
    exact ((contMDiff_const (I' := 𝓘(ℝ)) (c := (-(1 / 2) : ℝ))).smul hx).add
      ((contMDiff_const (I' := 𝓘(ℝ)) (c := rootThree / 2)).smul hv)
  have hz : ContMDiff Iₛ 𝓘(ℝ, Vec3) ∞ frameThird := by
    unfold frameThird
    exact (hx.add hy).neg
  unfold trineOfFrame
  exact (hx.codRestrict_sphere _).prodMk
    ((hy.codRestrict_sphere _).prodMk (hz.codRestrict_sphere _))

/-- The ordered trine is diffeomorphic to the space of orthonormal two-frames. -/
def trineDiffeomorphStiefel : TrineLevel ≃ₘ⟮Iₜ, Iₛ⟯ stiefel Vec3 2 where
  toFun := frameOfTrine
  invFun := trineOfFrame
  left_inv := trineOfFrame_frameOfTrine
  right_inv := frameOfTrine_trineOfFrame
  contMDiff_toFun := contMDiff_frameOfTrine
  contMDiff_invFun := contMDiff_trineOfFrame

/-- The ordered trine is homeomorphic to the space of orthonormal two-frames. -/
def trineHomeomorphStiefel : TrineLevel ≃ₜ stiefel Vec3 2 :=
  trineDiffeomorphStiefel.toHomeomorph

/-- Cross-product completion of the frame identifies the ordered trine with `SO(3)`. -/
def trineHomeomorphSO3 : TrineLevel ≃ₜ specialOrthogonalGroup (Fin 3) ℝ :=
  trineHomeomorphStiefel.trans stiefelTwoHomeomorphSpecialOrthogonalGroup

/-- The rotation matrix has the Gram--Schmidt vectors as its first two columns. -/
theorem coe_trineHomeomorphSO3_apply (p : TrineLevel) :
    (trineHomeomorphSO3 p : Matrix (Fin 3) (Fin 3) ℝ) =
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (WithLp.ofLp (p.val.1 : Vec3))
        (WithLp.ofLp ((Real.sqrt 3)⁻¹ • ((p.val.1 : Vec3) + (2 : ℝ) • (p.val.2.1 : Vec3)))) := by
  exact coe_stiefelTwoHomeomorphSpecialOrthogonalGroup_apply (frameOfTrine p)

/-- The trine is path-connected by its identification with the rotation group. -/
instance trineLevelPathConnectedSpace : PathConnectedSpace TrineLevel :=
  trineHomeomorphSO3.symm.pathConnectedSpace

end JainFirst
