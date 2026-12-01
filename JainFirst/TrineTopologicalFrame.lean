module

public import JainFirst.TrineTopologicalCore
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Frame
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! A purely topological trine-to-rotation homeomorphism. The intermediate
orthonormal-pair carrier uses only norm and inner-product equations; no
regular-level atlas, smooth embedding, or Lagrangian theorem is imported. -/

public noncomputable section

open Metric Matrix WithLp TauCeti
open scoped RealInnerProductSpace

namespace JainFirst

abbrev TrineTopologicalFrame :=
  {f : Fin 2 → Vec3 // ‖f 0‖ = 1 ∧ ‖f 1‖ = 1 ∧ ⟪f 0, f 1⟫ = 0}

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
    (mem_sphere_zero_iff_norm.mp p.val.2.2.property) (trineSum p)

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

private def frameOfTrine (p : TrineLevel) : TrineTopologicalFrame :=
  ⟨![(p.val.1 : Vec3), trinePerp p],
    ⟨mem_sphere_zero_iff_norm.mp p.val.1.property, norm_trinePerp p, inner_trinePerp p⟩⟩

private theorem norm_smul_add_smul_of_frame (f : TrineTopologicalFrame) (a b : ℝ)
    (h : a ^ 2 + b ^ 2 = 1) : ‖a • f.val 0 + b • f.val 1‖ = 1 := by
  obtain ⟨hx, hy, hxy⟩ := f.property
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_add_sq_real,
    real_inner_smul_left, real_inner_smul_right, hxy, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, hx, hy]
  simpa only [mul_zero, mul_one, add_zero, sq_abs] using h

private def frameSecond (f : TrineTopologicalFrame) : Vec3 :=
  (-(1 / 2) : ℝ) • f.val 0 + (rootThree / 2) • f.val 1

private def frameThird (f : TrineTopologicalFrame) : Vec3 :=
  -(f.val 0 + frameSecond f)

private theorem norm_frameSecond (f : TrineTopologicalFrame) : ‖frameSecond f‖ = 1 :=
  norm_smul_add_smul_of_frame f _ _ (by nlinarith [sq_rootThree])

private theorem norm_frameThird (f : TrineTopologicalFrame) : ‖frameThird f‖ = 1 := by
  have heq : frameThird f = (-(1 / 2) : ℝ) • f.val 0 + (-(rootThree / 2)) • f.val 1 := by
    unfold frameThird frameSecond
    module
  rw [heq]
  exact norm_smul_add_smul_of_frame f _ _ (by nlinarith [sq_rootThree])

private def trineOfFrame (f : TrineTopologicalFrame) : TrineLevel := by
  let x : UnitSphere := ⟨f.val 0, mem_sphere_zero_iff_norm.mpr f.property.1⟩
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

private theorem trinePerp_trineOfFrame (f : TrineTopologicalFrame) :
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

private theorem frameOfTrine_trineOfFrame (f : TrineTopologicalFrame) :
    frameOfTrine (trineOfFrame f) = f := by
  apply Subtype.ext
  funext i
  fin_cases i
  · rfl
  · exact trinePerp_trineOfFrame f

/-- The actual native trine is homeomorphic to its elementary orthonormal-pair model. -/
def trineHomeomorphTopologicalFrame : TrineLevel ≃ₜ TrineTopologicalFrame where
  toFun := frameOfTrine
  invFun := trineOfFrame
  left_inv := trineOfFrame_frameOfTrine
  right_inv := frameOfTrine_trineOfFrame
  continuous_toFun := by
    have hx : Continuous (fun p : TrineLevel => (p.val.1 : Vec3)) :=
      continuous_subtype_val.comp continuous_subtype_val.fst
    have hy : Continuous (fun p : TrineLevel => (p.val.2.1 : Vec3)) :=
      continuous_subtype_val.comp continuous_subtype_val.snd.fst
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact hx
    · exact (hx.add (hy.const_smul (2 : ℝ))).const_smul rootThree⁻¹
  continuous_invFun := by
    have hx : Continuous (fun f : TrineTopologicalFrame => f.val 0) :=
      (continuous_apply 0).comp continuous_subtype_val
    have hv : Continuous (fun f : TrineTopologicalFrame => f.val 1) :=
      (continuous_apply 1).comp continuous_subtype_val
    have hy : Continuous frameSecond := by
      unfold frameSecond
      exact (hx.const_smul (-(1 / 2) : ℝ)).add (hv.const_smul (rootThree / 2))
    have hz : Continuous frameThird := (hx.add hy).neg
    exact ((hx.subtype_mk _).prodMk ((hy.subtype_mk _).prodMk (hz.subtype_mk _))).subtype_mk _

private theorem frame_euclidean_iff (f : Fin 2 → Vec3) :
    (‖f 0‖ = 1 ∧ ‖f 1‖ = 1 ∧ ⟪f 0, f 1⟫ = 0) ↔
    (ofLp (f 0) ⬝ᵥ ofLp (f 0) = 1 ∧ ofLp (f 1) ⬝ᵥ ofLp (f 1) = 1 ∧
      ofLp (f 0) ⬝ᵥ ofLp (f 1) = 0) := by
  have h (x : Vec3) : ofLp x ⬝ᵥ ofLp x = ‖x‖ ^ 2 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      real_inner_self_eq_norm_sq x
  rw [h, h]
  have h01 : ⟪f 0, f 1⟫ = ofLp (f 0) ⬝ᵥ ofLp (f 1) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact dotProduct_comm _ _
  rw [h01]
  simp only [pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- Cross-product completion identifies the elementary pair model with actual SO(3). -/
def topologicalFrameHomeomorphSO3 :
    TrineTopologicalFrame ≃ₜ specialOrthogonalGroup (Fin 3) ℝ where
  toFun v := ⟨TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (ofLp (v.1 0)) (ofLp (v.1 1)),
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.2 ((frame_euclidean_iff v.1).1 v.2)⟩
  invFun A := ⟨![toLp 2 ((A : Matrix (Fin 3) (Fin 3) ℝ).col 0),
      toLp 2 ((A : Matrix (Fin 3) (Fin 3) ℝ).col 1)], by
    have h := col_dotProduct_col_of_mem_orthogonalGroup A.2.1
    apply (frame_euclidean_iff _).2
    exact ⟨by simpa using h 0 0, by simpa using h 1 1, by simpa using h 0 1⟩⟩
  left_inv v := by
    ext1
    funext i
    fin_cases i <;> simp
  right_inv A := Subtype.ext (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero_col_one A.2)
  continuous_toFun := by
    have hv (i : Fin 2) : Continuous fun v : TrineTopologicalFrame ↦ ofLp (v.1 i) :=
      (PiLp.continuous_ofLp 2 _).comp ((continuous_apply i).comp continuous_subtype_val)
    exact (TauCeti.Matrix.SpecialOrthogonalGroup.continuous_ofFrame.comp
      ((hv 0).prodMk (hv 1))).subtype_mk _
  continuous_invFun := by
    have hA (j : Fin 3) : Continuous fun A : specialOrthogonalGroup (Fin 3) ℝ ↦
        toLp 2 ((A : Matrix (Fin 3) (Fin 3) ℝ).col j) :=
      (PiLp.continuous_toLp 2 _).comp ((continuous_apply j).comp
        (continuous_id.matrix_transpose.comp continuous_subtype_val))
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    fin_cases i
    · exact hA 0
    · exact hA 1

/-- Native trine topology using only ordinary continuity and finite vector algebra. -/
def trineTopologicalHomeomorphSO3 : TrineLevel ≃ₜ specialOrthogonalGroup (Fin 3) ℝ :=
  trineHomeomorphTopologicalFrame.trans topologicalFrameHomeomorphSO3

end JainFirst
