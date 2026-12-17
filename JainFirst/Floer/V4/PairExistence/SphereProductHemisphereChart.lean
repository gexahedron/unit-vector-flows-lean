module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-! Exact ambient tangent coordinates determine nearby sphere-product points. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

variable (D : Type) [Fintype D]

local notation "P" => (D → UnitSphere)
local notation "A" => (D → Vec3)
local notation "Iₛ" => sphereProductModel D
local notation "dι" => mfderiv Iₛ 𝓘(ℝ, A) (sphereProductInclusion D)

/-- At a sphere-product point these are the literal componentwise orthogonal projections
onto the tangent spaces. The formula is a smooth linear-map family in the ambient centre. -/
def sphereProductRadialProjection (x : A) : A →L[ℝ] A :=
  ContinuousLinearMap.pi fun d ↦
    ((ContinuousLinearMap.id ℝ Vec3) - (innerSL ℝ (x d)).smulRight (x d)).comp
      (ContinuousLinearMap.proj d)

omit [Fintype D] in
@[simp] theorem sphereProductRadialProjection_apply (x y : A) (d : D) :
    sphereProductRadialProjection D x y d =
      y d - inner ℝ (x d) (y d) • x d := by
  rfl

theorem contDiff_sphereProductRadialProjection_apply :
    ContDiff ℝ ∞ (fun q : A × A ↦ sphereProductRadialProjection D q.1 q.2) := by
  apply contDiff_pi.2
  intro d
  simp only [sphereProductRadialProjection_apply]
  let e : A →L[ℝ] Vec3 := ContinuousLinearMap.proj d
  have h₁ := e.contDiff.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : A × A → A))
  have h₂ := e.contDiff.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : A × A → A))
  exact h₂.sub ((h₁.inner ℝ h₂).smul h₁)

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩

/-- The projection takes values in the range of the actual product inclusion derivative. -/
theorem exists_sphereProductRadialProjection_preimage (x : P) (y : A) :
    ∃ v : TangentSpace Iₛ x,
      dι x v = sphereProductRadialProjection D (sphereProductInclusion D x) y := by
  let x' := sphereProductInclusion D x
  let g := sphereProductRadialProjection D x' y
  have hg (d : D) : g d ∈ (ℝ ∙ (x d : Vec3))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hnorm : ‖(x d : Vec3)‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using (x d).property
    change inner ℝ (x d : Vec3) (sphereProductRadialProjection D x' y d) = 0
    rw [sphereProductRadialProjection_apply]
    change inner ℝ (x d : Vec3)
        (y d - inner ℝ (x d : Vec3) (y d) • (x d : Vec3)) = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm]
    simp
  have hv (d : D) : ∃ v : TangentSpace (𝓡 2) (x d),
      mvfderiv (𝓡 2) ((↑) : UnitSphere → Vec3) (x d) v = g d := by
    have h := hg d
    rw [← range_mvfderiv_subtypeVal (n := 2) (x d)] at h
    exact h
  choose v hv using hv
  refine ⟨v, funext fun d ↦ ?_⟩
  rw [sphereProductInclusion_mfderiv_apply]
  exact hv d

/-- The projection acts as the identity on the literal target tangent image. -/
theorem sphereProductRadialProjection_mfderiv (x : P) (v : TangentSpace Iₛ x) :
    sphereProductRadialProjection D (sphereProductInclusion D x) (dι x v) = dι x v := by
  funext d
  rw [sphereProductRadialProjection_apply, sphereProductInclusion_mfderiv_apply]
  change _ - inner ℝ (x d : Vec3) _ • (x d : Vec3) = _
  rw [inner_coe_mvfderiv_subtypeVal_sphere, zero_smul, sub_zero]

omit [Fintype D] in
private theorem sphere_inner_pos_of_near (x y : UnitSphere)
    (hxy : ‖(y : Vec3) - (x : Vec3)‖ < 1) : 0 < inner ℝ (x : Vec3) (y : Vec3) := by
  have hxn : ‖(x : Vec3)‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
  have hyn : ‖(y : Vec3)‖ = 1 := mem_sphere_zero_iff_norm.1 y.property
  have h := norm_sub_sq_real (y : Vec3) (x : Vec3)
  rw [hxn, hyn, real_inner_comm] at h
  have hsq : ‖(y : Vec3) - x‖ ^ 2 < 1 := by nlinarith [norm_nonneg ((y : Vec3) - x)]
  linarith

omit [Fintype D] in
private theorem sphere_eq_of_orthogonal_projection_eq (x y z : UnitSphere)
    (hy : ‖(y : Vec3) - (x : Vec3)‖ < 1) (hz : ‖(z : Vec3) - (x : Vec3)‖ < 1)
    (h : (y : Vec3) - inner ℝ (x : Vec3) (y : Vec3) • (x : Vec3) =
      (z : Vec3) - inner ℝ (x : Vec3) (z : Vec3) • (x : Vec3)) : y = z := by
  have hY := sphere_inner_pos_of_near x y hy
  have hZ := sphere_inner_pos_of_near x z hz
  have hyn : ‖(y : Vec3)‖ = 1 := mem_sphere_zero_iff_norm.1 y.property
  have hzn : ‖(z : Vec3)‖ = 1 := mem_sphere_zero_iff_norm.1 z.property
  have hnormal : (y : Vec3) - (z : Vec3) =
      (inner ℝ (x : Vec3) (y : Vec3) - inner ℝ (x : Vec3) (z : Vec3)) • (x : Vec3) := by
    calc
      _ = ((y : Vec3) - inner ℝ (x : Vec3) (y : Vec3) • (x : Vec3) -
          ((z : Vec3) - inner ℝ (x : Vec3) (z : Vec3) • (x : Vec3))) +
          (inner ℝ (x : Vec3) (y : Vec3) - inner ℝ (x : Vec3) (z : Vec3)) • (x : Vec3) := by
        rw [sub_smul]
        abel
      _ = _ := by rw [h, sub_self, zero_add]
  have hs : inner ℝ ((y : Vec3) - (z : Vec3)) ((y : Vec3) + (z : Vec3)) = 0 := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm (z : Vec3) (y : Vec3),
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hyn, hzn]
    ring
  rw [hnormal, real_inner_smul_left, inner_add_right] at hs
  have he := (mul_eq_zero.1 hs).resolve_right (ne_of_gt (add_pos hY hZ))
  rw [he, zero_smul] at hnormal
  exact Subtype.ext (sub_eq_zero.mp hnormal)

omit [Fintype D] in
/-- When all components stay in their centre hemispheres, equality of the tangential
projections gives equality of the actual sphere-product points. -/
theorem sphereProduct_eq_of_radialProjection_eq (x y z : P)
    (hy : ∀ d, ‖(y d : Vec3) - (x d : Vec3)‖ < 1)
    (hz : ∀ d, ‖(z d : Vec3) - (x d : Vec3)‖ < 1)
    (h : sphereProductRadialProjection D (sphereProductInclusion D x) (sphereProductInclusion D y) =
      sphereProductRadialProjection D (sphereProductInclusion D x) (sphereProductInclusion D z)) :
    y = z := by
  funext d
  apply sphere_eq_of_orthogonal_projection_eq (x d) (y d) (z d) (hy d) (hz d)
  simpa only [sphereProductRadialProjection_apply, sphereProductInclusion] using congrFun h d

end JainFirst.Floer.V4
