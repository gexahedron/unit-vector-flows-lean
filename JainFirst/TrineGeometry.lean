module

public import JainFirst.SphereIntersection
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.Linarith

/-!
# Infinitesimal rotations of a trine

A rotation of three-space has velocity `a × x` at a vector `x`, where `a` is the
rotation axis with its angular speed. Two vectors of a trine determine this axis
if both velocities vanish.
-/

public section

open Metric Matrix WithLp

namespace JainFirst

private theorem dotProduct_self_unitSphere (x : UnitSphere) :
    ofLp (x : Vec3) ⬝ᵥ ofLp (x : Vec3) = 1 := by
  have hx := real_inner_self_eq_norm_sq (x : Vec3)
  rw [mem_sphere_zero_iff_norm.mp x.property, one_pow,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hx
  exact hx

private theorem axis_eq_smul_of_cross_eq_zero (a : Fin 3 → ℝ) (x : UnitSphere)
    (ha : a ⨯₃ ofLp (x : Vec3) = 0) :
    a = (a ⬝ᵥ ofLp (x : Vec3)) • ofLp (x : Vec3) := by
  have h := congrArg (fun b => b ⨯₃ ofLp (x : Vec3)) ha
  rw [cross_cross_eq_smul_sub_smul, dotProduct_self_unitSphere, one_smul] at h
  simp only [map_zero, LinearMap.zero_apply] at h
  exact (sub_eq_zero.mp h).symm

/-- The first two vectors of a trine have no common nonzero rotation axis. -/
theorem axis_eq_zero_of_trine (a : Fin 3 → ℝ) (x y z : UnitSphere)
    (hxyz : (x : Vec3) + (y : Vec3) + (z : Vec3) = 0)
    (hx : a ⨯₃ ofLp (x : Vec3) = 0) (hy : a ⨯₃ ofLp (y : Vec3) = 0) :
    a = 0 := by
  let u := ofLp (x : Vec3)
  let v := ofLp (y : Vec3)
  have huv : u ⬝ᵥ v = -(1 / 2) := by
    rw [dotProduct_comm u v]
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      inner_eq_of_unit_add_add_eq_zero
        (mem_sphere_zero_iff_norm.mp x.property)
        (mem_sphere_zero_iff_norm.mp y.property)
        (mem_sphere_zero_iff_norm.mp z.property) hxyz
  have hvu : v ⬝ᵥ u = -(1 / 2) := (dotProduct_comm _ _).trans huv
  have hau : a = (a ⬝ᵥ u) • u := axis_eq_smul_of_cross_eq_zero a x hx
  have hav : a = (a ⬝ᵥ v) • v := axis_eq_smul_of_cross_eq_zero a y hy
  have h₁ : a ⬝ᵥ v = (a ⬝ᵥ u) * (-(1 / 2)) := by
    conv_lhs => rw [hau]
    rw [smul_dotProduct, smul_eq_mul, huv]
  have h₂ : a ⬝ᵥ u = (a ⬝ᵥ v) * (-(1 / 2)) := by
    conv_lhs => rw [hav]
    rw [smul_dotProduct, smul_eq_mul, hvu]
  have ha : a ⬝ᵥ u = 0 := by linarith
  exact hau.trans (by rw [ha, zero_smul])

end JainFirst
