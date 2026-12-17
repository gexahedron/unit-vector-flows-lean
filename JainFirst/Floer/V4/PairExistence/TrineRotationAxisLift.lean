module

public import JainFirst.SphereIntersection
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp

/-!
# Rotation axes that preserve an ordered round trine

Each tangent vector to the sphere has a canonical perpendicular rotation
axis. At an ordered trine, its radial part is corrected so that a diagonal
infinitesimal rotation lifts to the same axis in all three factors.
-/

public noncomputable section

open Finset Function Matrix WithLp
open scoped BigOperators ContDiff Matrix

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local notation "R³" => (Fin 3 → ℝ)

/-- The perpendicular rotation axis, with an arbitrary prescribed radial part. -/
def sphereRotationAxis (x v : R³) (c : ℝ) : R³ := x ⨯₃ v + c • x

/-- The radial correction does not change the realized sphere tangent velocity. -/
theorem sphereRotationAxis_cross (x v : R³) (c : ℝ)
    (hx : x ⬝ᵥ x = 1) (hv : v ⬝ᵥ x = 0) :
    sphereRotationAxis x v c ⨯₃ x = v := by
  rw [sphereRotationAxis]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    cross_self, smul_zero, add_zero, cross_cross_eq_smul_sub_smul, hx, hv,
    one_smul, zero_smul, sub_zero]

/-- The radial coefficient recovered from a trine and its three velocities. -/
def trineAxisRadial (x v : Fin 3 → R³) (i : Fin 3) : ℝ :=
  (2 / 3 : ℝ) * (x i ⬝ᵥ ∑ j, x j ⨯₃ v j)

/-- The corrected rotation axis for the indicated member of the trine. -/
def trineRotationAxis (x v : Fin 3 → R³) (i : Fin 3) : R³ :=
  sphereRotationAxis (x i) (v i) (trineAxisRadial x v i)

private theorem trineAxisRadial_eq_dotProduct (x : Fin 3 → R³)
    (hx : ∀ j, x j ⬝ᵥ x j = 1)
    (hxy : ∀ j k, j ≠ k → x j ⬝ᵥ x k = -(1 / 2 : ℝ))
    (hSum : ∑ j, x j = 0) (a : R³) (i : Fin 3) :
    trineAxisRadial x (fun j ↦ a ⨯₃ x j) i = a ⬝ᵥ x i := by
  classical
  let r (j : Fin 3) := a ⬝ᵥ x j
  have htotal : ∑ j, r j = 0 := by
    change ∑ j, a ⬝ᵥ x j = 0
    rw [← dotProduct_sum, hSum, dotProduct_zero]
  have herase : ∑ j ∈ univ.erase i, r j = -r i := by
    have h := sum_erase_add (f := r) univ (mem_univ i)
    linarith
  have hrest :
      (∑ j ∈ univ.erase i, r j * (x i ⬝ᵥ x j)) = -(1 / 2 : ℝ) * (-r i) := by
    calc
      _ = ∑ j ∈ univ.erase i, -(1 / 2 : ℝ) * r j := by
        apply sum_congr rfl
        intro j hj
        rw [hxy i j (mem_erase.mp hj).1.symm, mul_comm]
      _ = _ := by rw [← mul_sum, herase]
  have hdots : (∑ j, r j * (x i ⬝ᵥ x j)) = (3 / 2 : ℝ) * r i := by
    rw [← sum_erase_add (f := fun j ↦ r j * (x i ⬝ᵥ x j)) univ (mem_univ i),
      hrest, hx i]
    ring
  have hread (j : Fin 3) :
      x i ⬝ᵥ (x j ⨯₃ (a ⨯₃ x j)) = r i - r j * (x i ⬝ᵥ x j) := by
    rw [cross_cross_eq_smul_sub_smul', hx j, one_smul, dotProduct_sub,
      dotProduct_smul, dotProduct_comm (x i) a]
    rfl
  have h : (x i ⬝ᵥ ∑ j, x j ⨯₃ (a ⨯₃ x j)) = (3 / 2 : ℝ) * r i := by
    rw [dotProduct_sum]
    simp only [hread, sum_sub_distrib, hdots, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [trineAxisRadial, h]
  change (2 / 3 : ℝ) * ((3 / 2 : ℝ) * r i) = r i
  ring

/-- On an actual diagonal rotation velocity the three lifted axes agree,
with no restriction on the chosen diagonal axis. -/
theorem trineRotationAxis_of_common_axis (x : Fin 3 → R³)
    (hx : ∀ j, x j ⬝ᵥ x j = 1)
    (hxy : ∀ j k, j ≠ k → x j ⬝ᵥ x k = -(1 / 2 : ℝ))
    (hSum : ∑ j, x j = 0) (a : R³) (i : Fin 3) :
    trineRotationAxis x (fun j ↦ a ⨯₃ x j) i = a := by
  rw [trineRotationAxis, sphereRotationAxis, trineAxisRadial_eq_dotProduct x hx hxy hSum,
    cross_cross_eq_smul_sub_smul', hx i, one_smul, sub_add_cancel]

private theorem contDiff_crossProduct {n : ℕ∞ω} :
    ContDiff ℝ n (fun z : R³ × R³ ↦ z.1 ⨯₃ z.2) := by
  apply contDiff_pi.2
  intro i
  fin_cases i
  · change ContDiff ℝ n (fun z : R³ × R³ ↦ z.1 1 * z.2 2 - z.1 2 * z.2 1)
    fun_prop
  · change ContDiff ℝ n (fun z : R³ × R³ ↦ z.1 2 * z.2 0 - z.1 0 * z.2 2)
    fun_prop
  · change ContDiff ℝ n (fun z : R³ × R³ ↦ z.1 0 * z.2 1 - z.1 1 * z.2 0)
    fun_prop

private theorem contDiff_dotProduct {n : ℕ∞ω} :
    ContDiff ℝ n (fun z : R³ × R³ ↦ z.1 ⬝ᵥ z.2) := by
  simp only [vec3_dotProduct]
  fun_prop

/-- The corrected axes are jointly smooth in the ambient positions and velocities. -/
theorem contDiff_trineRotationAxis {n : ℕ∞ω} (i : Fin 3) :
    ContDiff ℝ n (fun z : (Fin 3 → R³) × (Fin 3 → R³) ↦ trineRotationAxis z.1 z.2 i) := by
  have point (j : Fin 3) : ContDiff ℝ n (fun z : (Fin 3 → R³) × (Fin 3 → R³) ↦ z.1 j) :=
    by fun_prop
  have vel (j : Fin 3) : ContDiff ℝ n (fun z : (Fin 3 → R³) × (Fin 3 → R³) ↦ z.2 j) :=
    by fun_prop
  have axis (j : Fin 3) :
      ContDiff ℝ n (fun z : (Fin 3 → R³) × (Fin 3 → R³) ↦ z.1 j ⨯₃ z.2 j) :=
    contDiff_crossProduct.comp ((point j).prodMk (vel j))
  have s : ContDiff ℝ n (fun z : (Fin 3 → R³) × (Fin 3 → R³) ↦ ∑ j, z.1 j ⨯₃ z.2 j) :=
    ContDiff.sum fun j _ ↦ axis j
  have hr := contDiff_dotProduct.comp ((point i).prodMk s)
  exact (axis i).add ((contDiff_const.mul hr).smul (point i))

end JainFirst.Floer.V4
