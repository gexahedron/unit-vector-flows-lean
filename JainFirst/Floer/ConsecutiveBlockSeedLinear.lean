module

public import JainFirst.Floer.ConsecutiveBlockSeedHamiltonian
import all JainFirst.Floer.ConsecutiveBlockSeedHamiltonian

/-! The physical seeded covector has a literal linear variation in its scalar direction. -/

public noncomputable section

open Complex
open scoped BigOperators

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false


variable {M : Type} {n : ℕ}

theorem blockSeedHamiltonian_add_smul (r : ℕ) (η κ : ℂ → M → ℂ →L[ℝ] ℝ) (t : ℝ)
    (d : PolygonDomain n) (z : ℂ) (x : M) :
    blockSeedHamiltonian r (fun w x ↦ η w x + t • κ w x) d z x =
      blockSeedHamiltonian r η d z x + t • blockSeedHamiltonian r κ d z x := by
  ext v
  let y := finiteCoordinate d
  let w := outputHalfPlaneCoordinate d z
  let f := blockFreeWeight y w
  let ξ (B : ConsecutiveMarkBlock n) := blockCoreDomainCoordinate d B
  let a (B : ConsecutiveMarkBlock n) := blockSeedSelector r y B * blockExteriorWeight y B w * blockCoreBump (ξ B z)
  let H (B : ConsecutiveMarkBlock n) := η (ξ B z) x (fderiv ℝ (ξ B) z v)
  let K (B : ConsecutiveMarkBlock n) := κ (ξ B z) x (fderiv ℝ (ξ B) z v)
  simp only [blockSeedHamiltonian,ContinuousLinearMap.comp_apply,smul_apply,smul_eq_mul,add_apply,sum_apply]
  change f * (∑ B, a B * (H B + t*K B)) = f * (∑ B, a B * H B) + t * (f * ∑ B, a B * K B)
  have h (B : ConsecutiveMarkBlock n) : a B * (t * K B) = t * (a B * K B) := by ring
  simp_rw [mul_add,h,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

/-- At the actual source point the derivative in the seed parameter is the prescribed covector. -/
theorem blockSeedHamiltonian_hasDerivAt (r : ℕ) (η κ : ℂ → M → ℂ →L[ℝ] ℝ)
    (d : PolygonDomain n) (z : ℂ) (x : M) (v : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ blockSeedHamiltonian r (fun w x ↦ η w x + s • κ w x) d z x v)
      (blockSeedHamiltonian r κ d z x v) t := by
  have h : (fun s : ℝ ↦ blockSeedHamiltonian r (fun w x ↦ η w x + s • κ w x) d z x v) =
      fun s ↦ blockSeedHamiltonian r η d z x v + s * blockSeedHamiltonian r κ d z x v := by
    funext s
    rw [blockSeedHamiltonian_add_smul,add_apply,smul_apply,smul_eq_mul]
  rw [h]
  simpa only [id_eq,one_mul] using (((hasDerivAt_id t).mul_const (blockSeedHamiltonian r κ d z x v)).const_add
    (blockSeedHamiltonian r η d z x v))

end JainFirst.NativeInterface.V2
