module

public import JainFirst.Floer.ConsecutiveBlockBodyCompactSupport
public import JainFirst.Floer.ConsecutiveBlockSeedHamiltonian
public import JainFirst.NativeInterface.PolygonWeightedWindow
import all JainFirst.Floer.ConsecutiveBlockBodySupport
import all JainFirst.Floer.ConsecutiveBlockCoreCoordinates
import all JainFirst.Floer.ConsecutiveBlockCoreMasks
import all JainFirst.Floer.ConsecutiveMarkBlockMasks

/-! The actual own-arity seed action is supported in one fixed compact
interior window for all possible normalized smooth fields. -/

open MeasureTheory Set TauCeti
open scoped ENNReal

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {M : Type} {n : ℕ}

/-- A seed of the current arity vanishes on the whole punctured
surface outside the common compact body window. -/
theorem blockSeedHamiltonian_eq_zero_off_bodyCompactSupport
    (η : ℂ → M → ℂ →L[ℝ] ℝ) (d : PolygonDomain n) (hn : 2 ≤ n)
    {z : ℂ} (hz : z ∈ d.surface) (hOut : z ∉ blockBodyCompactSupport d) (x : M) :
    blockSeedHamiltonian n η d z x = 0 := by
  let h₁ : 1 ≤ n := Nat.le_trans (by decide : 1 ≤ 2) hn
  let B := ConsecutiveMarkBlock.entire h₁
  have hWeight : blockBodyWeight (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = 0 := by
    by_contra h
    exact hOut (mem_blockBodyCompactSupport_of_active d hz B h)
  have hBump : blockCoreBump (blockCoreDomainCoordinate d B z) = 0 := by
    simpa only [B,blockBodyWeight,blockExteriorWeight_entire h₁,one_mul,blockCoreDomainCoordinate]
      using hWeight
  rw [blockSeedHamiltonian_at_seed_arity η d h₁]
  simp only [hBump,B,mul_zero,zero_smul]

/-- The compact seed window has finite mass for the original polygon measure. -/
theorem polygonMeasure_lt_top_bodyCompactSupport (d : PolygonDomain n)
    {S : NativeInterface.SobolevData} (hS : S.Valid d) :
    S.measure (blockBodyCompactSupport d) < ∞ :=
  NativeInterface.polygonMeasure_lt_top_of_compact hS (isCompact_blockBodyCompactSupport d)
    ((blockBodyCompactSupport_subset_openDisc d).trans (DiscBoundaryExpansion.openDisc_subset_surface d))

end JainFirst.NativeInterface.V2

