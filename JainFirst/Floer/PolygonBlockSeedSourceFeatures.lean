module

public import JainFirst.Floer.ConsecutiveBlockSeedHamiltonian
import all JainFirst.Floer.ConsecutiveBlockCoreCalculus
import all JainFirst.Floer.ConsecutiveBlockCoreCoordinates
import all JainFirst.Floer.ConsecutiveBlockCoreMasks
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import JainFirst.NativeInterface.V2.AffineCylindricalSourceFrame
import JainFirst.NativeInterface.V2.AffineSignedSpliceCuts

/-! At a seed's own arity, each physical Hamiltonian slot is the single
normalized covector evaluated on an explicitly transported source direction. -/

open Complex Set TauCeti
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (d : PolygonDomain n) (hn : 2 ≤ n)

local notation "h₁" => (Nat.le_trans (by decide : 1 ≤ 2) hn)
local notation "B" => ConsecutiveMarkBlock.entire h₁

/-- The dimensionless coordinate of the one active block at its own arity. -/
def polygonBlockSeedCoordinate : ℂ → ℂ :=
  blockCoreDomainCoordinate d (B)

/-- The original source vector in this coordinate, including the actual
whole-block selector and scalar cutoff. -/
def polygonBlockSeedDirection (a : ℂ → ℂ) (z : ℂ) : ℂ :=
  let x := finiteCoordinate d
  let w := outputHalfPlaneCoordinate d z
  let ζ := polygonBlockSeedCoordinate d hn z
  let s := blockFreeWeight x w * blockSeedSelector n x (B) * blockCoreBump ζ
  s • fderiv ℝ (polygonBlockSeedCoordinate d hn) z (a z)

theorem polygonBlockSeedCoordinate_contDiffAt {z : ℂ} (hz : z ∈ d.surface) :
    ContDiffAt ℝ ∞ (polygonBlockSeedCoordinate d hn) z :=
  blockCoreDomainCoordinate_contDiffAt d (B) hz

theorem polygonBlockSeedDirection_continuousOn (a : ℂ → ℂ) (ha : ContinuousOn a d.surface) :
    ContinuousOn (polygonBlockSeedDirection d hn a) d.surface := by
  intro z hz
  let x := finiteCoordinate d
  let W := outputHalfPlaneCoordinate d
  have hW := outputHalfPlaneCoordinate_contDiffAt d hz
  have hζ := polygonBlockSeedCoordinate_contDiffAt d hn hz
  have hInner : ContDiffAt ℝ ∞ (fun q : ℂ ↦ (x,W q)) z := contDiffAt_const.prodMk hW
  have hOuter : ContDiffAt ℝ ∞ (fun q : (Fin n → ℝ) × ℂ ↦ blockFreeWeight q.1 q.2) (x,W z) :=
    blockFreeWeight_contDiffAt (coordinate_strictMono d) (outputHalfPlaneCoordinate_ne_mark d hz)
  have hFree : ContDiffAt ℝ ∞ (fun z ↦ blockFreeWeight x (W z)) z :=
    ContDiffAt.fun_comp (f := fun q : ℂ ↦ (x,W q))
      (g := fun q : (Fin n → ℝ) × ℂ ↦ blockFreeWeight q.1 q.2) z hOuter hInner
  have hScale : ContinuousAt (fun z ↦ blockFreeWeight x (W z) * blockSeedSelector n x (B) *
      blockCoreBump (polygonBlockSeedCoordinate d hn z)) z :=
    (hFree.continuousAt.mul continuousAt_const).mul
      ((blockCoreBump_contDiff.continuous.continuousAt).comp hζ.continuousAt)
  have hDerivative : ContinuousAt (fderiv ℝ (polygonBlockSeedCoordinate d hn)) z :=
    hζ.continuousAt_fderiv (by simp)
  exact hScale.continuousWithinAt.smul (hDerivative.continuousWithinAt.clm_apply (ha z hz))

/-- The literal two-slot Hamiltonian coefficient is evaluated on the actual
marked surface in the core coordinate, at the original seed's arity. -/
theorem blockSeedHamiltonian_eq_sourceFeatures {M : Type}
    (η : ℂ → M → ℂ →L[ℝ] ℝ) (a : ℂ → ℂ) (z : ℂ) (x : M) :
    blockSeedHamiltonian n η d z x (a z) =
      η (polygonBlockSeedCoordinate d hn z) x (polygonBlockSeedDirection d hn a z) := by
  rw [blockSeedHamiltonian_at_seed_arity η d h₁]
  simp only [polygonBlockSeedDirection,polygonBlockSeedCoordinate,smul_apply,
    ContinuousLinearMap.comp_apply,map_smul,smul_eq_mul]

end JainFirst.NativeInterface.V2

