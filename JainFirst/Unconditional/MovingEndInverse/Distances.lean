module

public import JainFirst.Unconditional.MovingEndInverse.Plateau
public import JainFirst.Unconditional.MovingEndInverse.Slope
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse
import all JainFirst.Native.BlockF2WeightGauge

/-! Actual distances and weight directions on the three half-length patches. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 240000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local notation "Jet" => (V × V × V)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => Lp (Jet →L[ℝ] V) ∞ ν
local notation "Endo" => (V →L[ℝ] V)


open JainFirst.Unconditional.MovingEndInverse


open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Y" => StripLp (E := V) 4
local notation "W[" δ "," P "]" => StripW1p δ P 4

variable {P Q : Bool → ℝ → Submodule ℝ V} {δ : ℝ}

open JainFirst.Floer.V4

theorem member_offset (side : Bool) (R : ℝ) :
    breakingCenter side R = (![R,0,-R] : Fin 3 → ℝ) (outerIndex (!side)) := by
  cases side <;> norm_num [outerIndex,breakingCenter,breakingShift]

theorem orbit_offset (side : Bool) (R : ℝ) :
    breakingCenter side R + breakingShift side (2*R) =
      (![R,0,-R] : Fin 3 → ℝ) (outerIndex side) := by
  cases side <;> norm_num [outerIndex,breakingCenter,breakingShift] <;> ring

theorem orbit_patch_side {R : ℝ} (side : Bool) {z : Point}
    (hz : z ∈ spatialSpliceFramePatch R (outerIndex side)) :
    if side then R/16 < z.1 else z.1 < -R/16 := by
  cases side <;> exact hz

theorem shifted_patch_far (δ : ℝ) {R : ℝ} (hR : 0 < R) (side : Bool) {z : Point}
    (hz : z ∈ spatialSpliceFramePatch R (outerIndex side) ∨ z ∈ spatialSpliceFramePatch R 1) :
    R/2 ≤ |(z+(breakingCenter side R,0)).1| ∧
    breakingSlope side δ = (if 0 ≤ (z+(breakingCenter side R,0)).1 then δ else -δ) := by
  have hh : if side then -7*R/16 < z.1 else z.1 < 7*R/16 := by
    rcases hz with hp|hp
    · have h := orbit_patch_side side hp
      cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true] at * <;> linarith
    · have ht := abs_lt.mp (show |z.1| < 7*R/16 from hp)
      cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith
  cases side <;> norm_num [breakingCenter,breakingShift,breakingSlope] at hh ⊢
  · rw [abs_of_neg (by linarith : z.1 + -R < 0)]
    exact ⟨by linarith, by intro; exfalso; linarith⟩
  · rw [abs_of_pos (by linarith : 0 < z.1 + R)]
    exact ⟨by linarith, by intro; exfalso; linarith⟩

end JainFirst.Native.StripAnalysis
