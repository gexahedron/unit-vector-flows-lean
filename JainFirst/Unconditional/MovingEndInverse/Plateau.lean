module

public import JainFirst.Unconditional.MovingEndInverse.Response
public import JainFirst.Unconditional.MovingEndInverse.Center

/-! Cutoff plateaux on the actual phase and parameter windows for both signs. -/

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

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Jet" => (V × V × V)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => Lp (Jet →L[ℝ] V) ∞ ν
local notation "Endo" => (V →L[ℝ] V)


open JainFirst.Unconditional.MovingEndInverse


open JainFirst.Floer.V4

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Y" => StripLp (E := V) 4
local notation "W[" δ "," P "]" => StripW1p δ P 4

open JainFirst.StripGluing

def outerIndex (side : Bool) : Fin 3 := if side then 2 else 0

def breakingCenter (side : Bool) (R : ℝ) : ℝ := -breakingShift side R

def breakingOffsets (side : Bool) (R : ℝ) (i : Fin 3) : ℝ :=
  if i = outerIndex side then breakingShift side (2*R)
  else if i = 1 then breakingShift side R else 0

theorem breakingOffsets_sum (side : Bool) (R : ℝ) (i : Fin 3) :
    breakingCenter side R + breakingOffsets side R i = (![R,0,-R] : Fin 3 → ℝ) i := by
  cases side <;> fin_cases i <;>
    norm_num [breakingCenter,breakingShift,breakingOffsets,outerIndex] <;> ring

theorem outer_plateau {R s : ℝ} (hR : 0 < R) (side : Bool)
    (hs : |s + breakingShift side R| ≤ R/2) :
    (∀ i, i ≠ outerIndex side →
      threeStripSourceWeight R i s = 0 ∧ threeStripTargetWeight R i s = 0) ∧
    threeStripSourceWeight R (outerIndex side) s = 1 ∧
    threeStripTargetWeight R (outerIndex side) s = 1 := by
  have hoff (i) (hi : i ≠ outerIndex side) : threeStripSourceWeight R i s = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    obtain ⟨hl,hm,hr⟩ := threeStripSourceWeight_tsupport hR
    have hh := abs_le.mp hs
    cases side <;> fin_cases i <;> norm_num [outerIndex,breakingShift] at hh hi
    · have h := (hm ht).1
      linarith
    · have h := hr ht
      change 3 * R / 32 ≤ s at h
      linarith
    · have h := hl ht
      change s ≤ -3 * R / 32 at h
      linarith
    · have h := (hm ht).2
      linarith
  have ht (i) (hi : i ≠ outerIndex side) : threeStripTargetWeight R i s = 0 := by
    by_contra h
    exact zero_ne_one ((hoff i hi).symm.trans (threeStripSourceWeight_eq_one_of_target_nonzero hR i s h))
  have hone := threeStripTargetWeight_sum R s
  rw [Finset.sum_eq_single (outerIndex side) (fun i _ h ↦ ht i h)
    (fun h ↦ (h (Finset.mem_univ _)).elim)] at hone
  exact ⟨fun i hi ↦ ⟨hoff i hi,ht i hi⟩,
    threeStripSourceWeight_eq_one_of_target_nonzero hR _ _ (by rw [hone]; exact one_ne_zero),hone⟩

theorem ordinary_window {R s : ℝ} (side : Bool) (hs : |s + breakingShift side (2*R)| ≤ R/2) :
    |s + -breakingCenter side R + breakingShift side R| ≤ R/2 := by
  cases side <;> simpa [breakingShift,breakingCenter,two_mul,add_assoc] using hs

theorem member_window {R s : ℝ} (side : Bool) (hs : |s| ≤ R/2) :
    |s + -breakingCenter side R + breakingShift (!side) R| ≤ R/2 := by
  cases side <;> simpa [breakingShift,breakingCenter,add_assoc] using hs

end JainFirst.Native.StripAnalysis
