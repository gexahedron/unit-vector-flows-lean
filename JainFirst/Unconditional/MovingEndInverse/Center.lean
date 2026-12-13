module

public import JainFirst.Unconditional.MovingEndInverse.Recenter
public import JainFirst.Unconditional.CompactCompositionInverse.Patches
import all JainFirst.Native.BlockF2WeightGauge

/-! Center the coefficient only after conjugating by the original, unshifted weight. -/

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

/-- The extra zero-weight conjugation in the splice theorem changes no coefficient. -/
theorem smoothSplice_zero (A : Symbol) : stripSmoothWeightSpliceSymbol A 0 = A := by
  apply Lp.ext
  filter_upwards [stripSmoothWeightSpliceSymbol_ae A 0] with z h
  exact ContinuousLinearMap.ext fun j ↦ by
    rw [h,stripWeightLogDerivative,zero_mul,zero_smul,sub_zero]

def centeredSymbol (A : Symbol) (δ c : ℝ) : Symbol :=
  nativeStripTranslateLp ∞ c (stripSmoothWeightSpliceSymbol A δ)

theorem centeredSymbol_ds (A : Symbol) (δ c : ℝ)
    (hA : ∀ᵐ z ∂ν, ∀ w : V, A z (0,w,0) = w) :
    ∀ᵐ z ∂ν, ∀ w : V, centeredSymbol A δ c z (0,w,0) = w := by
  have hp := (measurePreserving_nativeStripShift c).quasiMeasurePreserving.tendsto_ae
  filter_upwards [nativeStripTranslateLp_ae ∞ c (stripSmoothWeightSpliceSymbol A δ),
    hp.eventually (stripSmoothWeightSpliceSymbol_ae A δ),hp.eventually hA] with z h ht ha w
  unfold centeredSymbol
  rw [h,ht,ha,smul_zero,sub_zero]

theorem centeredSymbol_back (A : Symbol) (δ c : ℝ) :
    ∀ᵐ z ∂ν, stripSmoothWeightSpliceSymbol (centeredSymbol A δ c) 0 (z+(-c,0)) =
      stripSmoothWeightSpliceSymbol A δ z := by
  rw [smoothSplice_zero]
  have hp := (measurePreserving_nativeStripShift (-c)).quasiMeasurePreserving
  filter_upwards [hp.ae_eq_comp
    (nativeStripTranslateLp_ae ∞ c (stripSmoothWeightSpliceSymbol A δ))] with z h
  simp only [Function.comp_apply,add_assoc,
    show ((-c,0) : Point) + (c,0) = 0 by ext <;> simp,add_zero] at h
  exact h

theorem shift_twice (X : Planes) (a c b : ℝ) (ha : c+a=b) :
    shiftedStripPlanes X b = shiftedStripPlanes (shiftedStripPlanes X a) c := by
  funext t s
  simp only [shiftedStripPlanes,add_assoc,ha]

theorem shift_sum (z : Point) (a c b : ℝ) (ha : c+a=b) :
    z + (-c,0) + (b,0) = z + (a,0) := by
  rw [add_assoc, ← ha, show ((-c,0) : Point) + (c+a,0) = (a,0) by ext <;> simp]

end JainFirst.Native.StripAnalysis
