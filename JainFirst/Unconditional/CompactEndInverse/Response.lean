module
public import JainFirst.Unconditional.CompactEndInverse.Vector
public import JainFirst.Unconditional.MovingEndInverse.Response

public import JainFirst.Unconditional.MovingEndInverse.Support
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse
import all JainFirst.Native.BlockF2WeightGauge

/-! The normalized test reads the translation vector in the chosen physical frame. -/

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


open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Y" => StripLp (E := V) 4
local notation "W[" δ "," P "]" => StripW1p δ P 4

variable {P Q : Bool → ℝ → Submodule ℝ V} {δ : ℝ}

theorem compact_vector_response (side : Bool)
    (v : StripW1p δ P 4) (ξ χ : Point → V)
    (hValue : (fun z ↦ (v.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • ξ z)
    (hχ : ContDiffOn ℝ ∞ χ Floer.openStrip) (hδ : 0 ≤ δ) (K : InteriorPhaseTest V)
    (hOne : (∫ w, K.cutoff w * K.covector (χ w)) = 1) :
    ∀ᶠ R in atTop, ∀ (Q : Planes) (e : V ≃L[ℝ] V)
      (b : StripFibreMap (shiftedStripPlanes P (breakingShift side R)) Q),
      (∀ z : Point, z + (breakingShift side R,0) ∈ tsupport K.cutoff →
        e (b.toFun z (ξ (z+(breakingShift side R,0)))) = χ (z+(breakingShift side R,0))) →
      |Real.exp (δ * |breakingShift side R|) *
        pulledPhase (stripWeightGauge δ 0 Q 4)
          (K.sourceFunctional hδ (breakingShift side R) e)
          (nativeFibrePatch 4 (breakingShift side R) b
            (physicalDirectionalSource v (breakingSlope side δ) (abs_breakingSlope side hδ))) -
        1| ≤ 1 / 2 := by
  obtain ⟨r,_,hr⟩ := exists_phaseColumn_support_radius K
  let mass : ℝ := ∫ w, |phaseColumnDensity K χ w| ∂ν
  have hSmall : Tendsto (fun R : ℝ ↦ (δ / R) * mass) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun R : ℝ ↦ δ / R) atTop (𝓝 0)).mul_const mass)
  filter_upwards [hSmall.eventually (ge_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num)),
    eventually_gt_atTop 0, eventually_ge_atTop (2 * r)] with R hB hR hl
  intro Q e b hb
  cases side
  · rw [show |breakingShift false R| = R from abs_of_pos hR]
    exact (negative_test_on_vector v ξ χ hValue hχ hδ K hOne
      hR hl hr e b hb).trans hB
  · rw [show |breakingShift true R| = R from (abs_neg R).trans (abs_of_pos hR)]
    exact (positive_test_on_vector v ξ χ hValue hχ hδ K hOne
      hR hl hr e b hb).trans hB

end JainFirst.Native.StripAnalysis
