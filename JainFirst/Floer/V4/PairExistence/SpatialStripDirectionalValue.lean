module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPointSlice
public import JainFirst.Native.StripAnalysis.StripDirectionalGauge

/-! Exact interior point evaluations in the original and directional
first-jet completions. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ENNReal

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Floer JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {planes : Bool → ℝ → Submodule ℝ E} {δ a : ℝ}

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

set_option linter.unusedSectionVars false in
/-- All values in the directionally reweighted native completion
are the actual physical variation multiplied by its exponential. -/
theorem fullBoundedValue_directional_on_openStrip
    (S : SpatialStripTube I (M := M) δ planes) (T : SpatialStripTube I (M := M) 0 planes)
    (ha : |a| ≤ δ-0) (u : StripW1p δ planes 4) :
    EqOn (T.fullBoundedValue (stripDirectionalSource δ 0 a ha planes 4 u) : Point → E)
      (fun z : Point ↦ Real.exp (a*z.1) • S.fullBoundedValue u z) Floer.openStrip := by
  let D := stripDirectionalSource δ 0 a ha planes 4 u
  have h := T.fullBoundedValue_ae D
  have h0 := S.fullBoundedValue_ae u
  have hR := stripDirectionalSource_ae δ 0 a ha planes 4 u
  refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure Point)) ?_ (isOpen_Ioo.preimage continuous_snd)
    (T.fullBoundedValue D).continuous.continuousOn
    (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).smul
      (S.fullBoundedValue u).continuous).continuousOn)
  filter_upwards [h,h0,hR] with z hT hS hD
  change T.fullBoundedValue D z = _
  rw [hT,hD,hS]
  simp only [Prod.smul_fst,smul_smul,
    stripDirectionalRatio,zero_sub,← Real.exp_add]
  congr 2
  ring

end JainFirst.NativeInterface.V2.SpatialStripTube
