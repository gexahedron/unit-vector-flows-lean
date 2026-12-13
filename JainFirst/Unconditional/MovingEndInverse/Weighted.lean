module

public import JainFirst.Unconditional.MovingEndInverse.Gauge
public import JainFirst.Unconditional.MovingEndInverse.Native
public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice

import all JainFirst.Native.BlockF2WeightGauge

/-! Transport the joint inverse to the original weighted strip and its full physical phase kernel. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1400
set_option synthInstance.maxHeartbeats 240000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local notation "Jet" => (V × V × V)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => Lp (Jet →L[ℝ] V) ∞ ν
local notation "Endo" => (V →L[ℝ] V)


open JainFirst.Unconditional.MovingEndInverse

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]
local notation "Y" => StripLp (E := V) p
local notation "W[" δ "," P "]" => StripW1p δ P p
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The state slice has its subspace norm. The increment uses the real norm. -/
def HasPhysicalJointInverse {X H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (phase : X →L[ℝ] ℝ)
    (D : X × ℝ →L[ℝ] H) (B : ℝ) : Prop :=
  ∃ e : (phase.ker × ℝ) ≃L[ℝ] H,
    e.toContinuousLinearMap = D.comp (sliceInclusion phase) ∧ ‖e.symm.toContinuousLinearMap‖ ≤ B

theorem nativeJointInverse
    (δ : ℝ) (P : ι → Planes) (Q : ℝ → Planes) (A : ℝ → Symbol)
    (hA : ∀ R, ∀ᵐ z ∂ν, ∀ v : V, A R z (0,v,0) = v)
    (phase : ∀ R, W[δ,Q R] →L[ℝ] ℝ) (column : ℝ → ℝ →L[ℝ] Y)
    {K C : ℝ} (hK : 1 ≤ K) (hC : 0 ≤ C)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ R in atTop,
      ∃ L : Components (fun i ↦ W[0,P i]) Y, L.budget K ≤ C ∧
      Nonempty (JointCuts L (pulledPhase (stripWeightGauge δ 0 (Q R) p) (phase R))
        (stripJetOperator 0 (Q R) p (stripSmoothWeightSpliceSymbol (A R) δ))
        ((stripWeightTargetGauge (V := V) δ p).toContinuousLinearMap.comp (column R)) K ε)) :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop,
      HasPhysicalJointInverse (phase R)
        ((stripJetOperator δ (Q R) p (A R)).coprod (column R)) B := by
  let G (R : ℝ) := stripWeightGauge δ 0 (Q R) p
  let T := stripWeightTargetGauge (V := V) δ p
  let D (R : ℝ) := stripJetOperator 0 (Q R) p (stripSmoothWeightSpliceSymbol (A R) δ)
  obtain ⟨M,hM,hu⟩ := uniform_joint (fun R ↦ pulledPhase (G R) (phase R))
    D (fun R ↦ T.toContinuousLinearMap.comp (column R)) hK hC h
  have hc : ‖T.toContinuousLinearMap‖ ≤ Real.exp |δ| := norm_stripWeightTargetGauge_le δ p
  let B := Real.exp |δ| * (1+|δ|)
  have hp : 0 < max B 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨max B 1 * (M * Real.exp |δ|),by positivity,?_⟩
  filter_upwards [hu] with R hr
  obtain ⟨e,he,hm⟩ := hr
  have hb : ‖(G R).symm.toContinuousLinearMap‖ ≤ B := by
    change ‖(stripWeightGauge 0 δ (Q R) p).toContinuousLinearMap‖ ≤ _
    simpa only [zero_sub,abs_neg] using norm_stripWeightGauge_le 0 δ (Q R) p
  exact gauge_joint (G R) T (phase R) _ (D R) (column R)
    (stripJetOperator_smoothWeightSplice_gauge (Q R) p (A R) δ (hA R)) hb hc e he hm


end JainFirst.Native.StripAnalysis
