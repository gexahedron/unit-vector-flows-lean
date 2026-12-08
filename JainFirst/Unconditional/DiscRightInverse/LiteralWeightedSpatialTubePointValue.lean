module

public import JainFirst.Unconditional.DiscRightInverse.LiteralWeightedRawStripPointValue
public import JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-! The raw weighted point-evaluation estimate for the supplied original
spatial strip tube. No physical inverse-frame estimate is asserted. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscRightInverse

open Floer NativeInterface.V2
open JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff (dense_original_completedTraceCore)

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (T : SpatialStripTube I (M := M) δ planes)

local notation "X" => StripW1p δ planes 4

/-- Point evaluation of the exact physical tube's actual raw value
representative, not a new choice of a chart or fibre. -/
def spatialTubeRawPointReader (p : Point) : X →L[ℝ] E :=
  (BoundedContinuousFunction.evalCLM ℝ p).comp T.fullBoundedValue

theorem spatialTubeRawPointReader_apply (p : Point)
    (hp : p ∈ Floer.closedStrip) (u : X) :
    spatialTubeRawPointReader T p u = T.value u ⟨p,hp⟩ := by
  change T.fullBoundedValue u p = T.value u ⟨p,hp⟩
  rw [T.fullBoundedValue_apply]
  exact congrArg (T.value u) (Subtype.ext (closedStripValuePoint_coe hp))

/-- This is the existing bounded evaluation used by the proper-stage
node evaluation, with no change to the tube's source or value map. -/
theorem spatialTubeRawPointReader_eq_boundedEval (p : Point)
    (hp : p ∈ Floer.closedStrip) :
    spatialTubeRawPointReader T p =
      (BoundedContinuousFunction.evalCLM ℝ (⟨p,hp⟩ : ClosedStripDomain)).comp
        T.valueTube.boundedValue := by
  apply ContinuousLinearMap.ext
  intro u
  exact spatialTubeRawPointReader_apply T p hp u

variable [FiniteDimensional ℝ E]

/-- The actual tube reader at the closed-strip point is the exact raw V2
reader: both read the same smooth raw jet, and both are continuous. -/
theorem spatialTubeRawPointReader_eq_literal (hδ : 0 ≤ δ) (p : Point)
    (hp : p ∈ Floer.closedStrip) :
    spatialTubeRawPointReader T p = literalRawStripPointValue δ hδ planes p hp := by
  apply ContinuousLinearMap.ext
  let f := spatialTubeRawPointReader T p
  let g := literalRawStripPointValue δ hδ planes p hp
  intro u
  have hClosed : IsClosed {v : X | f v = g v} := isClosed_eq f.continuous g.continuous
  have hCore : {v : X | v.val ∈ stripCore δ planes 4} ⊆ {v : X | f v = g v} := by
    rintro v ⟨ξ,hξ,_,_,hRaw⟩
    have hf : f v = ξ p := T.fullBoundedValue_smooth ξ v hξ hRaw hp
    have hg : g v = ξ p :=
      (exists_growingStrip_vanishingRepresentative δ hδ planes).choose_spec.1 ξ v hξ hRaw ⟨p,hp⟩
    exact hf.trans hg.symm
  exact closure_minimal hCore hClosed (dense_original_completedTraceCore δ planes u)

/-- The raw reading bound is uniform in the node, with the original
growing raw norm and the supplied spatial tube. In a physical node
readout, the subsequent inverse frame and brane read still need their
own operator bounds. -/
theorem exists_spatialTubeRawPointReader_exp_opNorm (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ C ≥ (0 : ℝ), ∀ (planes : Bool → ℝ → Submodule ℝ E)
      (T : SpatialStripTube I (M := M) δ planes) (s t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1),
      ‖(Real.exp (δ * |s|)) • spatialTubeRawPointReader T (s,t)‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := exists_literalRawStripPointValue_exp_opNorm (E := E) δ hδ
  refine ⟨C,hC,fun planes T s t ht ↦ ?_⟩
  rw [spatialTubeRawPointReader_eq_literal T hδ (s,t)
    (show (s,t) ∈ Floer.closedStrip from ht)]
  exact h planes s t ht

end JainFirst.Unconditional.DiscRightInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.exists_spatialTubeRawPointReader_exp_opNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.exists_spatialTubeRawPointReader_exp_opNorm
