module

public import JainFirst.Floer.V4.PairExistence.SpatialStripWeakEquation
public import JainFirst.Pairwise.TrineSpatialGluingProjectionGaugeSource
public import Mathlib.MeasureTheory.Measure.OpenPos
import all JainFirst.Native.BlockC2Geometry

/-! The exact raw-jet identification acts on the two genuine chart value
readers by its physical forward field, including both closed strip edges. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear

open Floer NativeInterface.V2 Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Pt" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Pt)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] {δ : ℝ}
  {P Q : Bool → ℝ → Submodule ℝ E}

/-- The two native value readers at the same weight are related by the
actual pointwise expression on the entire closed strip, not only AE. -/
theorem native_fullBoundedValue_sourceGauge
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (g : WeightedSourceGauge P Q) (hδ : 0 ≤ δ) (v : StripW1p δ P 4) :
    EqOn (T.fullBoundedValue (g.sourceEquiv δ hδ 4 v) : Pt → E)
      (fun z ↦ g.forward.toFun z (S.fullBoundedValue v z)) Floer.closedStrip := by
  let w := g.sourceEquiv δ hδ 4 v
  have hAE : (T.fullBoundedValue w : Pt → E) =ᵐ[ν]
      (fun z ↦ g.forward.toFun z (S.fullBoundedValue v z)) := by
    filter_upwards [T.fullBoundedValue_ae w, S.fullBoundedValue_ae v,
      g.sourceEquiv_jet_ae δ hδ 4 v] with z hT hS hJet
    have hVal : (w.val z).1 = g.forward.toFun z (v.val z).1 :=
      congrArg Prod.fst hJet
    change T.fullBoundedValue w z = g.forward.toFun z (S.fullBoundedValue v z)
    rw [hT, hS, hVal, map_smul]
  have ht : ContinuousOn (T.fullBoundedValue w : Pt → E) Floer.closedStrip :=
    (T.fullBoundedValue w).continuous.continuousOn
  have hs : ContinuousOn (fun z ↦ g.forward.toFun z (S.fullBoundedValue v z)) Floer.closedStrip :=
    g.forward.smooth.continuousOn.clm_apply (S.fullBoundedValue v).continuous.continuousOn
  have hIncl : Floer.openStrip ⊆ Floer.closedStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hOn := Measure.eqOn_open_of_ae_eq hAE (isOpen_Ioo.preimage continuous_snd)
    (ht.mono hIncl) (hs.mono hIncl)
  exact hOn.of_subset_closure ht hs hIncl Native.Slice.Block.closedStrip_subset_closure

omit [CompleteSpace E] in
/-- Both genuine trace constraints are transported in both directions. -/
theorem native_sourceGauge_trace_iff
    (g : WeightedSourceGauge P Q) (j : Bool) (s : ℝ) (v : E) :
    g.forward.toFun (s, if j then 1 else 0) v ∈ Q j s ↔ v ∈ P j s := by
  cases j
  · change g.forward.toFun (s,0) v ∈ Q false s ↔ v ∈ P false s
    refine ⟨fun h ↦ ?_, fun h ↦ (g.forward.mapsPlanes s).1 h⟩
    have h' := (g.inverse.mapsPlanes s).1 h
    rw [g.inverse_forward] at h'
    exact h'
  · change g.forward.toFun (s,1) v ∈ Q true s ↔ v ∈ P true s
    refine ⟨fun h ↦ ?_, fun h ↦ (g.forward.mapsPlanes s).2 h⟩
    have h' := (g.inverse.mapsPlanes s).2 h
    rw [g.inverse_forward] at h'
    exact h'

end JainFirst.Unconditional.DiscNonlinear

/-- info: 'JainFirst.Unconditional.DiscNonlinear.native_fullBoundedValue_sourceGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.native_fullBoundedValue_sourceGauge

/-- info: 'JainFirst.Unconditional.DiscNonlinear.native_sourceGauge_trace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.native_sourceGauge_trace_iff
