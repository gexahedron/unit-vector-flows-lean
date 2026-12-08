module

public import JainFirst.Unconditional.NativeInteriorCharts.OpenChart
public import JainFirst.Native.StripSlicedZeroCoordinates
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Analysis
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-! The genuine realized quotient chart has the local dimension of its
actual sliced derivative, with the native subspace topology. -/

@[expose] public noncomputable section

open Filter Function Manifold Module Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorCharts

open Floer NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 90000
set_option maxSynthPendingDepth 2
set_option Elab.async false
set_option maxRecDepth 4096

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord A L₀ L₁} {δ : ℝ} {lower upper : BraneData I M}

/-- In any open class subspace containing the actual zero of a realized
native chart, being locally an interval is equivalent to index two of
its original full-state derivative at that zero. -/
theorem localIntervalAt_zero_iff_full_index_two
    (c : StripChart A input output 4 δ) (hReal : c.Realized A input output lower upper)
    (h₀ : (0 : StripW1p δ c.planes 4) ∈ c.region) (hz : c.sectionMap 0 = 0)
    {B : Set (StripModuli input output)} (hB : IsOpen B)
    (hqB : c.quotientChart ⟨0,hz⟩ ∈ B) :
    LocalOpenModel (⟨c.quotientChart ⟨0,hz⟩,hqB⟩ : B) ℝ ↔
      (fderiv ℝ c.sectionMap 0).index = 2 := by
  let : CompleteSpace (StripW1p δ c.planes 4) := Submodule.topologicalClosure.completeSpace _
  let b : {x : c.slice.ker // c.sectionMap x.val = 0} := ⟨0,hz⟩
  let v : B := ⟨c.quotientChart b,hqB⟩
  let D := fderiv ℝ c.sectionMap 0
  let S := D.comp c.slice.ker.subtypeL
  obtain ⟨hFinite,⟨Z⟩⟩ := c.exists_sliced_regularZeroCoordinates hReal h₀ hz
  let : NormedAddCommGroup S.ker := by
    let N := S.ker.normedAddCommGroup
    have htop : (inferInstance : TopologicalSpace S.ker) =
        N.toMetricSpace.toUniformSpace.toTopologicalSpace := by rfl
    exact
      { toNorm := N.toNorm
        toAddCommGroup := S.ker.addCommGroup
        toMetricSpace := N.toMetricSpace.replaceTopology htop
        dist_eq := N.dist_eq }
  let : NormedSpace ℝ S.ker :=
    { __ := S.ker.module
      norm_smul_le a x := norm_smul_le a (x.val : c.slice.ker) }
  let : FiniteDimensional ℝ S.ker := hFinite
  have hb : b ∈ c.quotientChart.source := by
    rw [hReal.2.2.1]
    exact h₀
  have hbZ : b ∈ Z.chart.source := by
    rw [Z.chart_source]
    exact Z.neighborhood_zero
  have hModel : LocalOpenModel v S.ker :=
    localOpenModel_of_actual_chart_composite c.quotientChart Z.chart b hb hbZ hB hqB
  obtain ⟨_,_,_,hSurj,hIx⟩ := hReal.2.2.2.2 0 h₀ hz
  obtain ⟨_,_,_,_,_,hDiff,_⟩ := hIx
  have hDiff' : S.index = D.index - 1 := hDiff
  have hf : Module.finrank ℝ S.ker = 1 ↔ D.index = 2 := by
    rw [ContinuousLinearMap.index_of_surjective S hSurj] at hDiff'
    omega
  have hTopo := localOpenModel_real_iff_finrank_eq_one (K := S.ker) hModel
  exact hTopo.trans hf

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.localIntervalAt_zero_iff_full_index_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.localIntervalAt_zero_iff_full_index_two
