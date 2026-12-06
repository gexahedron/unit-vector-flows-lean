module

public import JainFirst.Native.StripSlicedZeroCoordinates
public import JainFirst.Pairwise.TrineSpatialGluingNativeCurveImplicit
public import JainFirst.Analysis.NativeCurveLocalFullness
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Analysis
import all Mathlib.Topology.OpenPartialHomeomorph.Composition
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Real coordinates at index two in the original native strip quotient

The realized chart and its full derivative are the same supplied objects.
Its physical translation slice has index one, so the implicit function
theorem gives a real coordinate on its zero set. Composing with that very
chart's quotient homeomorphism gives a real coordinate on the original
native translation quotient. No comparison of independently chosen
section charts or Fredholm indices is assumed.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.StripChart

open JainFirst.Floer JainFirst.Analysis
open JainFirst.Pairwise.TrineAmbient.GluingNativeCurve

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance indexTwoRealCoordinateExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : PairData (form := form)} {L₀ L₁ : Set M}
  {input output : Chord A L₀ L₁} {δ : ℝ} {lower upper : BraneData I M}

/-- Full index two on the literal realized chart gives a real coordinate
at any of its sliced zeros, including a nonzero original centre. -/
theorem exists_realCoordinate_of_full_index_two
    [CompleteSpace E]
    (c : StripChart A input output 4 δ) (hReal : c.Realized A input output lower upper)
    (z : c.slice.ker) (hz : z.val ∈ c.region) (hZero : c.sectionMap z.val = 0)
    (hIndex : (fderiv ℝ c.sectionMap z.val).index = 2) :
    ∃ e : OpenPartialHomeomorph (StripModuli input output) ℝ,
      c.quotientChart ⟨z, hZero⟩ ∈ e.source ∧ e (c.quotientChart ⟨z, hZero⟩) = 0 := by
  let : NormedAddCommGroup c.slice.ker := by
    let N := c.slice.ker.normedAddCommGroup
    have htop : (inferInstance : TopologicalSpace c.slice.ker) =
        N.toMetricSpace.toUniformSpace.toTopologicalSpace := by rfl
    exact
      { toNorm := N.toNorm
        toAddCommGroup := c.slice.ker.addCommGroup
        toMetricSpace := N.toMetricSpace.replaceTopology htop
        dist_eq := N.dist_eq }
  let : NormedSpace ℝ c.slice.ker :=
    { __ := c.slice.ker.module
      norm_smul_le a x := norm_smul_le a (x.val : StripW1p δ c.planes 4) }
  let : CompleteSpace (StripW1p δ c.planes 4) := Submodule.topologicalClosure.completeSpace _
  let : CompleteSpace c.slice.ker := c.slice.isClosed_ker.completeSpace_coe
  let f : c.slice.ker → StripLp (E := E) 4 := fun x ↦ c.sectionMap x.val
  let L : c.slice.ker →L[ℝ] StripLp (E := E) 4 :=
    (fderiv ℝ c.sectionMap z.val).comp c.slice.ker.subtypeL
  let U : Set c.slice.ker := Subtype.val ⁻¹' c.region
  obtain ⟨_, _, _, _, hOpen, _, _, hSmooth, _⟩ := hReal.1
  obtain ⟨_, _, hDerivative, hSurj, hSlice⟩ := hReal.2.2.2.2 z.val hz hZero
  obtain ⟨_, _, _, _, hFred, hSliceIndex, _⟩ := hSlice
  have hLIndex : L.index = 1 := by
    change ((fderiv ℝ c.sectionMap z.val).comp c.slice.ker.subtypeL).index = 1
    rw [hSliceIndex, hIndex]
    norm_num
  have hDim : Module.finrank ℝ L.ker = 1 :=
    (ContinuousLinearMap.finrank_ker_eq_iff_index_eq L hSurj).2 hLIndex
  have hU : IsOpen U := hOpen.preimage continuous_subtype_val
  have hf : ContDiffOn ℝ ∞ f U :=
    hSmooth.comp c.slice.ker.subtypeL.contDiff.contDiffOn (fun _ hx ↦ hx)
  have hL : HasFDerivAt f L z := hDerivative.comp z c.slice.ker.subtypeL.hasFDerivAt
  obtain ⟨model⟩ := exists_implicitCurveData f L z hZero U hU hz hf hL hFred hSurj hDim
  let e := c.quotientChart.symm.trans model.chart
  have hSub : model.chart.source ⊆ c.quotientChart.source := by
    intro x hx
    rw [hReal.2.2.1]
    exact model.source_subset x hx
  have hzSource : (⟨z, hZero⟩ : {x : c.slice.ker // f x = 0}) ∈
      c.quotientChart.source := hSub model.center_mem
  refine ⟨e, ⟨c.quotientChart.map_source hzSource, ?_⟩, ?_⟩
  · change c.quotientChart.symm (c.quotientChart ⟨z, hZero⟩) ∈ model.chart.source
    rw [c.quotientChart.left_inv hzSource]
    exact model.center_mem
  · change model.chart (c.quotientChart.symm (c.quotientChart ⟨z, hZero⟩)) = 0
    rw [c.quotientChart.left_inv hzSource]
    exact model.center_zero

/-- The centre of a realized chart is the original strip's quotient point
when its compactified map is literally that strip's map. -/
theorem quotient_zero_eq_stripPoint
    (c : StripChart A input output 4 δ) (hReal : c.Realized A input output lower upper)
    (g : Strip input output) (hn : g.Nonstationary)
    (hMap : c.map 0 = g.map) (h0 : (0 : StripW1p δ c.planes 4) ∈ c.region)
    (hZero : c.sectionMap 0 = 0) :
    c.quotientChart ⟨0, hZero⟩ = stripPoint A input output ⟨g, hn⟩ := by
  let b : {x : c.slice.ker // x.val ∈ c.region ∧ c.sectionMap x.val = 0} :=
    ⟨0, h0, hZero⟩
  rw [hReal.2.2.2.1 b]
  apply Quotient.sound
  refine ⟨0, fun s t ↦ ?_⟩
  rw [add_zero]
  exact congrArg (fun m ↦ m (stripParameter s, t)) ((hReal.2.1 b).trans hMap)

/-- Real coordinates for the actual native strip represented by the same
index-two section, at the same weight and with the same full end chords. -/
theorem exists_realCoordinate_at_strip_of_full_index_two
    [CompleteSpace E]
    (c : StripChart A input output 4 δ) (hReal : c.Realized A input output lower upper)
    (g : Strip input output) (hn : g.Nonstationary)
    (hMap : c.map 0 = g.map) (h0 : (0 : StripW1p δ c.planes 4) ∈ c.region)
    (hZero : c.sectionMap 0 = 0) (hIndex : (fderiv ℝ c.sectionMap 0).index = 2) :
    ∃ e : OpenPartialHomeomorph (StripModuli input output) ℝ,
      stripPoint A input output ⟨g, hn⟩ ∈ e.source ∧ e (stripPoint A input output ⟨g, hn⟩) = 0 := by
  obtain ⟨e, he, he0⟩ := c.exists_realCoordinate_of_full_index_two hReal 0 h0 hZero hIndex
  rw [c.quotient_zero_eq_stripPoint hReal g hn hMap h0 hZero] at he he0
  exact ⟨e, he, he0⟩

end JainFirst.NativeInterface.V2.StripChart
