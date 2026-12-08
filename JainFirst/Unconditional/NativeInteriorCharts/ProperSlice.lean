module

public import JainFirst.Unconditional.NativeInteriorCharts.ChartIndex
public import JainFirst.Native.StripChartKernelBoundRealCoordinate
public import JainFirst.Pairwise.NativeSelectedStageNativeQuotientCoverage
import all JainFirst.Pairwise.NativeSelectedStageNativeQuotientCoverage
import all JainFirst.NativeInterface.V2.Strips

/-! The original selected proper-stage zero and the exact phase slice
give the full-index-two characterization without replacing the section. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorCharts

open Floer Floer.V4 NativeInterface.V2
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedSection
  JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.StageRegularity
  JainFirst.Pairwise JainFirst.Pairwise.NativeSelectedStageCoverage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {a : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- At the orbit of the actual originally selected proper-stage strip,
the existing realized chart produces precisely its full derivative minus
one as the local quotient dimension, also in any open class subspace. -/
theorem proper_stage_localInterval_iff_selected_full_index_two
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    (hRegular : AllStripsRegular G φ P hw)
    {s : Finset E} (hs : s ≠ ∅) {input output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) input output) (hn : u.Nonstationary)
    {B : Set (Floer.StripModuli input output)} (hB : IsOpen B)
    (hBu : stripPoint (P.data s) input output ⟨u,hn⟩ ∈ B) :
    LocalOpenModel (⟨stripPoint (P.data s) input output ⟨u,hn⟩,hBu⟩ : B) ℝ ↔
      (selectedSection G φ P hw hs u).linearization.index = 2 := by
  obtain ⟨_,_,N,c,_,hN₀,_,hc,_,hReal,_,_,hz,_⟩ :=
    selectedMember_nativeQuotientCharts G φ P hw hRegular s hs input output u hn
  let C := selectedSection G φ P hw hs u
  have h₀ : (0 : StripW1p δ c.planes 4) ∈ c.region := by
    rw [hc]
    exact hN₀
  have hMap : c.map 0 = u.map := by
    rw [hc]
    exact C.chart_centre.2.1
  have hq : c.quotientChart ⟨0,hz⟩ = stripPoint (P.data s) input output ⟨u,hn⟩ :=
    c.quotient_zero_eq_stripPoint hReal u hn hMap h₀ hz
  have hi : (fderiv ℝ c.sectionMap 0).index = C.linearization.index := by
    rw [hc]
    change (fderiv ℝ C.chart.sectionMap 0).index = C.linearization.index
    have hDerivative : HasFDerivAt C.chart.sectionMap C.linearization 0 := C.hasFDerivAt
    rw [hDerivative.fderiv]
  have hBc : c.quotientChart ⟨0,hz⟩ ∈ B := by rw [hq]; exact hBu
  have H := localIntervalAt_zero_iff_full_index_two c hReal h₀ hz hB hBc
  have he : (⟨c.quotientChart ⟨0,hz⟩,hBc⟩ : B) =
      ⟨stripPoint (P.data s) input output ⟨u,hn⟩,hBu⟩ := Subtype.ext hq
  rw [hi,he] at H
  exact H

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.proper_stage_localInterval_iff_selected_full_index_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.proper_stage_localInterval_iff_selected_full_index_two
