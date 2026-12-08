module

public import JainFirst.Unconditional.NativeInteriorCharts.BaseRank
public import JainFirst.Pairwise.NativeBaseStageOriginalPacketQuotient
public import JainFirst.Native.StripChartKernelBoundRealCoordinate
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.NativeInterface.V2.Strips

/-! The same retained empty-stage derivative has positive index for each actual moving limit, and native index one isolates precisely its original strip quotient point. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
open JainFirst.Unconditional.NativeInteriorCharts
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.SelectedTranslation JainFirst.Unconditional.SelectedEndJets
open JainFirst.Pairwise.GraphCoefficients JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeBaseStageRetained
open JainFirst.Pairwise.NativeSelectedStageSmooth JainFirst.Pairwise.NativeSelectedStageQuotient
open JainFirst.Pairwise.NativeBaseStageCoverage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => D → UnitSphere
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "B₁" => nativeStageBrane (∅ : Finset E)

local instance baseLocalFullnessExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance baseLocalFullnessManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- On the original native phase slice, the same retained product index is positive
and index one isolates the actual orbit. No new weight, datum or product chart is selected. -/
theorem retained_base_index_positive_and_isolated_of_one
    {ε δ cap rate : ℝ} {axes : D → Vec3} {F : TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    {i o : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) i o) (hn : u.Nonstationary)
    (Q : RetainedBaseProductChoice G φ F aL P δ i o u) :
    0 < (fderiv ℝ Q.chart.sectionMap Q.center).index ∧
      ((fderiv ℝ Q.chart.sectionMap Q.center).index = 1 →
        IsOpen ({stripPoint (P.data ∅) i o ⟨u,hn⟩} : Set (StripModuli i o))) := by
  obtain ⟨_,hAcc,_⟩ :=
    originalLocalPacket_nativeFields ε P.local_pos P.local_lt_pi rate δ F aL hPacket
  have hδ : 0 < δ := hAcc.2.1
  obtain ⟨baseRate,hEndRate,hEnds⟩ :=
    baseStage_ambientQuotientEndJets_of_originalLocalPacket G φ F aL P hPacket i o
  obtain ⟨C,hCert,hFred⟩ := exists_baseStage_quotientFredholmSection G φ P hδ hCap hδcap u
  have hH := base_height G φ P
  have hOnto : Surjective C.linearization :=
    Unconditional.StageGluing.BaseCorrection.Onto.baseSectionOnto G φ
      P.local_pos P.local_lt_pi hPacket hCap hδcap P u (baseAxes G φ ε) hH C hCert
  have hRank := baseExterior_full_index_eq_retained_product G φ F aL P hPacket u Q
    (baseAxes G φ ε) hH C hFred hOnto
  have hDerivative : HasFDerivAt C.chart.sectionMap C.linearization 0 := C.hasFDerivAt
  have hFredChart : (fderiv ℝ C.chart.sectionMap 0).IsFredholm := by
    rw [hDerivative.fderiv]
    exact hFred
  have hOntoChart : Surjective (fderiv ℝ C.chart.sectionMap 0) := by
    rw [hDerivative.fderiv]
    exact hOnto
  obtain ⟨hInverse,orbit,phase,f,hOrbitKer,_,hShiftDerivative,hLift⟩ :=
    exists_completedPhysicalSection_realizedSlicePhase G φ C hδ hEndRate hH hEnds hn hFred
  obtain ⟨_,_,_,Norbit,hNorbit,hNorbit0,_,hOrbit⟩ :=
    exists_completedPhysicalSection_smoothAction_retainingPhase G φ C hδ hEndRate hH hEnds
      hFred hOnto orbit phase f hLift hShiftDerivative
  obtain ⟨Nreg,hNreg,hNreg0,_,hRegular⟩ :=
    C.chart.exists_open_regular_neighborhood_of_center C.realized C.tube.zero_mem_region
      hFredChart hOntoChart
  let K := Norbit ∩ Nreg
  have hK : IsOpen K := hNorbit.inter hNreg
  have hK0 : (0 : StripW1p δ C.planes 4) ∈ K := ⟨hNorbit0,hNreg0⟩
  obtain ⟨N,hN,hN0,hNphase,hNK,r,hr,hEmbedding,hCentre⟩ :=
    exists_completedPhysicalSection_nativeSliceEmbedding G φ C hn phase hInverse K hK hK0
      (fun b hb hz ↦ exists_nativeStrip_of_completedPhysicalZero G φ C hδ hH b
        (phase.window_region hb) hz)
  let c₀ := C.chart.restrict N
  have hReal₀ : c₀.SectionRealized (P.data ∅) i o B₀ B₁ :=
    C.realized.restrict hN (fun _ hb ↦ phase.window_region (hNphase hb))
  obtain ⟨c,hKeep,_,hReal,_⟩ :=
    c₀.exists_realized_stripChart_retaining_slice (P.data ∅) i o phase.slice hReal₀
      ⟨u,hn⟩ r hCentre hr hEmbedding
      (fun b hb hz ↦ hOrbit b (hNK hb).1 hz)
      (fun b hb _ ↦ hRegular b (hNK hb).2)
  have h0 : (0 : StripW1p δ c.planes 4) ∈ c.region := by
    rw [hKeep]
    exact hN0
  have hMap : c.map 0 = u.map := by
    rw [hKeep]
    exact C.chart_centre.2.1
  have hZero : c.sectionMap 0 = 0 := by
    rw [hKeep]
    exact C.chart_centre.2.2
  have hq := c.quotient_zero_eq_stripPoint hReal u hn hMap h0 hZero
  have hi : (fderiv ℝ c.sectionMap 0).index =
      (fderiv ℝ Q.chart.sectionMap Q.center).index := by
    rw [hKeep]
    change (fderiv ℝ C.chart.sectionMap 0).index = _
    rw [hDerivative.fderiv]
    exact hRank
  have hNZ : orbit ≠ 0 := by
    intro he
    have hv : (0 : ℝ) = 1 := calc
      (0 : ℝ) = phase.slice 0 := (map_zero _).symm
      _ = phase.slice orbit := congrArg (fun z : StripW1p δ C.planes 4 ↦ phase.slice z) he.symm
      _ = 1 := phase.slice_normalized
    exact zero_ne_one hv
  have hPos := regular_index_pos C.linearization hFred hOnto orbit hNZ hOrbitKer
  rw [hRank] at hPos
  refine ⟨hPos,fun hOne ↦ ?_⟩
  let b : {x : c.slice.ker // c.sectionMap x.val = 0} := ⟨0,hZero⟩
  have hb : b ∈ c.quotientChart.source := by
    rw [hReal.2.2.1]
    exact h0
  have hOpen := c.isolated_of_full_index_one hReal b hb (hi.trans hOne)
  rwa [hq] at hOpen

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.retained_base_index_positive_and_isolated_of_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.retained_base_index_positive_and_isolated_of_one
