module

public import JainFirst.Unconditional.NativeBaseIndexTwoBreaking.KernelBound
public import JainFirst.Pairwise.NativeBaseStageOriginalPacketQuotient
public import JainFirst.Native.StripChartKernelBoundRealCoordinate
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.NativeInterface.V2.Strips

/-!
# Index-one isolation at the retained base product

The actual native quotient chart restricts the same completed physical
section whose kernel is bounded by the original retained product index.
At retained index one, its normalized translation direction forces full
index one and its sliced zero is isolated.  No index is transferred
between unrelated charts, and the original packet and weight are fixed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeBaseIndexTwoBreaking

open JainFirst.Pairwise JainFirst.Pairwise.NativeBaseStageLocalFullness
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.SelectedTranslation JainFirst.Unconditional.SelectedEndJets
open JainFirst.Pairwise.GraphCoefficients JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.OrdinaryStagePreglue NativeBaseStage NativeBaseStageRetained
open NativeSelectedStageSmooth NativeSelectedStageQuotient NativeBaseStageCoverage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512

section General

variable {X H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : NativeInterface.PairData (form := form)} {L₀ L₁ : Set M}
  {input output : NativeInterface.Chord A L₀ L₁} {δ : ℝ} {lower upper : BraneData I M}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A one-dimensional upper bound on the actual full kernel makes the
original nonstationary quotient point isolated.  The realized chart's
translation direction supplies the matching lower bound. -/
theorem isolated_at_strip_of_kernel_le_one
    (c : StripChart A input output 4 δ) (hReal : c.Realized A input output lower upper)
    (g : NativeInterface.Strip input output) (hn : g.Nonstationary)
    (hMap : c.map 0 = g.map) (h0 : (0 : StripW1p δ c.planes 4) ∈ c.region)
    (hZero : c.sectionMap 0 = 0)
    (hBound : Module.finrank ℝ (fderiv ℝ c.sectionMap 0).ker ≤ 1) :
    IsOpen ({(stripPoint A input output ⟨g, hn⟩)} : Set (StripModuli input output)) := by
  let b : {x : c.slice.ker // c.sectionMap x.val = 0} := ⟨0, hZero⟩
  have hb : b ∈ c.quotientChart.source := by
    rw [hReal.2.2.1]
    exact h0
  let D : StripW1p δ c.planes 4 →L[ℝ] StripLp (E := X) 4 :=
    fderiv ℝ c.sectionMap b.val.val
  have hbRegion : b.val.val ∈ c.region := by rwa [hReal.2.2.1] at hb
  obtain ⟨_, _, _, hSurj, hSlice⟩ := hReal.2.2.2.2 b.val.val hbRegion b.property
  obtain ⟨hNorm, hKernel, _, hFred, _, _, _⟩ := hSlice
  have hFullSurj : Surjective D := by
    intro y
    obtain ⟨x, hx⟩ := hSurj y
    exact ⟨x.val, hx⟩
  let : FiniteDimensional ℝ D.ker := hFred.finite_ker
  have hKerNe : D.ker ≠ ⊥ := by
    intro hBot
    have hInjective : Injective D := LinearMap.ker_eq_bot.1 hBot
    have hOrbitZero := hInjective (hKernel.trans (map_zero D).symm)
    have hBad : (0 : ℝ) = 1 := by
      simpa only [hOrbitZero, map_zero] using hNorm
    exact zero_ne_one hBad
  have hLower : 1 ≤ Module.finrank ℝ D.ker :=
    (Submodule.one_le_finrank_iff (R := ℝ) (S := D.ker)).2 hKerNe
  have hFullDim := ContinuousLinearMap.index_of_surjective D hFullSurj
  change Module.finrank ℝ D.ker ≤ 1 at hBound
  have hOne : D.index = 1 := by omega
  have hOpen := c.isolated_of_full_index_one hReal b hb hOne
  change IsOpen ({c.quotientChart ⟨0, hZero⟩} : Set (StripModuli input output)) at hOpen
  rwa [c.quotient_zero_eq_stripPoint hReal g hn hMap h0 hZero] at hOpen

end General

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

/-- Index one on the exact retained base product makes the original
native quotient point isolated.  The actual Fredholm section, normalized
phase and quotient chart are constructed at the unchanged packet weight. -/
theorem baseStage_isolated_of_retained_index_one
    {ε δ cap rate : ℝ} {axes : D → Vec3} {F : TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    {i o : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) i o) (hn : u.Nonstationary)
    (Q : RetainedBaseProductChoice G φ F aL P δ i o u)
    (hIndex : (fderiv ℝ Q.chart.sectionMap Q.center).index = 1) :
    IsOpen ({(stripPoint (P.data ∅) i o ⟨u,hn⟩)} : Set (StripModuli i o)) := by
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
  have hBound : Module.finrank ℝ C.linearization.ker ≤ 1 :=
    baseExterior_ker_finrank_le_of_retained_index G φ F aL P hPacket u Q 1 hIndex
      (baseAxes G φ ε) hH C
  have hDerivative : HasFDerivAt C.chart.sectionMap C.linearization 0 := C.hasFDerivAt
  have hFredChart : (fderiv ℝ C.chart.sectionMap 0).IsFredholm := by
    rw [hDerivative.fderiv]
    exact hFred
  have hOntoChart : Surjective (fderiv ℝ C.chart.sectionMap 0) := by
    rw [hDerivative.fderiv]
    exact hOnto
  obtain ⟨hInverse,orbit,phase,f,_,_,hShiftDerivative,hLift⟩ :=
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
  have hFullBound : Module.finrank ℝ (fderiv ℝ c.sectionMap 0).ker ≤ 1 := by
    rw [hKeep]
    change Module.finrank ℝ (fderiv ℝ C.chart.sectionMap 0).ker ≤ 1
    rw [hDerivative.fderiv]
    exact hBound
  exact isolated_at_strip_of_kernel_le_one c hReal u hn hMap h0 hZero hFullBound

end JainFirst.Unconditional.NativeBaseIndexTwoBreaking
