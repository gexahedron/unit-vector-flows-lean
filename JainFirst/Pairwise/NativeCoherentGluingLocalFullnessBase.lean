module

public import JainFirst.Pairwise.NativeBaseStageLocalFullnessProduct
public import JainFirst.Pairwise.NativeBaseStageOriginalPacketQuotient
public import JainFirst.Native.StripChartKernelBoundRealCoordinate
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.NativeInterface.V2.Strips

/-!
# Real native coordinates for the original base-stage gluing strip

The original packet supplies the actual ambient end jets at its unchanged
weight. The original base-model cap supplies a Fredholm completed physical
section of the given strip. Its kernel is bounded by the exact retained
product index through the finite-active comparison theorem.

The native quotient construction retains that same completed section
under a restriction of its region. Thus the kernel bound is read on the
literal full derivative of the realized quotient chart. Nonisolation then
forces full index two and gives a real coordinate at the original native
quotient point. No equality between independently chosen indices is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeBaseStageLocalFullness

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

/-- The exact retained product index gives a real coordinate in the
original base native quotient at any nonisolated nonstationary strip.
The packet, weight, base-model cap, full chords and strip are unchanged.
The realized quotient chart restricts the same completed physical section
whose actual kernel is bounded by the retained product comparison. -/
theorem baseStage_exists_realCoordinate_of_retained_index_two
    {ε δ cap rate : ℝ} {axes : D → Vec3} {F : TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    {i o : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) i o) (hn : u.Nonstationary)
    (Q : RetainedBaseProductChoice G φ F aL P δ i o u)
    (hIndex : (fderiv ℝ Q.chart.sectionMap Q.center).index = 2)
    (hNonisolated : ¬ IsOpen ({stripPoint (P.data ∅) i o ⟨u,hn⟩} : Set (StripModuli i o))) :
    ∃ e : OpenPartialHomeomorph (StripModuli i o) ℝ,
      stripPoint (P.data ∅) i o ⟨u,hn⟩ ∈ e.source ∧
      e (stripPoint (P.data ∅) i o ⟨u,hn⟩) = 0 := by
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
  have hBound : Module.finrank ℝ C.linearization.ker ≤ 2 :=
    baseExterior_ker_finrank_le_two_of_retained_index_two G φ F aL P hPacket u Q hIndex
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
  have hFullBound : Module.finrank ℝ (fderiv ℝ c.sectionMap 0).ker ≤ 2 := by
    rw [hKeep]
    change Module.finrank ℝ (fderiv ℝ C.chart.sectionMap 0).ker ≤ 2
    rw [hDerivative.fderiv]
    exact hBound
  exact c.exists_realCoordinate_at_strip_of_kernel_le_two_of_not_isolated
    hReal u hn hMap h0 hZero hFullBound hNonisolated

end JainFirst.Pairwise.NativeBaseStageLocalFullness

/-- info: 'JainFirst.Pairwise.NativeBaseStageLocalFullness.baseStage_exists_realCoordinate_of_retained_index_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageLocalFullness.baseStage_exists_realCoordinate_of_retained_index_two
