module

public import JainFirst.Pairwise.NativeBaseStageQuotientFredholm
public import JainFirst.Native.StripCenterRegularNeighborhood
public import JainFirst.Native.StripQuotientChartRetainedSlice
public import JainFirst.Pairwise.NativeBaseStageRealizedQuotientPhase
public import JainFirst.Pairwise.NativeBaseStageRepresentedQuotient
public import JainFirst.Pairwise.NativeBaseStageSmoothTranslation
public import JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.Base
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore

/-! Assemble an actual realized slice of the original empty-stage completed
physical section. The represented carriers and nearby shift jets are kept
explicitly separate from the open regularity and realization assembly. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.SelectedTranslation JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedSection
open JainFirst.Pairwise.NativeSelectedStageSmooth JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.OrdinaryStagePreglue JainFirst.Pairwise.GraphCoefficients NativeBaseStageRetained
open JainFirst.Unconditional.SelectedEndJets NativeSelectedStageQuotient NativeBaseStageCoverage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => D → UnitSphere
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "B₁" => nativeStageBrane (∅ : Finset E)

local instance baseSliceExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance baseSliceManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- The original certified empty-stage section has a realized slice chart
at the original weight, for every native nonstationary centre. The same
constructed phase controls the nearby physical shift and the native
quotient embedding. The end-rate bound is explicit, never obtained by
shrinking the weight after selection. -/
theorem exists_baseStage_realizedSlice_of_endJets
    {ε δ cap rate baseRate : ℝ} {a : D → Vec3} {F : TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ a F aL)
    (hε : 0 < ε) (hπ : ε < Real.pi) (hδ : 0 < δ)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap) (hEndRate : δ < baseRate)
    {i o : mixedStageChord G (P.data ∅) ∅} (hEnds : AmbientEndJets G (P.data ∅) ∅ i o baseRate)
    (u : Strip (P.data ∅) i o) (hn : u.Nonstationary) :
    ∃ c : StripChart (P.data ∅) i o 4 δ,
      c.Realized (P.data ∅) i o B₀ B₁ ∧
      stripPoint (P.data ∅) i o ⟨u,hn⟩ ∈ c.quotientChart.target := by
  obtain ⟨C,hCert,hFred⟩ := exists_baseStage_quotientFredholmSection G φ P hδ hCap hδcap u
  have hH := base_height G φ P
  have hOn : Surjective C.linearization :=
    Unconditional.StageGluing.BaseCorrection.Onto.baseSectionOnto G φ
      hε hπ hPacket hCap hδcap P u (baseAxes G φ ε) hH C hCert
  obtain ⟨hInv,orbit,Q,f,_,_,hDerivative,hLift⟩ :=
    exists_completedPhysicalSection_realizedSlicePhase G φ C hδ hEndRate hH hEnds hn hFred
  obtain ⟨_,_,_,Norbit,hNorbit,hNorbit0,_,hOrbit⟩ :=
    exists_completedPhysicalSection_smoothAction_retainingPhase G φ C hδ hEndRate hH hEnds
      hFred hOn orbit Q f hLift hDerivative
  obtain ⟨Nreg,hNreg,hNreg0,_,hReg⟩ :=
    C.chart.exists_open_regular_neighborhood_of_center C.realized C.tube.zero_mem_region
      (C.hasFDerivAt.fderiv.symm ▸ hFred) (C.hasFDerivAt.fderiv.symm ▸ hOn)
  let K := Norbit ∩ Nreg
  have hK : IsOpen K := hNorbit.inter hNreg
  have hK0 : (0 : StripW1p δ C.planes 4) ∈ K := ⟨hNorbit0,hNreg0⟩
  obtain ⟨N,hN,_,hNQ,hNK,r,hr,hemb,hCentre⟩ :=
    exists_completedPhysicalSection_nativeSliceEmbedding G φ C hn Q hInv K hK hK0
      (fun b hb hz ↦ exists_nativeStrip_of_completedPhysicalZero G φ C hδ hH b
        (Q.window_region hb) hz)
  let c₀ := C.chart.restrict N
  have hReal : c₀.SectionRealized (P.data ∅) i o B₀ B₁ :=
    C.realized.restrict hN (fun _ hb ↦ Q.window_region (hNQ hb))
  obtain ⟨c,_,_,hc,hTarget⟩ :=
    c₀.exists_realized_stripChart_retaining_slice (P.data ∅) i o Q.slice hReal
      ⟨u,hn⟩ r hCentre hr hemb
      (fun b hb hz ↦ hOrbit b (hNK hb).1 hz) (fun b hb _ ↦ hReg b (hNK hb).2)
  exact ⟨c,hc,hTarget⟩

/-- Cover every base-stage quotient point using the exact same original
packet, positive weight and nonstationary native carrier. -/
theorem baseStage_realizedNativeQuotients_of_endJets
    {ε δ cap rate baseRate : ℝ} {a : D → Vec3} {F : TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ a F aL)
    (hε : 0 < ε) (hπ : ε < Real.pi) (hδ : 0 < δ)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap) (hEndRate : δ < baseRate)
    (hEnds : ∀ i o : mixedStageChord G (P.data ∅) ∅,
      AmbientEndJets G (P.data ∅) ∅ i o baseRate) :
    ∀ (i o : mixedStageChord G (P.data ∅) ∅) (q : Floer.StripModuli i o),
      ∃ c : StripChart (P.data ∅) i o 4 δ,
        c.Realized (P.data ∅) i o B₀ B₁ ∧ q ∈ c.quotientChart.target := by
  intro i o q
  induction q using Quotient.inductionOn with
  | _ u =>
    exact exists_baseStage_realizedSlice_of_endJets G φ P hε hπ hδ hPacket hCap hδcap hEndRate
      (hEnds i o) u.val u.property

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.exists_baseStage_realizedSlice_of_endJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.exists_baseStage_realizedSlice_of_endJets

/-- info: 'JainFirst.Pairwise.NativeBaseStage.baseStage_realizedNativeQuotients_of_endJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.baseStage_realizedNativeQuotients_of_endJets
