module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityCompactSelected

public import JainFirst.Unconditional.ContinuationActualIndex.CompactIndexIncoming
public import JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Unconditional.ContinuationEndJets.CompactContinuation

public import JainFirst.Unconditional.FixedContinuationEnergy.CompactBound
public import JainFirst.Unconditional.FixedContinuationEnergy.Outgoing
public import JainFirst.Unconditional.FixedContinuationEnergy.Vertex
public import JainFirst.Unconditional.ContinuationActualIndex.CompactIndexSelected
public import JainFirst.Pairwise.NativeStageClosedArea

/-! The two supplied compact members can differ. The incoming comparisons
use the retained ordinary weight on their ordinary side. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open Unconditional.ContinuationData Unconditional.ContinuationEndJets
  Unconditional.ContinuationWeight Unconditional.OrdinaryStage
open GraphTrace NativeCylindricalOriginalEnds NativeCylindricalReindex NativeCylindricalGraph
open GraphCoefficients.NativeVertexSupport NativeCylindricalMemberCapAssembly
  NativeCylindricalCommonWeightPicker Unconditional.CylindricalEndData
  Unconditional.CylindricalEndData.Boundary Unconditional.CylindricalAlignedMembers
open NativeSelectedContinuationFredholm

open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 160000
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "D" => Dart E
local notation "I" => sphereProductModel D
local notation "Target" => D → UnitSphere
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "X" => graphBranes G φ Floer.V2.Label.vertex
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i
local notation "Λ" => HilbertParameters
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Ambient" => D → Vec3
local notation "Point" => ℝ × ℝ
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre Ambient
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
  (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}

set_option synthInstance.maxHeartbeats 160000 in
local instance energySelectedJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

open JainFirst.Unconditional.FixedContinuationEnergy

local instance : SimplyConnectedSpace (Dart E → UnitSphere) :=
  GraphCoefficients.NativeStageArea.compactStageAmbient_simplyConnected (E := E)

def SelectedCompactFamilyBounded (pminus pplus : Λ) (i : Finset E × Bool)
    (K : CompactContinuationFamily (Q.data pminus i) (Q.data pplus i))
    (δ : ℝ) (c : Λ) : Prop :=
  ∀ (input : nativeTraceEndFamilyChord G hR small edge (Q.data pplus i) i)
    (output : nativeTraceEndFamilyChord G hR small edge (Q.data pminus i) i),
    CompactBound (Z := Jet) X (Y i) K.family δ c input output

theorem selectedCompact_bounded {δ : ℝ}
    (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (pminus pplus : Λ) (i : Finset E × Bool)
    (K : CompactContinuationFamily (Q.data pminus i) (Q.data pplus i)) (c : Λ)
    (hi : SelectedCompactFamilyIndexed G φ edge pminus pplus i K δ c) :
    SelectedCompactFamilyBounded G φ edge pminus pplus i K δ c := by
  intro input output
  refine compact_bound X (Y i) K.family δ c input output
    (graphBranes_support G φ Floer.V2.Label.vertex) rfl
    (Floer.V4.graphBranes_valid G φ _) (nativeTraceEndStageBrane_valid hR small edge i)
    (vertex_calibrated G φ) (trace_calibrated G φ hR small edge (Q.data pplus i) i)
    (hi input output) ?_
  intro u
  obtain ⟨rp,hrp,hδp,hJetp⟩ := selectedCompact_endJetsAt G φ edge hRate pplus i false
    (s₀ := 1) (K.family.exact_positive c) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u input rfl
  obtain ⟨rn,hrn,hδn,hJetn⟩ := selectedCompact_endJetsAt G φ edge hRate pminus i true
    (s₀ := 0) (K.family.exact_negative c) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u output rfl
  exact ⟨rp,rn,hrp,hrn,hδp,hδn,hJetp,hJetn,
    continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1
      output.property.2.2.1 hrp hrn hJetp hJetn⟩

section Incoming

variable {ordinaryAxes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : Λ} (P : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E) (p : Λ)

local notation "A" => P.data s
local notation "B" => Q.data p (s,false)
local notation "Yin" => Y (s,false)

variable {δ : ℝ}
  (hOrd : ∀ P : OrdinaryStageFamily G φ ordinaryAxes F aL,
    OrdinaryStageAllStagesAdmissible G φ P δ)
  (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)

def OrdinaryToSelectedIncomingFamilyBounded (K : CompactContinuationFamily A B)
    (δ : ℝ) (c : Λ) : Prop :=
  ∀ (input : nativeTraceEndFamilyChord G hR small edge B (s,false))
    (output : mixedStageChord G A s),
    CompactBound (Z := Jet) X Yin K.family δ c input (ordinaryChord_asCompactIncoming G edge hR s output)

include hOrd hRate in
theorem ordinaryToSelectedIncoming_bounded
    (K : CompactContinuationFamily A B) (c : HilbertParameters)
    (hi : OrdinaryToSelectedIncomingFamilyIndexed G φ edge P s p K δ c) :
    OrdinaryToSelectedIncomingFamilyBounded G φ edge P s p K δ c := by
  intro input output
  have hTrack := compactIncoming_support_eq edge hR s
  refine compact_bound X Yin K.family δ c input (ordinaryChord_asCompactIncoming G edge hR s output)
    (graphBranes_support G φ Floer.V2.Label.vertex) rfl
    (Floer.V4.graphBranes_valid G φ _) (nativeTraceEndStageBrane_valid hR small edge (s,false))
    (vertex_calibrated G φ) (trace_calibrated G φ hR small edge A (s,false))
    (hi input output) ?_
  intro u
  obtain ⟨rp,hrp,hδp,hJetp⟩ := selectedCompact_endJetsAt G φ edge hRate p (s,false) false
    (s₀ := 1) (K.family.exact_positive c) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u input rfl
  obtain ⟨rn,hrn,hδn,hJetn⟩ := ordinaryStage_endJetsAt G φ P s (hOrd P) true
    (s₀ := 0) (K.family.exact_negative c) (fun _ _ ↦ rfl) (fun _ _ ↦ hTrack) u output rfl
  exact ⟨rp,rn,hrp,hrn,hδp,hδn,hJetp,hJetn,
    continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1
      output.property.2.2.1 hrp hrn hJetp hJetn⟩

def SelectedIncomingToOrdinaryFamilyBounded (K : CompactContinuationFamily B A)
    (δ : ℝ) (c : Λ) : Prop :=
  ∀ (input : mixedStageChord G A s)
    (output : nativeTraceEndFamilyChord G hR small edge B (s,false)),
    CompactBound (Z := Jet) X Yin K.family δ c (ordinaryChord_asCompactIncoming G edge hR s input) output

include hOrd hRate in
theorem selectedIncomingToOrdinary_bounded
    (K : CompactContinuationFamily B A) (c : HilbertParameters)
    (hi : SelectedIncomingToOrdinaryFamilyIndexed G φ edge P s p K δ c) :
    SelectedIncomingToOrdinaryFamilyBounded G φ edge P s p K δ c := by
  intro input output
  have hTrack := compactIncoming_support_eq edge hR s
  refine compact_bound X Yin K.family δ c (ordinaryChord_asCompactIncoming G edge hR s input) output
    (graphBranes_support G φ Floer.V2.Label.vertex) rfl
    (Floer.V4.graphBranes_valid G φ _) (nativeTraceEndStageBrane_valid hR small edge (s,false))
    (vertex_calibrated G φ) (trace_calibrated G φ hR small edge A (s,false))
    (hi input output) ?_
  intro u
  obtain ⟨rp,hrp,hδp,hJetp⟩ := ordinaryStage_endJetsAt G φ P s (hOrd P) false
    (s₀ := 1) (K.family.exact_positive c) (fun _ _ ↦ rfl) (fun _ _ ↦ hTrack) u input rfl
  obtain ⟨rn,hrn,hδn,hJetn⟩ := selectedCompact_endJetsAt G φ edge hRate p (s,false) true
    (s₀ := 0) (K.family.exact_negative c) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u output rfl
  exact ⟨rp,rn,hrp,hrn,hδp,hδn,hJetp,hJetn,
    continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1
      output.property.2.2.1 hrp hrn hJetp hJetn⟩

end Incoming

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
