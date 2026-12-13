module

public import JainFirst.Validation.OriginalCompactMatchedRegularAt
public import JainFirst.Pairwise.NativeSelectedContinuationSelectedCompactReadoutSelection
public import JainFirst.Unconditional.ContinuationActualIndex.CompactIndexSelected
public import JainFirst.Unconditional.FixedContinuationChain.CompactActualK
import all JainFirst.Unconditional.ContinuationActualIndex.CompactIndexSelected
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Unconditional.ContinuationEndJets.CompactContinuation
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityData
import all JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.SignedSquareClassCore

/-! The directed RU level in the incoming-sphere round trip.  The old
regular chart can be centred at another parameter than the represented
zero.  Read both tails there, but take the state index at the supplied
zero, with the original member held fixed. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open Unconditional.ContinuationData Unconditional.ContinuationEndJets
  Unconditional.ContinuationWeight Unconditional.OrdinaryStage
open GraphTrace NativeCylindricalOriginalEnds NativeCylindricalReindex NativeCylindricalGraph
open GraphCoefficients.NativeVertexSupport NativeCylindricalMemberCapAssembly
  NativeCylindricalCommonWeightPicker Unconditional.CylindricalEndData
  Unconditional.CylindricalEndData.Boundary Unconditional.CylindricalAlignedMembers
open NativeSelectedContinuationFredholm
open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open JainFirst.Unconditional.FixedContinuationChain.Compact

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "D" => Dart E
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "X" => graphBranes G φ Floer.V2.Label.vertex
local notation "Λ" => HilbertParameters
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Ambient" => D → Vec3
local notation "Point" => ℝ × ℝ
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre Ambient
local notation "Jet" => Feature × (Point →L[ℝ] Feature)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

attribute [local instance] matchedKeptOSameRepresentedLpFour
  NativeSelectedContinuationRegularityReadoutCompactSelectedFeatureFinite
  compactSelectedRegularJetProperWithReadout

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
  (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
variable {ordinaryAxes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : Λ} (P : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E) (p : Λ)
  {δ : ℝ}

local notation "OrdinaryEnd" => P.data s
local notation "SelectedEnd" => Q.data p (s,false)
local notation "Yin" => nativeTraceEndStageBrane hR small edge (s,false)

/-- Per-witness RU application of the selected-incoming-to-ordinary
readout.  The output is the full selected chord and its entire linearized
flow; the input is the full ordinary chord with its own flow. -/
theorem compact_RU_retained_readout_represents
    (hOrd : OrdinaryStageAllStagesAdmissible G φ P δ)
    (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (RU : CompactContinuationFamily SelectedEnd OrdinaryEnd) (bu : Λ)
    (input : mixedStageChord G OrdinaryEnd s)
    (output : nativeTraceEndFamilyChord G hR small edge SelectedEnd (s,false))
    (u : ContinuationStrip (RU.family.data bu) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (Yin).support) input.val output.val)
    (C : RetainedNativeChart (Z := Jet) RU.family δ (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (Yin).support) (fun _ ↦ X) (fun _ ↦ Yin) input.val output.val)
    (g : ChartReadoutGeometry incl C)
    (x : StripW1p δ C.planes 4)
    (hD : (x,bu) ∈ C.stateDomain) (hx : x ∈ C.tube.core)
    (hm : C.tube.map x = u.map) (hz : C.sectionMap (x,bu) = 0)
    (hf : (fderiv ℝ (fun y ↦ C.sectionMap (y,bu)) x).IsFredholm)
    (hi : (fderiv ℝ (fun y ↦ C.sectionMap (y,bu)) x).index = C.stateLinearization.index)
    (hs : Surjective (fderiv ℝ (fun y ↦ C.sectionMap (y,bu)) x)) :
    Represents X Yin (endKey SelectedEnd output.val) (endKey OrdinaryEnd input.val)
      (signedSquareClass (stripLabels (X).support (Yin).support) false true u.map
        (fun t ↦ (graphBranes_support G φ Floer.V2.Label.vertex).symm.subset (u.atLower t))
        (fun t ↦ u.atUpper t))
      (fderiv ℝ (fun y ↦ C.sectionMap (y,bu)) x).index := by
  let _ : Nonempty (Dart E) := ⟨(edge,false)⟩
  let _ : (X).model.Boundaryless :=
    inferInstanceAs (ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))).Boundaryless
  let _ : IsManifold (X).model ∞ (X).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (Yin).model.Boundaryless := inferInstanceAs (nativeStageModel s).Boundaryless
  let _ : IsManifold (Yin).model ∞ (Yin).carrier :=
    (nativeTraceEndStageBrane_valid hR small edge (s,false)).1
  have hTrack := compactIncoming_support_eq edge hR s
  obtain ⟨gapMinus,hMinus⟩ := hSpec p
  obtain ⟨gapPlus,hWeightPlus,hSpecPlus⟩ := ordinaryCompactSpectra_at_retainedWeight
    G φ P hOrd s (ordinaryStage_is_base_or_height_of_chord G φ P s input) input
  let input' := ordinaryChord_asCompactIncoming G edge hR s input
  have hSpecPlus' : EndSpectralRealization OrdinaryEnd X Yin (chordFlow OrdinaryEnd 0) input' gapPlus :=
    selectedIncomingIndexed_spectral_of_sameChord (g := input) (g' := input') rfl
      (NativeSelectedContinuationSection.nativeTraceEndStageBrane_false_eq_nativeStageBrane
        edge hR small s).symm hSpecPlus
  have hEnd : ContinuationStripFullEndJets C.centre δ := by
    obtain ⟨rp,hrp,hδp,hJetp⟩ := ordinaryStage_endJetsAt G φ P s hOrd false
      (s₀ := 1) (RU.family.exact_positive C.centreParameter) (fun _ _ ↦ rfl) (fun _ _ ↦ hTrack) C.centre input rfl
    obtain ⟨rn,hrn,hδn,hJetn⟩ := selectedCompact_endJetsAt G φ edge hRate p (s,false) true
      (s₀ := 0) (RU.family.exact_negative C.centreParameter) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) C.centre output rfl
    exact ⟨rp,rn,hrp,hrn,hδp,hδn,hJetp,hJetn,
      continuationGlobalClosedStripJets_of_twoEnds C.centre input.property.2.2.1
        output.property.2.2.1 hrp hrn hJetp hJetn⟩
  have hC := compact_retained_readout_hasIndex X Yin RU.family input' output
    (Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex)
    (nativeTraceEndStageBrane_valid hR small edge (s,false))
    hWeightPlus (hMinus (s,false) output).1
    hSpecPlus' (hMinus (s,false) output).2.1 C g hEnd
  have hAt : AtIndex (Z := Jet) (family := RU.family) (a := bu) X Yin δ u
      (fderiv ℝ (fun y ↦ C.sectionMap (y,bu)) x).index :=
    ⟨C,x,hC,hD,hx,hm,hz,hf,hs,rfl,hi⟩
  exact fixed_member X Yin (Z := Jet) (family := RU.family) (a := bu) u
    (fun t ↦ (graphBranes_support G φ Floer.V2.Label.vertex).symm.subset (u.atLower t))
    (fun t ↦ u.atUpper t) hAt

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationRegularity.compact_RU_retained_readout_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compact_RU_retained_readout_represents

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
