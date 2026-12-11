module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityCompactSelected
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityCompactSelected
public import JainFirst.Pairwise.NativeSelectedContinuationOrdinaryToIncomingReadoutSelection
import all JainFirst.Pairwise.NativeSelectedContinuationOrdinaryToIncomingReadoutSelection
public import JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Unconditional.ContinuationEndJets.CompactContinuation

/-!
# Initial readout selection for the actual selected compact members

UNCOMPILED research source. This owner adapts the frozen f969 selected-compact
family proofs to the production APIs at main 5ceb6c9. It reuses the f0ca initial
named-chart factory through a direct import-all instead of copying that
construction or importing the entire historical family-wrapper chain.

Both supplied Q.data parameters, the original packet weight, actual boundary
branes, full endpoint paths and continuation family stay fixed. The same
chart/readout property enters Sard before parameter selection and remains
with the final arbitrary C/x witness. No weak selected witness is enriched,
and no second parameter or replacement endpoint member is chosen here.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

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
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

local instance NativeSelectedContinuationRegularityReadoutCompactSelectedFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
  (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}

set_option synthInstance.maxHeartbeats 160000 in
local instance compactSelectedRegularJetProperWithReadout : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

/-- Shared initial construction for the literal compact trace branes.
The caller supplies the actual endpoint spectra and all-parameter end jets;
the readout certificate is constructed on C before property-preserving Sard. -/
private theorem selectedCompact_initialResidual
    (i : Finset E × Bool)
    {Pminus Pplus : StripData (sphereProductForm (Dart E))}
    (K : CompactContinuationFamily Pminus Pplus)
    {input : HamiltonianChord Pplus G.vertexConstraint (Y i).support}
    {output : HamiltonianChord Pminus G.vertexConstraint (Y i).support}
    {δ gapPlus gapMinus : ℝ}
    (hWeightPlus : AdmissibleWeight δ gapPlus)
    (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization Pplus X (Y i) (chordFlow Pplus 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization Pminus X (Y i) (chordFlow Pminus 0) output gapMinus)
    (hAllEnd : ∀ c (u : ContinuationStrip (K.family.data c)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ (Y i).support) input.val output.val),
      ContinuationStripFullEndJets u δ) :
    ∀ᶠ c in residual Λ,
      ∀ u : ContinuationStrip (K.family.data c) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y i).support) input.val output.val,
        NativeRegularAtWithChart (Z := Jet) K.family δ (fun _ ↦ G.vertexConstraint)
          (fun _ ↦ (Y i).support) (fun _ ↦ X) (fun _ ↦ Y i)
          input.val output.val
            (fun C ↦ Nonempty (ChartReadoutGeometry incl C)) (c,u.map) := by
  let _ : (X).model.Boundaryless :=
    inferInstanceAs (ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))).Boundaryless
  let _ : IsManifold (X).model ∞ (X).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (Y i).model.Boundaryless := inferInstanceAs (nativeStageModel i.1).Boundaryless
  let _ : IsManifold (Y i).model ∞ (Y i).carrier :=
    (nativeTraceEndStageBrane_valid hR small edge i).1
  apply residual_nativeRegularAtWithChart_of_retainedCharts
    (fun C ↦ Nonempty (ChartReadoutGeometry incl C))
  intro c u
  exact ordinaryIncoming_initial_namedChart X (Y i)
    (Floer.V4.graphBranes_valid G φ _).2.1
    (nativeTraceEndStageBrane_valid hR small edge i).2.1
    K.family c (graphBranes_support G φ Floer.V2.Label.vertex) rfl
    u hWeightPlus hWeightMinus hSpecPlus hSpecMinus (hAllEnd c u) hAllEnd

/-- Every solution of every complete endpoint pair between two supplied
members of the same original compact cylindrical brane pair. -/
def SelectedCompactFamilyRegularWithReadout (pminus pplus : Λ) (i : Finset E × Bool)
    (K : CompactContinuationFamily (Q.data pminus i) (Q.data pplus i))
    (δ : ℝ) (c : Λ) : Prop :=
  ∀ (input : nativeTraceEndFamilyChord G hR small edge (Q.data pplus i) i)
    (output : nativeTraceEndFamilyChord G hR small edge (Q.data pminus i) i),
    ∀ u : ContinuationStrip (K.family.data c) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (Y i).support) input.val output.val,
      NativeRegularAtWithChart (Z := Jet) K.family δ (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y i).support) (fun _ ↦ X) (fun _ ↦ Y i)
        input.val output.val
          (fun C ↦ Nonempty (ChartReadoutGeometry incl C)) (c,u.map)


/-- Retain both supplied end members and the same off-centre regularity witness. -/
theorem SelectedCompactFamilyRegularWithReadout.toSelectedCompactFamilyRegular
    {pminus pplus : Λ} {i : Finset E × Bool}
    {K : CompactContinuationFamily (Q.data pminus i) (Q.data pplus i)}
    {δ : ℝ} {c : Λ}
    (h : SelectedCompactFamilyRegularWithReadout G φ edge pminus pplus i K δ c) :
    SelectedCompactFamilyRegular G φ edge pminus pplus i K δ c := by
  intro input output u
  exact (h input output u).toNativeRegularAt

private theorem residual_selectedCompactFixedPair_regular_withReadoutGeometry {δ : ℝ}
    (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (pminus pplus : Λ) (i : Finset E × Bool)
    (K : CompactContinuationFamily (Q.data pminus i) (Q.data pplus i))
    (input : nativeTraceEndFamilyChord G hR small edge (Q.data pplus i) i)
    (output : nativeTraceEndFamilyChord G hR small edge (Q.data pminus i) i) :
    ∀ᶠ c in residual Λ,
      ∀ u : ContinuationStrip (K.family.data c) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y i).support) input.val output.val,
        NativeRegularAtWithChart (Z := Jet) K.family δ (fun _ ↦ G.vertexConstraint)
          (fun _ ↦ (Y i).support) (fun _ ↦ X) (fun _ ↦ Y i)
          input.val output.val
            (fun C ↦ Nonempty (ChartReadoutGeometry incl C)) (c,u.map) := by
  obtain ⟨gapPlus,hPlus⟩ := hSpec pplus
  obtain ⟨gapMinus,hMinus⟩ := hSpec pminus
  apply selectedCompact_initialResidual G φ edge (hR := hR) i K
    (hPlus i input).1 (hMinus i output).1 (hPlus i input).2.1 (hMinus i output).2.1
  intro c u
  obtain ⟨rp,hrp,hδp,hJetp⟩ := selectedCompact_endJetsAt G φ edge hRate pplus i false
    (s₀ := 1) (K.family.exact_positive c) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u input rfl
  obtain ⟨rn,hrn,hδn,hJetn⟩ := selectedCompact_endJetsAt G φ edge hRate pminus i true
    (s₀ := 0) (K.family.exact_negative c) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u output rfl
  exact ⟨rp,rn,hrp,hrn,hδp,hδn,hJetp,hJetn,
    continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1
      output.property.2.2.1 hrp hrn hJetp hJetn⟩

/-- The same original packet gives residual regularity for all native
fibres between arbitrary retained compact end members on this fixed pair. -/
theorem residual_SelectedCompactFamilyRegularWithReadout
    (hQ : EndMembers G φ edge hRef Up hUp hR a U Q) (W : NativeCylindricalTestWindow hR)
    {ordinaryAxes : D → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : Λ} {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (pminus pplus : Λ) (i : Finset E × Bool)
    (K : CompactContinuationFamily (Q.data pminus i) (Q.data pplus i)) :
    ∀ᶠ c in residual Λ, SelectedCompactFamilyRegularWithReadout G φ edge pminus pplus i K δ c := by
  obtain ⟨_,_,_,hSpec,hRate,_,_,_,_,_,_⟩ := hWeight
  let _ : Finite (nativeTraceEndFamilyChord G hR small edge (Q.data pplus i) i) :=
    selectedCompact_chords_finite G φ edge hQ pplus i
  let _ : Finite (nativeTraceEndFamilyChord G hR small edge (Q.data pminus i) i) :=
    selectedCompact_chords_finite G φ edge hQ pminus i
  apply eventually_countable_forall.2
  intro input
  apply eventually_countable_forall.2
  intro output
  exact residual_selectedCompactFixedPair_regular_withReadoutGeometry G φ edge hSpec hRate pminus pplus i K input output

section Incoming

variable {ordinaryAxes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : Λ} (P : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E) (p : Λ)

local notation "A" => P.data s
local notation "B" => Q.data p (s,false)
local notation "Yin" => Y (s,false)

/-- The original ordinary member joined to the actual selected incoming
compact member, for every full endpoint pair on their common fixed branes. -/
def OrdinaryToSelectedIncomingFamilyRegularWithReadout (K : CompactContinuationFamily A B)
    (δ : ℝ) (c : Λ) : Prop :=
  ∀ (input : nativeTraceEndFamilyChord G hR small edge B (s,false))
    (output : mixedStageChord G A s),
    ∀ u : ContinuationStrip (K.family.data c) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (Yin).support) input.val output.val,
      NativeRegularAtWithChart (Z := Jet) K.family δ (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Yin).support) (fun _ ↦ X) (fun _ ↦ Yin)
        input.val output.val
          (fun C ↦ Nonempty (ChartReadoutGeometry incl C)) (c,u.map)

/-- The reverse direction retains the same selected compact end and
original ordinary datum, including both complete native chord paths. -/
def SelectedIncomingToOrdinaryFamilyRegularWithReadout (K : CompactContinuationFamily B A)
    (δ : ℝ) (c : Λ) : Prop :=
  ∀ (input : mixedStageChord G A s)
    (output : nativeTraceEndFamilyChord G hR small edge B (s,false)),
    ∀ u : ContinuationStrip (K.family.data c) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (Yin).support) input.val output.val,
      NativeRegularAtWithChart (Z := Jet) K.family δ (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Yin).support) (fun _ ↦ X) (fun _ ↦ Yin)
        input.val output.val
          (fun C ↦ Nonempty (ChartReadoutGeometry incl C)) (c,u.map)


/-- Forget only the added property, keeping the actual selected incoming member. -/
theorem OrdinaryToSelectedIncomingFamilyRegularWithReadout.toOrdinaryToSelectedIncomingFamilyRegular
    {K : CompactContinuationFamily A B} {δ : ℝ} {c : Λ}
    (h : OrdinaryToSelectedIncomingFamilyRegularWithReadout G φ edge P s p K δ c) :
    OrdinaryToSelectedIncomingFamilyRegular G φ edge P s p K δ c := by
  intro input output u
  exact (h input output u).toNativeRegularAt

/-- The reverse comparison uses the same selected member, family and parameter. -/
theorem SelectedIncomingToOrdinaryFamilyRegularWithReadout.toSelectedIncomingToOrdinaryFamilyRegular
    {K : CompactContinuationFamily B A} {δ : ℝ} {c : Λ}
    (h : SelectedIncomingToOrdinaryFamilyRegularWithReadout G φ edge P s p K δ c) :
    SelectedIncomingToOrdinaryFamilyRegular G φ edge P s p K δ c := by
  intro input output u
  exact (h input output u).toNativeRegularAt

variable {δ : ℝ}
  (hOrd : ∀ P : OrdinaryStageFamily G φ ordinaryAxes F aL,
    OrdinaryStageAllStagesAdmissible G φ P δ)
  (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
  (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)

include hOrd hSpec hRate

private theorem residual_ordinaryToSelectedIncomingFixedPair_regular_withReadoutGeometry
    (K : CompactContinuationFamily A B)
    (input : nativeTraceEndFamilyChord G hR small edge B (s,false))
    (output : mixedStageChord G A s) :
    ∀ᶠ c in residual Λ,
      ∀ u : ContinuationStrip (K.family.data c) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Yin).support) input.val output.val,
        NativeRegularAtWithChart (Z := Jet) K.family δ (fun _ ↦ G.vertexConstraint)
          (fun _ ↦ (Yin).support) (fun _ ↦ X) (fun _ ↦ Yin)
          input.val output.val
            (fun C ↦ Nonempty (ChartReadoutGeometry incl C)) (c,u.map) := by
  have hTrack := compactIncoming_support_eq edge hR s
  obtain ⟨gapPlus,hPlus⟩ := hSpec p
  obtain ⟨gapMinus,hWeightMinus,hSpecMinus⟩ := ordinaryCompactSpectra_at_retainedWeight
    G φ P (hOrd P) s (ordinaryStage_is_base_or_height_of_chord G φ P s output) output
  let output' := ordinaryChord_asCompactIncoming G edge hR s output
  have hSpecMinus' : EndSpectralRealization A X Yin (chordFlow A 0) output' gapMinus :=
    selectedIncoming_spectral_of_sameChord (g := output) (g' := output') rfl
      (NativeSelectedContinuationSection.nativeTraceEndStageBrane_false_eq_nativeStageBrane
        edge hR small s).symm hSpecMinus
  apply selectedCompact_initialResidual G φ edge (hR := hR) (s,false) K
    (input := input) (output := output') (hPlus (s,false) input).1 hWeightMinus
    (hPlus (s,false) input).2.1 hSpecMinus'
  intro c u
  obtain ⟨rp,hrp,hδp,hJetp⟩ := selectedCompact_endJetsAt G φ edge hRate p (s,false) false
    (s₀ := 1) (K.family.exact_positive c) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u input rfl
  obtain ⟨rn,hrn,hδn,hJetn⟩ := ordinaryStage_endJetsAt G φ P s (hOrd P) true
    (s₀ := 0) (K.family.exact_negative c) (fun _ _ ↦ rfl) (fun _ _ ↦ hTrack) u output rfl
  exact ⟨rp,rn,hrp,hrn,hδp,hδn,hJetp,hJetn,
    continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1
      output.property.2.2.1 hrp hrn hJetp hJetn⟩

private theorem residual_selectedIncomingToOrdinaryFixedPair_regular_withReadoutGeometry
    (K : CompactContinuationFamily B A)
    (input : mixedStageChord G A s)
    (output : nativeTraceEndFamilyChord G hR small edge B (s,false)) :
    ∀ᶠ c in residual Λ,
      ∀ u : ContinuationStrip (K.family.data c) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Yin).support) input.val output.val,
        NativeRegularAtWithChart (Z := Jet) K.family δ (fun _ ↦ G.vertexConstraint)
          (fun _ ↦ (Yin).support) (fun _ ↦ X) (fun _ ↦ Yin)
          input.val output.val
            (fun C ↦ Nonempty (ChartReadoutGeometry incl C)) (c,u.map) := by
  have hTrack := compactIncoming_support_eq edge hR s
  obtain ⟨gapMinus,hMinus⟩ := hSpec p
  obtain ⟨gapPlus,hWeightPlus,hSpecPlus⟩ := ordinaryCompactSpectra_at_retainedWeight
    G φ P (hOrd P) s (ordinaryStage_is_base_or_height_of_chord G φ P s input) input
  let input' := ordinaryChord_asCompactIncoming G edge hR s input
  have hSpecPlus' : EndSpectralRealization A X Yin (chordFlow A 0) input' gapPlus :=
    selectedIncoming_spectral_of_sameChord (g := input) (g' := input') rfl
      (NativeSelectedContinuationSection.nativeTraceEndStageBrane_false_eq_nativeStageBrane
        edge hR small s).symm hSpecPlus
  apply selectedCompact_initialResidual G φ edge (hR := hR) (s,false) K
    (input := input') (output := output) hWeightPlus (hMinus (s,false) output).1
    hSpecPlus' (hMinus (s,false) output).2.1
  intro c u
  obtain ⟨rp,hrp,hδp,hJetp⟩ := ordinaryStage_endJetsAt G φ P s (hOrd P) false
    (s₀ := 1) (K.family.exact_positive c) (fun _ _ ↦ rfl) (fun _ _ ↦ hTrack) u input rfl
  obtain ⟨rn,hrn,hδn,hJetn⟩ := selectedCompact_endJetsAt G φ edge hRate p (s,false) true
    (s₀ := 0) (K.family.exact_negative c) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u output rfl
  exact ⟨rp,rn,hrp,hrn,hδp,hδn,hJetp,hJetn,
    continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1
      output.property.2.2.1 hrp hrn hJetp hJetn⟩

omit hOrd hSpec hRate in
/-- All full native endpoint fibres for an ordinary-to-selected-incoming
comparison are regular at residually many original auxiliary parameters. -/
theorem residual_OrdinaryToSelectedIncomingFamilyRegularWithReadout
    (hQ : EndMembers G φ edge hRef Up hUp hR a U Q) (W : NativeCylindricalTestWindow hR)
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (K : CompactContinuationFamily A B) :
    ∀ᶠ c in residual Λ,
      OrdinaryToSelectedIncomingFamilyRegularWithReadout G φ edge P s p K δ c := by
  have hPacket := hWeight
  obtain ⟨_,_,_,hSpec,hRate,_,_,_,_,_,hEndpoints⟩ := hPacket
  have hOrd := hEndpoints.1.2.2.1
  let _ : Finite (nativeTraceEndFamilyChord G hR small edge B (s,false)) :=
    selectedCompact_chords_finite G φ edge hQ p (s,false)
  let _ : Finite (mixedStageChord G A s) := chordFiniteness G φ ordinaryAxes F aL P s
  apply eventually_countable_forall.2
  intro input
  apply eventually_countable_forall.2
  intro output
  exact residual_ordinaryToSelectedIncomingFixedPair_regular_withReadoutGeometry G φ edge P s p
    hOrd hSpec hRate K input output

omit hOrd hSpec hRate in
/-- The reverse compact comparison uses the identical selected endpoint
datum and retained weight for every complete original endpoint fibre. -/
theorem residual_SelectedIncomingToOrdinaryFamilyRegularWithReadout
    (hQ : EndMembers G φ edge hRef Up hUp hR a U Q) (W : NativeCylindricalTestWindow hR)
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (K : CompactContinuationFamily B A) :
    ∀ᶠ c in residual Λ,
      SelectedIncomingToOrdinaryFamilyRegularWithReadout G φ edge P s p K δ c := by
  have hPacket := hWeight
  obtain ⟨_,_,_,hSpec,hRate,_,_,_,_,_,hEndpoints⟩ := hPacket
  have hOrd := hEndpoints.1.2.2.1
  let _ : Finite (nativeTraceEndFamilyChord G hR small edge B (s,false)) :=
    selectedCompact_chords_finite G φ edge hQ p (s,false)
  let _ : Finite (mixedStageChord G A s) := chordFiniteness G φ ordinaryAxes F aL P s
  apply eventually_countable_forall.2
  intro input
  apply eventually_countable_forall.2
  intro output
  exact residual_selectedIncomingToOrdinaryFixedPair_regular_withReadoutGeometry G φ edge P s p
    hOrd hSpec hRate K input output

end Incoming

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
