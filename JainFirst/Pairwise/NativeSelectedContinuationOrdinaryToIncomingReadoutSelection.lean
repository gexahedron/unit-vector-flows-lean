module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityIncoming
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityIncoming
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityReadoutCompact
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityChartProperty
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityPaper
public import JainFirst.Pairwise.NativeSelectedContinuationSectionCompactCases
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Unconditional.ContinuationEndJets.Interfaces
import all JainFirst.NativeInterface.V2.Strips

/-!
# Initial readout selection for the original ordinary-to-incoming family

UNCOMPILED research source. The literal compact constructor supplies the
readout geometry before property-preserving Sard selection. Every resulting
regularity witness retains the same chart, arbitrary represented state,
parameter, complete endpoint paths, original weight and full original
Fredholm/index/surjectivity tuple. This is an initial stronger selection;
it does not enrich a witness or parameter already selected by a weaker API.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open Unconditional.ContinuationData Unconditional.ContinuationEndJets Unconditional.ContinuationWeight
open Unconditional.OrdinaryStage GraphTrace NativeCylindricalOriginalEnds NativeCylindricalReindex
open NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section NamedBranes

variable {D : Type} [Fintype D]
local notation "Target" => D → UnitSphere
local notation "I" => sphereProductModel D
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "A" => D → Vec3
local notation "Point" => ℝ × ℝ
local notation "FeatureBase" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => ℝ × FeatureBase
local notation "Jet" => Feature × (Point →L[ℝ] Feature)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

local instance ordinaryIncomingInitialBranesRetainedFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance ordinaryIncomingInitialBranesRetainedFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance ordinaryIncomingInitialBranesRetainedFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance ordinaryIncomingInitialBranesRetainedFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance ordinaryIncomingInitialBranesRetainedFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

set_option synthInstance.maxHeartbeats 160000 in
local instance ordinaryIncomingInitialBranesContinuationEndFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local instance ordinaryIncomingInitialBranesFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  infer_instance

local notation "form" => sphereProductForm D
local notation "hω" => sphereProductForm_isSymplectic D

private theorem ordinaryIncoming_initial_namedChart
    (low high : BraneData I Target) [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : (hω).isNondegenerate.IsLagrangianEmbedding low.model low.embedding)
    (hHigh : (hω).isNondegenerate.IsLagrangianEmbedding high.model high.embedding)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {K : Set Target}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus univ K) (a₀ : HilbertParameters)
    {L₀ L₁ : Set Target} (hlow : low.support = L₀) (hhigh : high.support = L₁)
    {input : HamiltonianChord Pplus L₀ L₁} {output : HamiltonianChord Pminus L₀ L₁}
    (u : ContinuationStrip (family.data a₀) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
    {δ gapPlus gapMinus : ℝ} (hWeightPlus : AdmissibleWeight δ gapPlus) (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization Pplus low high (chordFlow Pplus 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization Pminus low high (chordFlow Pminus 0) output gapMinus)
    (hEnd : ContinuationStripFullEndJets u δ)
    (hAllEnd : ∀ a (v : ContinuationStrip (family.data a) (fun _ ↦ L₀) (fun _ ↦ L₁)
      input.val output.val), ContinuationStripFullEndJets v δ) :
    ∃ C : RetainedNativeChart (Z := Jet) family δ (fun _ ↦ L₀) (fun _ ↦ L₁)
      (fun _ ↦ low) (fun _ ↦ high) input.val output.val,
      C.centreParameter = a₀ ∧ C.centre.map = u.map ∧
      Nonempty (ChartReadoutGeometry incl C) := by
  subst L₀
  subst L₁
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding low.embedding hLow.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding high.embedding hHigh.isSmoothEmbedding
  have hLowBrane : cobordismFixedBoundary_embeddingBrane j₀ = low := by
    cases low
    simp only [j₀, cobordismFixedBoundary_embeddingBrane, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hHighBrane : cobordismFixedBoundary_embeddingBrane j₁ = high := by
    cases high
    simp only [j₁, cobordismFixedBoundary_embeddingBrane, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hLowRange : range ⇑j₀ = low.support := by
    simp only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support]
  have hHighRange : range ⇑j₁ = high.support := by
    simp only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support]
  let input' : HamiltonianChord Pplus (range j₀) (range j₁) :=
    ⟨input.val, hLowRange.symm ▸ input.property.1,
      hHighRange.symm ▸ input.property.2.1, input.property.2.2⟩
  let output' : HamiltonianChord Pminus (range j₀) (range j₁) :=
    ⟨output.val, hLowRange.symm ▸ output.property.1,
      hHighRange.symm ▸ output.property.2.1, output.property.2.2⟩
  let u' : ContinuationStrip (family.data a₀) (fun _ ↦ range ⇑j₀)
      (fun _ ↦ range ⇑j₁) input'.val output'.val :=
    { map := u.map
      atOutput := u.atOutput
      atInput := u.atInput
      atLower := fun t ↦ hLowRange.symm ▸ u.atLower t
      atUpper := fun t ↦ hHighRange.symm ▸ u.atUpper t
      smooth := u.smooth
      equation := u.equation
      finiteEnergy := u.finiteEnergy }
  have hEnd' : ContinuationStripFullEndJets u' δ := by
    simpa only [ContinuationStripFullEndJets, ContinuationEndJetsAt,
      ContinuationGlobalClosedStripJets, u'] using hEnd
  have hSpecPlus' : EndSpectralRealization Pplus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pplus 0) input' gapPlus := by
    rw [hLowBrane, hHighBrane]
    exact hSpecPlus
  have hSpecMinus' : EndSpectralRealization Pminus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pminus 0) output' gapMinus := by
    rw [hLowBrane, hHighBrane]
    exact hSpecMinus
  have hLow' : (hω).isNondegenerate.IsLagrangianEmbedding low.model (j₀ : low.carrier → Target) := by
    simpa only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding] using hLow
  have hHigh' : (hω).isNondegenerate.IsLagrangianEmbedding high.model (j₁ : high.carrier → Target) := by
    simpa only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding] using hHigh
  have hAllEnd' : ∀ a (v : ContinuationStrip (family.data a)
      (fun _ ↦ range ⇑j₀) (fun _ ↦ range ⇑j₁) input'.val output'.val),
      ContinuationStripFullEndJets v δ := by
    intro a v
    let v' : ContinuationStrip (family.data a) (fun _ ↦ low.support)
        (fun _ ↦ high.support) input.val output.val :=
      { map := v.map
        atOutput := v.atOutput
        atInput := v.atInput
        atLower := fun t ↦ hLowRange ▸ v.atLower t
        atUpper := fun t ↦ hHighRange ▸ v.atUpper t
        smooth := v.smooth
        equation := v.equation
        finiteEnergy := v.finiteEnergy }
    simpa only [ContinuationStripFullEndJets, ContinuationEndJetsAt,
      ContinuationGlobalClosedStripJets, v'] using hAllEnd a v'
  have hChart := exists_actualCompactContinuation_regularChart_withReadoutGeometry hω family a₀ j₀ j₁
    hLow' hHigh' input' output' u' hWeightPlus hWeightMinus hSpecPlus' hSpecMinus' hEnd' hAllEnd'
  dsimp only [input', output', u'] at hChart
  rw [hLowRange, hHighRange, hLowBrane, hHighBrane] at hChart
  exact hChart


end NamedBranes

section OrdinaryToIncoming

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (aC : Dart E → Vec3)
  {a : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {δ : ℝ}
  (hOrd : ∀ P : OrdinaryStageFamily G φ a F aL, OrdinaryStageAllStagesAdmissible G φ P δ)
  (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR aC δ)
  (P : OrdinaryStageFamily G φ a F aL) (s : Finset E)

local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" => nativeTraceEndStageBrane hR small edge (s,false)
local notation "X" => graphBranes G φ Floer.V2.Label.vertex
local notation "A" => P.data s
local notation "B" => originalHeightData hRef upper hUpper aC (s,false)

open NativeSelectedContinuationFredholm

local notation "D" => Dart E
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Ambient" => D → Vec3
local notation "Point" => ℝ × ℝ
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre Ambient
local notation "Jet" => Feature × (Point →L[ℝ] Feature)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

local instance NativeSelectedContinuationRegularityReadoutIncomingFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxHeartbeats 160000 in
local instance incomingRegularJetProperWithReadout : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

/-- All full original fibres in the ordinary-to-incoming compact direction. -/
def OrdinaryToIncomingFamilyRegularWithReadout (K : CompactContinuationFamily A B)
    (δ : ℝ) (b : HilbertParameters) : Prop :=
  ∀ (input : nativeTraceEndFamilyChord G hR small edge B (s,false))
    (output : mixedStageChord G A s),
    ∀ u : ContinuationStrip (K.family.data b) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (Y).support) input.val output.val,
      NativeRegularAtWithChart (Z := Jet) K.family δ (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y).support) (fun _ ↦ X) (fun _ ↦ Y)
        input.val output.val
          (fun C ↦ Nonempty (ChartReadoutGeometry incl C)) (b,u.map)

/-- Forget the geometry without changing the ordinary-to-incoming witness. -/
theorem OrdinaryToIncomingFamilyRegularWithReadout.toOrdinaryToIncomingFamilyRegular
    {K : CompactContinuationFamily A B} {b : HilbertParameters}
    (h : OrdinaryToIncomingFamilyRegularWithReadout G φ edge hRef upper hUpper hR aC P s K δ b) :
    OrdinaryToIncomingFamilyRegular G φ edge hRef upper hUpper hR aC P s K δ b := by
  intro input output u
  exact (h input output u).toNativeRegularAt


include hOrd hCyl in
/-- Before Sard, the actual ordinary-to-incoming data construct a chart and
its readout certificate at each original native centre. The spectral and
full-end-jet inputs are derived from the retained packet weight. -/
theorem exists_ordinaryToIncoming_initialReadoutChart
    (K : CompactContinuationFamily A B)
    (input : nativeTraceEndFamilyChord G hR small edge B (s,false))
    (output : mixedStageChord G A s) (b : HilbertParameters)
    (u : ContinuationStrip (K.family.data b) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (Y).support) input.val output.val) :
    ∃ C : RetainedNativeChart (Z := Jet) K.family δ
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ (Y).support)
      (fun _ ↦ X) (fun _ ↦ Y) input.val output.val,
      C.centreParameter = b ∧ C.centre.map = u.map ∧
      Nonempty (ChartReadoutGeometry incl C) := by
  have hTrack := compactIncoming_support_eq edge hR s
  obtain ⟨_,hWeightPlus,hSpecPlus,_⟩ := (hCyl.2 (s,false)).2.2.1 input
  obtain ⟨gapMinus,hWeightMinus,hSpecMinus⟩ :=
    ordinaryCompactSpectra_at_retainedWeight G φ P (hOrd P) s
      (ordinaryStage_is_base_or_height_of_chord G φ P s output) output
  let output' := ordinaryChord_asCompactIncoming G edge hR s output
  have hSpecMinus' : EndSpectralRealization A X Y (chordFlow A 0) output' gapMinus :=
    incomingRegular_spectral_of_sameChord
      (g := output) (g' := output') rfl
      (NativeSelectedContinuationSection.nativeTraceEndStageBrane_false_eq_nativeStageBrane
        edge hR small s).symm hSpecMinus
  let _ : (X).model.Boundaryless :=
    inferInstanceAs (ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))).Boundaryless
  let _ : IsManifold (X).model ∞ (X).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (Y).model.Boundaryless := inferInstanceAs (nativeStageModel s).Boundaryless
  let _ : IsManifold (Y).model ∞ (Y).carrier :=
    (nativeTraceEndStageBrane_valid hR small edge (s,false)).1
  have hAllEnd : ∀ c (v : ContinuationStrip (K.family.data c)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ (Y).support) input.val output.val),
      ContinuationStripFullEndJets v δ := by
    intro c v
    exact (ordinaryToCylindricalContinuationEndJets G φ edge hRef upper hUpper hR aC
      hOrd hCyl).1 P s (s,false) K c _ _
        (fun _ _ ↦ ⟨rfl,hTrack⟩) (fun _ _ ↦ ⟨rfl,rfl⟩) v
  exact ordinaryIncoming_initial_namedChart X Y
    (Floer.V4.graphBranes_valid G φ _).2.1
    (nativeTraceEndStageBrane_valid hR small edge (s,false)).2.1
    K.family b (graphBranes_support G φ Floer.V2.Label.vertex) rfl
    (input := input) (output := output') u hWeightPlus hWeightMinus hSpecPlus hSpecMinus'
    (hAllEnd b u) hAllEnd

/-- Expose the same strong witness without forgetting any original
regularity field. The represented state is arbitrary; no zero-state or
centre-parameter identification is asserted after Sard selection. -/
theorem OrdinaryToIncomingFamilyRegularWithReadout.exists_originalWitness
    {K : CompactContinuationFamily A B} {b : HilbertParameters}
    (h : OrdinaryToIncomingFamilyRegularWithReadout
      G φ edge hRef upper hUpper hR aC P s K δ b)
    (input : nativeTraceEndFamilyChord G hR small edge B (s,false))
    (output : mixedStageChord G A s)
    (u : ContinuationStrip (K.family.data b) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (Y).support) input.val output.val) :
    ∃ C : RetainedNativeChart (Z := Jet) K.family δ
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ (Y).support)
      (fun _ ↦ X) (fun _ ↦ Y) input.val output.val,
      ∃ _g : ChartReadoutGeometry incl C, ∃ x : StripW1p δ C.planes 4,
        (x,b) ∈ C.stateDomain ∧ x ∈ C.tube.core ∧ C.tube.map x = u.map ∧
        C.sectionMap (x,b) = 0 ∧
        (fderiv ℝ (fun y ↦ C.sectionMap (y,b)) x).IsFredholm ∧
        (fderiv ℝ (fun y ↦ C.sectionMap (y,b)) x).index = C.stateLinearization.index ∧
        Surjective (fderiv ℝ (fun y ↦ C.sectionMap (y,b)) x) := by
  obtain ⟨C,⟨g⟩,x,hx⟩ := h input output u
  exact ⟨C,g,x,hx⟩

variable {U : Set (Dart E → UnitSphere)} {Q : Unconditional.CylindricalEndData.EndFamily hRef upper hUpper aC U}
  (hQ : Unconditional.CylindricalEndData.EndMembers G φ edge hRef upper hUpper hR aC U Q)

include hOrd hCyl hQ in
/-- One residual set works on both complete original endpoint carriers.
Each chart's readout property enters Sard with the chart, before choosing
the original parameter. There is no parameter choice in this adapter. -/
theorem residual_OrdinaryToIncomingFamilyRegularWithReadout
    (K : CompactContinuationFamily A B) :
    ∀ᶠ b in residual HilbertParameters,
      OrdinaryToIncomingFamilyRegularWithReadout
        G φ edge hRef upper hUpper hR aC P s K δ b := by
  let _ : Finite (nativeTraceEndFamilyChord G hR small edge B (s,false)) :=
    retainedCompactPhysical_chords_finite G φ edge hRef upper hUpper hR aC (s,false) hQ
  let _ : Finite (mixedStageChord G A s) := chordFiniteness G φ a F aL P s
  apply eventually_countable_forall.2
  intro input
  apply eventually_countable_forall.2
  intro output
  apply residual_nativeRegularAtWithChart_of_retainedCharts
    (fun C ↦ Nonempty (ChartReadoutGeometry incl C))
  intro b u
  exact exists_ordinaryToIncoming_initialReadoutChart
    G φ edge hRef upper hUpper hR aC hOrd hCyl P s K input output b u

end OrdinaryToIncoming

section PaperPacket

open GraphCoefficients.NativeVertexSupport NativeCylindricalMemberCapAssembly
  NativeCylindricalCommonWeightPicker Unconditional.CylindricalEndData
  Unconditional.CylindricalEndData.Boundary Unconditional.CylindricalAlignedMembers
  NativeCylindricalGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)
  (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "Physical" => originalHeightData hRef Up hUp a

/-- The original packet discharges every spectrum/end-jet/finiteness input
for this concrete paper constructor. The result is residual at the same
parameter variable, ready for the existing upstream common intersection. -/
theorem residual_paperOrdinaryToIncoming_regularWithReadout
    {δ : ℝ} (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (P : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E)
    (K : CompactContinuationFamily (P.data s) (Physical (s,false))) :
    ∀ᶠ c in residual HilbertParameters,
      OrdinaryToIncomingFamilyRegularWithReadout
        G φ edge hRef Up hUp hR a P s K δ c := by
  have hPacket := hWeight
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hEndpoints⟩ := hPacket
  have hOrd := hEndpoints.1.2.2.1
  have hCyl := hEndpoints.1.2.2.2.1
  exact residual_OrdinaryToIncomingFamilyRegularWithReadout
    G φ edge hRef Up hUp hR a hOrd hCyl P s hQ K

end PaperPacket

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
