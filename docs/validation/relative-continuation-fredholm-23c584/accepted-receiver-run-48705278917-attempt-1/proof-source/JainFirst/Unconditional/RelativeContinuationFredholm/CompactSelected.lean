module

public import JainFirst.Unconditional.RelativeContinuationFredholm.Compact
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetSelectedEnds
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactCases
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-!
# Compact relative Fredholmness from the retained original endpoint packet

The original spectral and rate certificates discharge the full end-jet
premise for the literal round-trip datum.  Its finite tail radius is
chosen at the actual neck, including the smooth identity extension at
nonpositive necks. No one-way continuation clock is substituted.

The conclusion keeps one `RetainedCompactSectionConstruction`. Its
`nativeSection` theorem supplies the full upstream native section and
zero-recognition contract for that same section. Only membership proofs
are changed when the original named branes are presented as embeddings;
the complete chords and the entire native solution map are retained.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeContinuationFredholm

open JainFirst.Pairwise
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  Unconditional.ContinuationNearbyCoordinates Pairwise.NativeSelectedContinuationSection
  Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 6500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)

private local instance compactSelectedStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

section Compact

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Form" => sphereProductForm (Dart Edge)
local notation "hω" => sphereProductForm_isSymplectic (Dart Edge)
local notation "Square" => ChordInterval × ChordInterval
local notation "Parameter" => ℝ × HilbertParameters

/-- Both exact tails of the actual relative datum use the same endpoint
supplier. The radius is local to the supplied neck, while the full
relative Hilbert parameter is unchanged. -/
theorem compactRelative_fullEndJets_of_endpointSupplier
    {A B : StripData Form}
    (Qf : CompactContinuationFamily (E := Edge) A B)
    (Qr : CompactContinuationFamily (E := Edge) B A)
    (bf br : HilbertParameters) (p₀ : Parameter)
    {L₀ L₁ : Set Target} {δ : ℝ}
    (hEndpoint : EndpointEndJets A L₀ L₁ δ)
    {input output : HamiltonianChord A L₀ L₁}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val) :
    ContinuationStripFullEndJets u δ := by
  let radius := |p₀.1| + 2
  have hExact := compact_exact_common_tails Qf Qr bf br
    (R := radius) (T := p₀.1) (by dsimp [radius]; linarith [le_abs_self p₀.1]) p₀.2
  have hNeg : (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2).ExactOnStripData A
      (cobordismFixedBoundary_endRay true (-radius)) := by
    constructor
    · intro s hs t x
      exact hExact.hamiltonian s (Or.inl hs) t x
    · intro s hs t x
      exact hExact.complexStructure s (Or.inl hs) t x
  have hPos : (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2).ExactOnStripData A
      (cobordismFixedBoundary_endRay false radius) := by
    constructor
    · intro s hs t x
      exact hExact.hamiltonian s (Or.inr hs) t x
    · intro s hs t x
      exact hExact.complexStructure s (Or.inr hs) t x
  exact fullEndJets_of_endpointSuppliers hEndpoint hEndpoint hNeg hPos
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u

/-- A compact relative section retained on the actual named branes and
the original full solution map. The two displayed embedding equalities
retain the original carriers, smooth atlases and physical boundary maps.
The packet `P` owns both its native section and the Fredholm derivatives;
no downstream existential choice of a second section is needed. -/
def OriginalCompactRelativeFredholmAt
    (low high : BraneData Model Target)
    {A B : StripData Form}
    (Qf : CompactContinuationFamily (E := Edge) A B)
    (Qr : CompactContinuationFamily (E := Edge) B A)
    (bf br : HilbertParameters) (p₀ : Parameter) (δ : ℝ)
    (u : C(Square, Target)) (input output : C(ChordInterval, Target)) : Prop :=
  ∃ (j₀ : SmoothEmbedding low.model Model ∞ low.carrier Target)
    (j₁ : SmoothEmbedding high.model Model ∞ high.carrier Target)
    (u' : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output)
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u' δ),
    (j₀ : low.carrier → Target) = low.embedding ∧
    (j₁ : high.carrier → Target) = high.embedding ∧
    u'.map = u ∧
    Nonempty (FixedSphereProductReadoutGeometry P.reference) ∧
    P.linearization.IsFredholm ∧
    (fderiv ℝ (fun q : StripW1p δ P.reference.planes 4 × ℝ ↦
      P.sectionMap (q.1, (q.2, p₀.2))) (0, p₀.1)).IsFredholm ∧
    (fderiv ℝ (fun q : StripW1p δ P.reference.planes 4 × ℝ ↦
      P.sectionMap (q.1, (q.2, p₀.2))) (0, p₀.1)).index = P.linearization.index + 1

/-- The retained endpoint supplier discharges the jet premise without
changing the full original chord, datum, weight or parameter. -/
theorem exists_originalCompactRelativeFredholm_of_endpointSupplier
    (low high : BraneData Model Target)
    [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : (hω).isNondegenerate.IsLagrangianEmbedding low.model low.embedding)
    (hHigh : (hω).isNondegenerate.IsLagrangianEmbedding high.model high.embedding)
    {A B : StripData Form}
    (Qf : CompactContinuationFamily (E := Edge) A B)
    (Qr : CompactContinuationFamily (E := Edge) B A)
    (bf br : HilbertParameters) (p₀ : Parameter)
    {L₀ L₁ : Set Target} (hlow : low.support = L₀) (hhigh : high.support = L₁)
    {input output : HamiltonianChord A L₀ L₁}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
    {δ gapPlus gapMinus : ℝ}
    (hWeightPlus : AdmissibleWeight δ gapPlus)
    (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization A low high (chordFlow A 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization A low high (chordFlow A 0) output gapMinus)
    (hEndpoint : EndpointEndJets A L₀ L₁ δ) :
    OriginalCompactRelativeFredholmAt low high Qf Qr bf br p₀ δ
      u.map input.val output.val := by
  have hEnd := compactRelative_fullEndJets_of_endpointSupplier Qf Qr bf br p₀ hEndpoint u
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
  let input' : HamiltonianChord A (range j₀) (range j₁) :=
    ⟨input.val, hLowRange.symm ▸ input.property.1,
      hHighRange.symm ▸ input.property.2.1, input.property.2.2⟩
  let output' : HamiltonianChord A (range j₀) (range j₁) :=
    ⟨output.val, hLowRange.symm ▸ output.property.1,
      hHighRange.symm ▸ output.property.2.1, output.property.2.2⟩
  let u' : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ range ⇑j₀) (fun _ ↦ range ⇑j₁) input'.val output'.val :=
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
  have hSpecPlus' : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow A 0) input' gapPlus := by
    rw [hLowBrane, hHighBrane]
    exact hSpecPlus
  have hSpecMinus' : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow A 0) output' gapMinus := by
    rw [hLowBrane, hHighBrane]
    exact hSpecMinus
  have hLow' : (hω).isNondegenerate.IsLagrangianEmbedding low.model
      (j₀ : low.carrier → Target) := by
    simpa only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding] using hLow
  have hHigh' : (hω).isNondegenerate.IsLagrangianEmbedding high.model
      (j₁ : high.carrier → Target) := by
    simpa only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding] using hHigh
  obtain ⟨_, P, _, hGeometry, hState, hNeck, hIndex⟩ :=
    exists_retainedCompactSection_geometricFredholm
      (Qf := Qf) (Qr := Qr) (bf := bf) (br := br) (p₀ := p₀)
      hLow' hHigh' input' output' u' hWeightPlus hWeightMinus hSpecPlus' hSpecMinus' hEnd'
  exact ⟨j₀, j₁, u', P,
    by simp only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding],
    by simp only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding],
    rfl, hGeometry, hState, hNeck, hIndex⟩

end Compact

section Graph

open _root_.JainFirst.Pairwise Pairwise.GraphTrace Pairwise.CylindricalGraphBraneAttachment
  Pairwise.NativeCylindricalGraph Pairwise.NativeCylindricalOriginalEnds
  Pairwise.NativeCylindricalReindex Pairwise.NativeCylindricalMemberCapAssembly
  Unconditional.ContinuationWeight Unconditional.OrdinaryStage
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex
local notation "VertexModel" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-- The actual selected compact endpoint member supplies both spectra
and rates. The forward and reverse families may pass through any original
middle datum; both outer endpoints stay equal to this same `Q.data p i`.
There is no full-end-jet or Fredholm assumption. -/
theorem exists_selectedCompactRelative_geometricFredholm
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    {δ : ℝ}
    (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (p : HilbertParameters) (i : Finset E × Bool)
    {B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) (Q.data p i) B)
    (Qr : CompactContinuationFamily (E := E) B (Q.data p i))
    (bf br : HilbertParameters) (p₀ : ℝ × HilbertParameters)
    {input output : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge
      (Q.data p i) i}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support)
      input.val output.val) :
    OriginalCompactRelativeFredholmAt Vertex
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
      Qf Qr bf br p₀ δ u.map input.val output.val := by
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).model.Boundaryless :=
    inferInstanceAs (nativeStageModel i.1).Boundaryless
  let _ : IsManifold (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).model ∞
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).carrier :=
    (nativeTraceEndStageBrane_valid hR (Fact.out (p := R < 1 / 8)) edge i).1
  obtain ⟨gap, hGap⟩ := hSpec p
  exact exists_originalCompactRelativeFredholm_of_endpointSupplier
    Vertex (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
    (Floer.V4.graphBranes_valid G φ _).2.1
    (nativeTraceEndStageBrane_valid hR (Fact.out (p := R < 1 / 8)) edge i).2.1
    Qf Qr bf br p₀ (graphBranes_support G φ Floer.V2.Label.vertex) rfl u
    (hGap i input).1 (hGap i output).1 (hGap i input).2.1 (hGap i output).2.1
    (selectedCompactEndpointEndJets G φ edge hRate p i)

/-- Every ordinary original stage, including the protected empty stage,
uses the same retained common-weight packet. A full-stage chordless case
is discharged by the original chord-carrier theorem. -/
theorem exists_ordinaryRelative_geometricFredholm
    {a : D → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {δ : ℝ}
    (P₀ : OrdinaryStageFamily G φ a F aL)
    (hWeight : OrdinaryStageAllStagesAdmissible G φ P₀ δ) (s : Finset E)
    {B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) (P₀.data s) B)
    (Qr : CompactContinuationFamily (E := E) B (P₀.data s))
    (bf br : HilbertParameters) (p₀ : ℝ × HilbertParameters)
    {input output : mixedStageChord G (P₀.data s) s}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage s) input.val output.val) :
    OriginalCompactRelativeFredholmAt Vertex (nativeStageBrane s)
      Qf Qr bf br p₀ δ u.map input.val output.val := by
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (nativeStageBrane s).model.Boundaryless := inferInstanceAs (nativeStageModel s).Boundaryless
  let _ : IsManifold (nativeStageBrane s).model ∞ (nativeStageBrane s).carrier :=
    (nativeStageBrane_valid s).1
  obtain ⟨gPlus, hWeightPlus, hSPlus⟩ :=
    ordinaryCompactSpectra_at_retainedWeight G φ P₀ hWeight s
      (ordinaryStage_is_base_or_height_of_chord G φ P₀ s input) input
  obtain ⟨gMinus, hWeightMinus, hSMinus⟩ :=
    ordinaryCompactSpectra_at_retainedWeight G φ P₀ hWeight s
      (ordinaryStage_is_base_or_height_of_chord G φ P₀ s output) output
  exact exists_originalCompactRelativeFredholm_of_endpointSupplier
    Vertex (nativeStageBrane s) (Floer.V4.graphBranes_valid G φ _).2.1
    (nativeStageBrane_valid s).2.1 Qf Qr bf br p₀
    (graphBranes_support G φ Floer.V2.Label.vertex) (nativeStageBrane_support s) u
    hWeightPlus hWeightMinus hSPlus hSMinus (ordinaryEndpointEndJets G φ P₀ s hWeight)

end Graph

end JainFirst.Unconditional.RelativeContinuationFredholm
