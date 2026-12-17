module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactBranes
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactWeightProjection
public import JainFirst.Unconditional.ContinuationEndJets.CompactContinuation
public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral

/-! Compact Fredholm cases for actual ordinary and cylindrical boundary
labels. The corresponding retained weight and end-jet statements are used
at the original endpoints of the given continuation strip. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationData
open Unconditional.ContinuationEndJets Unconditional.ContinuationWeight Unconditional.OrdinaryStage
open GraphTrace NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "σ" => sphereProductForm D
local notation "I" => sphereProductModel D
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex
local notation "VertexModel" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "hσ" => sphereProductForm_isSymplectic D

/-- At every actual chord either the base certificate or the retained
height certificate applies. In the disjoint full-stage branch the literal
ordinary chord carrier is empty, not an omitted spectral case. -/
theorem ordinaryStage_is_base_or_height_of_chord
    {a : D → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) (s : Finset E)
    (g : mixedStageChord G (P.data s) s) : s = ∅ ∨ HeightStage G s := by
  by_cases h₀ : s = ∅
  · exact Or.inl h₀
  refine Or.inr ⟨h₀,?_⟩
  rintro ⟨rfl,hdisj⟩
  exact (isEmpty_chords_final P hdisj).false g

theorem exists_retainedOrdinaryFixedPairFredholm
    {a : D → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {δ : ℝ}
    (hWeight : ∀ P : OrdinaryStageFamily G φ a F aL, OrdinaryStageAllStagesAdmissible G φ P δ)
    (P₁ P₂ : OrdinaryStageFamily G φ a F aL) (s : Finset E)
    (K : CompactContinuationFamily (P₁.data s) (P₂.data s)) (b : HilbertParameters)
    {input : mixedStageChord G (P₂.data s) s} {output : mixedStageChord G (P₁.data s) s}
    (u : ContinuationStrip (K.family.data b) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ edgeStage s) input.val output.val) :
    FixedPairFredholmWitness Vertex (nativeStageBrane s) K.family b δ u.map input.val output.val := by
  obtain ⟨gPlus,hWeightPlus,hSPlus⟩ := ordinaryCompactSpectra_at_retainedWeight G φ P₂ (hWeight P₂) s
    (ordinaryStage_is_base_or_height_of_chord G φ P₂ s input) input
  obtain ⟨gMinus,hWeightMinus,hSMinus⟩ := ordinaryCompactSpectra_at_retainedWeight G φ P₁ (hWeight P₁) s
    (ordinaryStage_is_base_or_height_of_chord G φ P₁ s output) output
  have hEnd := ordinaryContinuationEndJets G φ hWeight P₁ P₂ s s K b _ _
    (fun _ _ ↦ ⟨rfl,rfl⟩) (fun _ _ ↦ ⟨rfl,rfl⟩) u
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (nativeStageBrane s).model.Boundaryless := inferInstanceAs (nativeStageModel s).Boundaryless
  let _ : IsManifold (nativeStageBrane s).model ∞ (nativeStageBrane s).carrier := (nativeStageBrane_valid s).1
  exact exists_braneCompactContinuationSection_fredholm Vertex (nativeStageBrane s)
    (Floer.V4.graphBranes_valid G φ _).2.1 (nativeStageBrane_valid s).2.1 K.family b
    (graphBranes_support G φ Floer.V2.Label.vertex) (nativeStageBrane_support s) u hWeightPlus hWeightMinus hSPlus hSMinus hEnd

variable (edge : E) {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (i : Finset E × Bool)
local notation "TraceEnd" => nativeTraceEndStageBrane hR hsmall edge i

/-- Exact compact physical Hamiltonian picture, allowing distinct original
collar data and keeping both genuine chords of the same original pair. -/
theorem exists_compactTraceEndPhysicalFredholm
    {Pminus Pplus : StripData σ} (K : CompactContinuationFamily Pminus Pplus) (b : HilbertParameters)
    {input : HamiltonianChord Pplus G.vertexConstraint (TraceEnd).support}
    {output : HamiltonianChord Pminus G.vertexConstraint (TraceEnd).support}
    (u : ContinuationStrip (K.family.data b) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (TraceEnd).support) input.val output.val)
    {δ gPlus gMinus : ℝ} (hWeightPlus : AdmissibleWeight δ gPlus) (hWeightMinus : AdmissibleWeight δ gMinus)
    (hSPlus : EndSpectralRealization Pplus Vertex TraceEnd (chordFlow Pplus 0) input gPlus)
    (hSMinus : EndSpectralRealization Pminus Vertex TraceEnd (chordFlow Pminus 0) output gMinus)
    (hEnd : ContinuationStripFullEndJets u δ) :
    FixedPairFredholmWitness Vertex TraceEnd K.family b δ u.map input.val output.val := by
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (TraceEnd).model.Boundaryless := inferInstanceAs (nativeStageModel i.1).Boundaryless
  let _ : IsManifold (TraceEnd).model ∞ (TraceEnd).carrier :=
    (nativeTraceEndStageBrane_valid hR hsmall edge i).1
  exact exists_braneCompactContinuationSection_fredholm Vertex TraceEnd
    (Floer.V4.graphBranes_valid G φ _).2.1 (nativeTraceEndStageBrane_valid hR hsmall edge i).2.1
    K.family b (graphBranes_support G φ Floer.V2.Label.vertex) rfl u hWeightPlus hWeightMinus hSPlus hSMinus hEnd

/-- The actual final-time fixed pair, not the physical lower brane reused as
an abstract proxy. Both spectral statements retain their literal full paths. -/
theorem exists_compactTraceEndFinalFredholm
    (A : StripData σ) {Pminus Pplus : StripData σ}
    (K : CompactContinuationFamily Pminus Pplus) (b : HilbertParameters)
    {input : HamiltonianChord Pplus (chordFinalLower A G.vertexConstraint) (TraceEnd).support}
    {output : HamiltonianChord Pminus (chordFinalLower A G.vertexConstraint) (TraceEnd).support}
    (u : ContinuationStrip (K.family.data b) (fun _ ↦ chordFinalLower A G.vertexConstraint)
      (fun _ ↦ (TraceEnd).support) input.val output.val)
    {δ gPlus gMinus : ℝ} (hWeightPlus : AdmissibleWeight δ gPlus) (hWeightMinus : AdmissibleWeight δ gMinus)
    (hSPlus : EndSpectralRealization Pplus (chordFinalLowerBrane A Vertex) TraceEnd (chordFlow Pplus 0) input gPlus)
    (hSMinus : EndSpectralRealization Pminus (chordFinalLowerBrane A Vertex) TraceEnd (chordFlow Pminus 0) output gMinus)
    (hEnd : ContinuationStripFullEndJets u δ) :
    FixedPairFredholmWitness (chordFinalLowerBrane A Vertex) TraceEnd K.family b δ u.map input.val output.val := by
  let Low := chordFinalLowerBrane A Vertex
  let _ : Low.model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold Low.model ∞ Low.carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (TraceEnd).model.Boundaryless := inferInstanceAs (nativeStageModel i.1).Boundaryless
  let _ : IsManifold (TraceEnd).model ∞ (TraceEnd).carrier :=
    (nativeTraceEndStageBrane_valid hR hsmall edge i).1
  have hLow : (hσ).isNondegenerate.IsLagrangianEmbedding Low.model Low.embedding :=
    chordFlowForward_lagrangianEmbedding A (hσ) (Floer.V4.graphBranes_valid G φ _).2.1
  have hLowSupport : Low.support = chordFinalLower A G.vertexConstraint := by
    rw [chordFinalLowerBrane_support, graphBranes_support G φ Floer.V2.Label.vertex]
    rfl
  exact exists_braneCompactContinuationSection_fredholm Low TraceEnd hLow
    (nativeTraceEndStageBrane_valid hR hsmall edge i).2.1 K.family b hLowSupport rfl u
    hWeightPlus hWeightMinus hSPlus hSMinus hEnd

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.exists_retainedOrdinaryFixedPairFredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_retainedOrdinaryFixedPairFredholm

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.exists_compactTraceEndPhysicalFredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_compactTraceEndPhysicalFredholm

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.exists_compactTraceEndFinalFredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_compactTraceEndFinalFredholm

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
