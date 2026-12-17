module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionCompact
public import JainFirst.Pairwise.NativeCylindricalEndsLagrangian
public import JainFirst.Floer.V4.PairExistence.GraphLagrangians
public import JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
import all JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral

/-! Read the compact fixed-boundary continuation proof on each of the paper's
actual pairs, not just on two unidentified compact subsets. The graph vertex,
ordinary stage, exact cylindrical end, and moved final-frame lower branes
have their original smooth carriers and embeddings. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets Unconditional.ContinuationWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Λ" => HilbertParameters
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "I" => sphereProductModel D
local notation "Fc" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Y" => StripLp (E := Fc) 4
local notation "σ" => sphereProductForm D

/-- The witness intentionally exposes the literal map, the original exact
chord paths and the two native `BraneData` tangents at each displaced point. -/
def FixedPairSection (low high : BraneData I Target) (δ : ℝ)
    {Pminus Pplus : StripData σ} {D₀ : ContinuationData σ} {O K : Set Target}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (a₀ : Λ)
    (u : C(Square, Target)) (input output : C(ChordInterval, Target)) : Prop :=
    ∃ (planes : Bool → ℝ → Submodule ℝ Fc) (S : SpatialStripTube I (M := Target) δ planes)
      (Ψ : StripW1p δ planes 4 × Λ → Y)
      (L : StripW1p δ planes 4 →L[ℝ] Y) (B : Λ →L[ℝ] Y),
      S.map 0 = u ∧
      (∀ b t, S.map b (chordStart, t) = output t ∧ S.map b (chordFinish, t) = input t) ∧
      (∀ b ∈ S.region, ∀ s,
        S.map b (stripParameter s, chordStart) ∈ low.support ∧
        S.map b (stripParameter s, chordFinish) ∈ high.support) ∧
      (∀ b ∈ S.core, ∀ s v, S.frame b (s,0) v ∈ planes false s ↔
        low.TangentAt (stripMap (S.map b) (s,0)) v) ∧
      (∀ b ∈ S.core, ∀ s v, S.frame b (s,1) v ∈ planes true s ↔
        high.TangentAt (stripMap (S.map b) (s,1)) v) ∧
      ContDiffOn ℝ ∞ Ψ (S.region ×ˢ (univ : Set Λ)) ∧ Ψ (0, a₀) = 0 ∧
      HasFDerivAt (fun b ↦ Ψ (b, a₀)) L 0 ∧ HasFDerivAt Ψ (L.coprod B) (0, a₀) ∧
      (∀ b : StripW1p δ planes 4, L b =ᵐ[ν] fun z ↦
        (b.val z).2.1 + S.continuationPrincipalInFrame (family.data a₀) z 0 (b.val z).2.2 +
          fderiv ℝ (S.continuationZerothResidualInFrame (family.data a₀) z) 0 (b.val z).1) ∧
      (∀ a : Λ, B a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        fderiv ℝ (fun a' ↦ S.frame 0 z
          (continuationNativeResidual (family.data a') (S.map 0) z)) a₀ a) ∧
      (∀ b ∈ S.core, ∀ a : Λ,
        ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) Floer.closedStrip ∧
          Ψ (b, a) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
            S.frame b z (continuationNativeResidual (family.data a) (S.map b) z)) ∧
      (∀ b ∈ S.core, ∀ a : Λ, Ψ (b, a) = 0 ↔
        ∀ z ∈ Floer.openStrip, continuationNativeResidual (family.data a) (S.map b) z = 0)

/-- Apply the exact compact producer to the given smooth embeddings. The
assembler writes `low` and `high` themselves into the witness. -/
theorem exists_fixedPairNativeSection_of_actualEmbeddings
    (low high : BraneData I Target) [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : Manifold.IsSmoothEmbedding low.model I ∞ low.embedding)
    (hHigh : Manifold.IsSmoothEmbedding high.model I ∞ high.embedding)
    {Pminus Pplus : StripData σ} {D₀ : ContinuationData σ} {O K : Set Target}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (a₀ : Λ)
    {L₀ L₁ : Set Target} (hlow : low.support = L₀) (hhigh : high.support = L₁)
    {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip (family.data a₀) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    {δ : ℝ} (hδ : 0 ≤ δ) (hEnd : ContinuationStripFullEndJets u δ) :
    FixedPairSection low high δ family a₀ u.map input output := by
  subst L₀
  subst L₁
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding low.embedding hLow
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding high.embedding hHigh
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
  let u' : ContinuationStrip (family.data a₀) (fun _ ↦ range ⇑j₀)
      (fun _ ↦ range ⇑j₁) input output :=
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
  have hSection := exists_fixedSphereProduct_nativeContinuationSection j₀ j₁
    (sphereProductForm_isSymplectic D).isNondegenerate family a₀ u' hδ hEnd'
  dsimp only [u'] at hSection
  rw [hLowBrane, hHighBrane, hLowRange, hHighRange] at hSection
  exact hSection

section Graph

open GraphTrace NativeCylindricalOriginalEnds Unconditional.OrdinaryStage

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "DartForm" => sphereProductForm (Dart E)
local notation "DartTarget" => (Dart E → UnitSphere)
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex
local notation "VertexModel" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

variable {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  (K : CompactContinuationFamily Pminus Pplus) (a₀ : HilbertParameters)

/-- Ordinary continuation on the very same vertex/stage pair. In particular
`stage = ∅` is retained; there is no nonempty-stage restriction. -/
theorem exists_ordinaryFixedPairNativeSection (stage : Finset E)
    {input : HamiltonianChord Pplus G.vertexConstraint (edgeStage stage)}
    {output : HamiltonianChord Pminus G.vertexConstraint (edgeStage stage)}
    (u : ContinuationStrip (K.family.data a₀) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ edgeStage stage) input.val output.val)
    {δ : ℝ} (hδ : 0 ≤ δ) (hEnd : ContinuationStripFullEndJets u δ) :
    FixedPairSection Vertex (nativeStageBrane stage) δ K.family a₀ u.map input.val output.val := by
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (nativeStageBrane stage).model.Boundaryless := inferInstanceAs (nativeStageModel stage).Boundaryless
  let _ : IsManifold (nativeStageBrane stage).model ∞ (nativeStageBrane stage).carrier :=
    (nativeStageBrane_valid stage).1
  exact exists_fixedPairNativeSection_of_actualEmbeddings Vertex (nativeStageBrane stage)
    (Floer.V4.graphBranes_valid G φ _).2.1.isSmoothEmbedding
    (nativeStageBrane_valid stage).2.1.isSmoothEmbedding K.family a₀
    (graphBranes_support G φ Floer.V2.Label.vertex) (nativeStageBrane_support stage) u hδ hEnd

/-- The selected ordinary-family end-jet theorem applies directly when
both retained endpoints are over the same fixed stage. This uses the δ
already retained by the common-weight selection, not a smaller chart weight. -/
theorem exists_retainedOrdinaryFixedPairNativeSection
    {a : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {δ : ℝ}
    (hδ : 0 ≤ δ) (hEnd : OrdinaryContinuationEndJets G φ (a := a) (F := F) (aL := aL) δ)
    (P₁ P₂ : OrdinaryStageFamily G φ a F aL) (stage : Finset E)
    (family : CompactContinuationFamily (P₁.data stage) (P₂.data stage)) (c : Λ)
    {input : mixedStageChord G (P₂.data stage) stage} {output : mixedStageChord G (P₁.data stage) stage}
    (u : ContinuationStrip (family.family.data c) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ edgeStage stage) input.val output.val) :
    FixedPairSection Vertex (nativeStageBrane stage) δ family.family c u.map input.val output.val :=
  exists_ordinaryFixedPairNativeSection G φ family c stage u hδ
    (hEnd P₁ P₂ stage stage family c _ _ (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩) u)

variable (edge : E) {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (i : Finset E × Bool)

/-- The two incoming compact ends are their literal ordinary stage branes
(including the embedding, carrier/model and displaced tangent images). -/
theorem nativeTraceEndStageBrane_false_eq_nativeStageBrane (stage : Finset E) :
    nativeTraceEndStageBrane hR hsmall edge (stage, false) = nativeStageBrane stage := by
  simp only [nativeTraceEndStageBrane, nativeTraceEndStageParam, nativeStageBrane]

local notation "TraceEnd" => nativeTraceEndStageBrane hR hsmall edge i

/-- The true compact cylindrical end pair in the physical Hamiltonian picture.
Both continuation endpoints may be any retained data for this same pair. -/
theorem exists_compactTraceEndPhysicalNativeSection
    {input : HamiltonianChord Pplus G.vertexConstraint (TraceEnd).support}
    {output : HamiltonianChord Pminus G.vertexConstraint (TraceEnd).support}
    (u : ContinuationStrip (K.family.data a₀) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (TraceEnd).support) input.val output.val)
    {δ : ℝ} (hδ : 0 ≤ δ) (hEnd : ContinuationStripFullEndJets u δ) :
    FixedPairSection Vertex TraceEnd δ K.family a₀ u.map input.val output.val := by
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (TraceEnd).model.Boundaryless := inferInstanceAs (nativeStageModel i.1).Boundaryless
  let _ : IsManifold (TraceEnd).model ∞ (TraceEnd).carrier :=
    (nativeTraceEndStageBrane_valid hR hsmall edge i).1
  exact exists_fixedPairNativeSection_of_actualEmbeddings Vertex TraceEnd
    (Floer.V4.graphBranes_valid G φ _).2.1.isSmoothEmbedding
    (nativeTraceEndStageBrane_valid hR hsmall edge i).2.1.isSmoothEmbedding K.family a₀
    (graphBranes_support G φ Floer.V2.Label.vertex) rfl u hδ hEnd

/-- The actual moved lower brane after the retained Hamiltonian image, used
with the true compact upper end in its final-time frame. -/
theorem exists_compactTraceEndFinalNativeSection (A : StripData DartForm)
    {input : HamiltonianChord Pplus (chordFinalLower A G.vertexConstraint) (TraceEnd).support}
    {output : HamiltonianChord Pminus (chordFinalLower A G.vertexConstraint) (TraceEnd).support}
    (u : ContinuationStrip (K.family.data a₀) (fun _ ↦ chordFinalLower A G.vertexConstraint)
      (fun _ ↦ (TraceEnd).support) input.val output.val)
    {δ : ℝ} (hδ : 0 ≤ δ) (hEnd : ContinuationStripFullEndJets u δ) :
    FixedPairSection (chordFinalLowerBrane A Vertex) TraceEnd δ K.family a₀ u.map input.val output.val := by
  let Low := chordFinalLowerBrane A Vertex
  let _ : Low.model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold Low.model ∞ Low.carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (TraceEnd).model.Boundaryless := inferInstanceAs (nativeStageModel i.1).Boundaryless
  let _ : IsManifold (TraceEnd).model ∞ (TraceEnd).carrier :=
    (nativeTraceEndStageBrane_valid hR hsmall edge i).1
  have hLow : Manifold.IsSmoothEmbedding Low.model (sphereProductModel (Dart E)) ∞ Low.embedding :=
    (Unconditional.ContinuationWeight.chordFlowForward_lagrangianEmbedding A
      (sphereProductForm_isSymplectic (Dart E)) (Floer.V4.graphBranes_valid G φ _).2.1).isSmoothEmbedding
  have hLowSupport : Low.support = chordFinalLower A G.vertexConstraint := by
    rw [chordFinalLowerBrane_support, graphBranes_support G φ Floer.V2.Label.vertex]
    rfl
  exact exists_fixedPairNativeSection_of_actualEmbeddings Low TraceEnd hLow
    (nativeTraceEndStageBrane_valid hR hsmall edge i).2.1.isSmoothEmbedding
    K.family a₀ hLowSupport rfl u hδ hEnd

end Graph
end JainFirst.Pairwise.NativeSelectedContinuationSection
