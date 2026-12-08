module

public import JainFirst.Unconditional.ContinuationChordEnds.Main
public import JainFirst.Unconditional.OrderedLevels.Nondegenerate
public import JainFirst.Floer.V4.PairExistence.PairEndpointAdapter
public import JainFirst.Unconditional.OrdinaryStage.Selection
public import JainFirst.Unconditional.ContinuationWeight.CylindricalAllEnds
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.CylindricalGraphBraneAttachment
import all JainFirst.Pairwise.CylindricalGraphFredholmTransversality

/-!
# The endpoint hypotheses for every required endpoint family, and the collar forms

Blueprint action `continuation-maps--central-level-chord-ends`, lane `continuation_chord_ends`.

The generic theorem `exists_continuationStrip_of_limitLevel` takes, per end, an `EndpointRegime` and the
closedness of the two label supports. They are discharged here per ENDPOINT FAMILY, so that every
continuation family whose ends are these data (the selected fixed continuations, their recentered window
limits, and the finite-neck homotopies `H_τ` once constructed) only has to supply its own exact collars:

* ordinary stages `P.data s` of every member `P` and every stage `s` (protected base stage included),
  compact regime, from `OrderedLevels.stageNondegenerate` (`ordinaryStage_endpointRegime`);
* retained cylindrical compact physical ends `originalHeightData … i`, compact regime, from the retained
  endpoint certificate `NondegenerateChordEndpoints` through `nondegeneratePair_chordFlow`
  (`cylindricalCompactEnd_endpointRegime`);
* retained noncompact edge-first ends `actualSharedData … s` with `lowerBrane` (outgoing, all stages;
  incoming, proper stages) and `upperBrane s`, zero-Hamiltonian regime on the noncompact ambient, from
  the same retained certificate through `retained_outgoing_tangent_isCompl` /
  `retained_incoming_tangent_isCompl` (`cylindricalEdgeOutgoing_endpointRegime`,
  `cylindricalEdgeIncoming_endpointRegime`);
* closedness of every label support: compact carriers, or proper embeddings for the noncompact
  cylindrical labels.

The collar forms: `exists_continuationStrip_of_collars` (exact collars `Iic 0` and `Ici 1`, the form
of every selected continuation family, `R = 1`) and `exists_continuationStrip_of_autonomous`
(`ContinuationData.ofStripData A`, fixed labels).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationChordEnds

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

section Generic

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)

/-- A label with compact carrier and continuous embedding has closed support. -/
theorem isClosed_support_of_compactCarrier (L : BraneData I M) [CompactSpace L.carrier]
    (hc : Continuous L.embedding) : IsClosed L.support :=
  (isCompact_range hc).isClosed

/-- A label whose embedding is a proper map has closed support. -/
theorem isClosed_support_of_isProperMap (L : BraneData I M) (hp : IsProperMap L.embedding) :
    IsClosed L.support :=
  hp.isClosed_range

theorem exactOnStripData_mono {K : ContinuationData form} {A : StripData form} {S T : Set ℝ}
    (h : K.ExactOnStripData A T) (hST : S ⊆ T) : K.ExactOnStripData A S :=
  ⟨fun s hs ↦ h.hamiltonian s (hST hs), fun s hs ↦ h.complexStructure s (hST hs)⟩

/-- **Collar form** (every selected fixed continuation and every recentered window limit of one):
exact collars `Iic 0` and `Ici 1`, labels fixed on the collars and at the compactified ends. -/
theorem exists_continuationStrip_of_collars (hω : form.IsSymplectic)
    {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) ∞ ι) (hιe : IsEmbedding ι)
    (K : ContinuationData form) (lower upper : ChordInterval → Set M)
    {ANeg APos : StripData form} {L0Neg L1Neg L0Pos L1Pos : BraneData I M}
    [L0Neg.model.Boundaryless] [IsManifold L0Neg.model ∞ L0Neg.carrier]
    [L1Neg.model.Boundaryless] [IsManifold L1Neg.model ∞ L1Neg.carrier]
    [L0Pos.model.Boundaryless] [IsManifold L0Pos.model ∞ L0Pos.carrier]
    [L1Pos.model.Boundaryless] [IsManifold L1Pos.model ∞ L1Pos.carrier]
    (hregNeg : EndpointRegime hω ANeg L0Neg L1Neg) (hregPos : EndpointRegime hω APos L0Pos L1Pos)
    (hclosed0Neg : IsClosed L0Neg.support) (hclosed1Neg : IsClosed L1Neg.support)
    (hclosed0Pos : IsClosed L0Pos.support) (hclosed1Pos : IsClosed L1Pos.support)
    (hKNeg : K.ExactOnStripData ANeg (Iic 0)) (hKPos : K.ExactOnStripData APos (Ici 1))
    (hlowNeg : ∀ s ≤ 0, lower (stripParameter s) = L0Neg.support)
    (hupNeg : ∀ s ≤ 0, upper (stripParameter s) = L1Neg.support)
    (hlowPos : ∀ s, 1 ≤ s → lower (stripParameter s) = L0Pos.support)
    (hupPos : ∀ s, 1 ≤ s → upper (stripParameter s) = L1Pos.support)
    (hlowStart : lower chordStart = L0Neg.support) (hupStart : upper chordStart = L1Neg.support)
    (hlowFinish : lower chordFinish = L0Pos.support) (hupFinish : upper chordFinish = L1Pos.support)
    {v : R2 → M} (hv : ContMDiffOn IR I ∞ v closedStrip)
    (hEq : ∀ z ∈ openStrip, ContinuationEquationAt K v z)
    (hlower : ∀ z ∈ closedStrip, z.2 = 0 → v z ∈ lower (stripParameter z.1))
    (hupper : ∀ z ∈ closedStrip, z.2 = 1 → v z ∈ upper (stripParameter z.1))
    (hcpt : IsCompact (closure (v '' closedStrip)))
    (hfin : IntegrableOn (continuationRawDensity K v) openStrip) :
    ∃ (xNeg : HamiltonianChord ANeg L0Neg.support L1Neg.support)
      (xPos : HamiltonianChord APos L0Pos.support L1Pos.support)
      (u : ContinuationStrip K lower upper xPos.val xNeg.val),
      TendstoUniformlyOn (fun s t ↦ v (s, t)) (fun t ↦ xNeg.val (chordParameter t)) atBot
          (Icc (0 : ℝ) 1) ∧
        TendstoUniformlyOn (fun s t ↦ v (s, t)) (fun t ↦ xPos.val (chordParameter t)) atTop
          (Icc (0 : ℝ) 1) ∧
        (∀ z ∈ closedStrip, stripMap u.map z = v z) ∧
        (∀ z ∈ openStrip, continuationDensity K u.map z = continuationRawDensity K v z) ∧
        u.energy = ∫ z in openStrip, continuationRawDensity K v z :=
  exists_continuationStrip_of_limitLevel hω hι hιe K lower upper hregNeg hregPos
    hclosed0Neg hclosed1Neg hclosed0Pos hclosed1Pos 1
    (exactOnStripData_mono hKNeg (fun s hs ↦ show s ≤ 0 by linarith [show s ≤ -1 from hs]))
    hKPos
    (fun s hs ↦ hlowNeg s (by linarith)) (fun s hs ↦ hupNeg s (by linarith)) hlowPos hupPos
    hlowStart hupStart hlowFinish hupFinish hv hEq hlower hupper hcpt hfin

/-- The length-independent datum agrees with its strip datum on every source interval. -/
theorem ofStripData_exactOnStripData (A : StripData form) (T : Set ℝ) :
    (ContinuationData.ofStripData A).ExactOnStripData A T :=
  ⟨fun _ _ _ _ ↦ rfl, fun s _ t x ↦ by
    ext ξ
    exact ofStripData_tangentEndomorphism A ((s, t), x) ξ⟩

/-- **Autonomous form**: a limit level of an autonomous datum with fixed labels. -/
theorem exists_continuationStrip_of_autonomous (hω : form.IsSymplectic)
    {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) ∞ ι) (hιe : IsEmbedding ι)
    {A : StripData form} {L₀ L₁ : BraneData I M}
    [L₀.model.Boundaryless] [IsManifold L₀.model ∞ L₀.carrier]
    [L₁.model.Boundaryless] [IsManifold L₁.model ∞ L₁.carrier]
    (hreg : EndpointRegime hω A L₀ L₁) (hclosed₀ : IsClosed L₀.support)
    (hclosed₁ : IsClosed L₁.support)
    {v : R2 → M} (hv : ContMDiffOn IR I ∞ v closedStrip)
    (hEq : ∀ z ∈ openStrip, ContinuationEquationAt (ContinuationData.ofStripData A) v z)
    (hlower : ∀ z ∈ closedStrip, z.2 = 0 → v z ∈ L₀.support)
    (hupper : ∀ z ∈ closedStrip, z.2 = 1 → v z ∈ L₁.support)
    (hcpt : IsCompact (closure (v '' closedStrip)))
    (hfin : IntegrableOn (continuationRawDensity (ContinuationData.ofStripData A) v) openStrip) :
    ∃ (xNeg xPos : HamiltonianChord A L₀.support L₁.support)
      (u : ContinuationStrip (ContinuationData.ofStripData A) (fun _ ↦ L₀.support)
        (fun _ ↦ L₁.support) xPos.val xNeg.val),
      TendstoUniformlyOn (fun s t ↦ v (s, t)) (fun t ↦ xNeg.val (chordParameter t)) atBot
          (Icc (0 : ℝ) 1) ∧
        TendstoUniformlyOn (fun s t ↦ v (s, t)) (fun t ↦ xPos.val (chordParameter t)) atTop
          (Icc (0 : ℝ) 1) ∧
        (∀ z ∈ closedStrip, stripMap u.map z = v z) ∧
        (∀ z ∈ openStrip, continuationDensity (ContinuationData.ofStripData A) u.map z =
          continuationRawDensity (ContinuationData.ofStripData A) v z) ∧
        u.energy = ∫ z in openStrip, continuationRawDensity (ContinuationData.ofStripData A) v z :=
  exists_continuationStrip_of_limitLevel hω hι hιe (ContinuationData.ofStripData A)
    (fun _ ↦ L₀.support) (fun _ ↦ L₁.support) hreg hreg hclosed₀ hclosed₁ hclosed₀ hclosed₁ 0
    (ofStripData_exactOnStripData A _) (ofStripData_exactOnStripData A _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl rfl rfl rfl hv hEq
    hlower hupper hcpt hfin

/-- **Completion of every limit level of one continuation problem.** Every smooth limit map of the
continuation datum `K` with the boundary tracks `lower`, `upper`, with compact image closure and finite
energy, converges at both ends to complete chords of the end data `ANeg`, `APos` between the end label
sets, and is the strip map of a native `ContinuationStrip` with those chords, with the same density and
energy. -/
def LimitLevelsComplete (K : ContinuationData form) (lower upper : ChordInterval → Set M)
    (ANeg APos : StripData form) (L0Neg L1Neg L0Pos L1Pos : Set M) : Prop :=
  ∀ v : R2 → M, ContMDiffOn IR I ∞ v closedStrip →
    (∀ z ∈ openStrip, ContinuationEquationAt K v z) →
    (∀ z ∈ closedStrip, z.2 = 0 → v z ∈ lower (stripParameter z.1)) →
    (∀ z ∈ closedStrip, z.2 = 1 → v z ∈ upper (stripParameter z.1)) →
    IsCompact (closure (v '' closedStrip)) →
    IntegrableOn (continuationRawDensity K v) openStrip →
    ∃ (xNeg : HamiltonianChord ANeg L0Neg L1Neg) (xPos : HamiltonianChord APos L0Pos L1Pos)
      (u : ContinuationStrip K lower upper xPos.val xNeg.val),
      TendstoUniformlyOn (fun s t ↦ v (s, t)) (fun t ↦ xNeg.val (chordParameter t)) atBot
          (Icc (0 : ℝ) 1) ∧
        TendstoUniformlyOn (fun s t ↦ v (s, t)) (fun t ↦ xPos.val (chordParameter t)) atTop
          (Icc (0 : ℝ) 1) ∧
        (∀ z ∈ closedStrip, stripMap u.map z = v z) ∧
        (∀ z ∈ openStrip, continuationDensity K u.map z = continuationRawDensity K v z) ∧
        u.energy = ∫ z in openStrip, continuationRawDensity K v z

/-- **Collar form with the collar clauses of the selected families.** Exact collars `Iic 0`, `Ici 1`;
each track equals the end label set on its collar and at its compactified end, in the literal form of
the fields `lower_negative_collar` / `lower_positive_collar` of the selected moving families (and
trivially for fixed tracks). The end label sets are the supports of branes in a retained regime. -/
theorem limitLevelsComplete_of_collars (hω : form.IsSymplectic)
    {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) ∞ ι) (hιe : IsEmbedding ι)
    (K : ContinuationData form) (lower upper : ChordInterval → Set M)
    {ANeg APos : StripData form} {B0Neg B1Neg B0Pos B1Pos : BraneData I M}
    [B0Neg.model.Boundaryless] [IsManifold B0Neg.model ∞ B0Neg.carrier]
    [B1Neg.model.Boundaryless] [IsManifold B1Neg.model ∞ B1Neg.carrier]
    [B0Pos.model.Boundaryless] [IsManifold B0Pos.model ∞ B0Pos.carrier]
    [B1Pos.model.Boundaryless] [IsManifold B1Pos.model ∞ B1Pos.carrier]
    (hregNeg : EndpointRegime hω ANeg B0Neg B1Neg) (hregPos : EndpointRegime hω APos B0Pos B1Pos)
    (hclosed0Neg : IsClosed B0Neg.support) (hclosed1Neg : IsClosed B1Neg.support)
    (hclosed0Pos : IsClosed B0Pos.support) (hclosed1Pos : IsClosed B1Pos.support)
    (hKNeg : K.ExactOnStripData ANeg (Iic 0)) (hKPos : K.ExactOnStripData APos (Ici 1))
    {L0Neg L1Neg L0Pos L1Pos : Set M}
    (h0Neg : B0Neg.support = L0Neg) (h1Neg : B1Neg.support = L1Neg)
    (h0Pos : B0Pos.support = L0Pos) (h1Pos : B1Pos.support = L1Pos)
    (hlowNeg : ∀ c : ChordInterval, (c = chordStart ∨ ∃ r : ℝ, r ≤ 0 ∧ c = stripParameter r) →
      lower c = L0Neg)
    (hupNeg : ∀ c : ChordInterval, (c = chordStart ∨ ∃ r : ℝ, r ≤ 0 ∧ c = stripParameter r) →
      upper c = L1Neg)
    (hlowPos : ∀ c : ChordInterval, (c = chordFinish ∨ ∃ r : ℝ, 1 ≤ r ∧ c = stripParameter r) →
      lower c = L0Pos)
    (hupPos : ∀ c : ChordInterval, (c = chordFinish ∨ ∃ r : ℝ, 1 ≤ r ∧ c = stripParameter r) →
      upper c = L1Pos) :
    LimitLevelsComplete K lower upper ANeg APos L0Neg L1Neg L0Pos L1Pos := by
  subst h0Neg h1Neg h0Pos h1Pos
  intro v hv hEq hlower hupper hcpt hfin
  exact exists_continuationStrip_of_collars hω hι hιe K lower upper hregNeg hregPos
    hclosed0Neg hclosed1Neg hclosed0Pos hclosed1Pos hKNeg hKPos
    (fun s hs ↦ hlowNeg _ (Or.inr ⟨s, hs, rfl⟩)) (fun s hs ↦ hupNeg _ (Or.inr ⟨s, hs, rfl⟩))
    (fun s hs ↦ hlowPos _ (Or.inr ⟨s, hs, rfl⟩)) (fun s hs ↦ hupPos _ (Or.inr ⟨s, hs, rfl⟩))
    (hlowNeg _ (Or.inl rfl)) (hupNeg _ (Or.inl rfl)) (hlowPos _ (Or.inl rfl))
    (hupPos _ (Or.inl rfl)) hv hEq hlower hupper hcpt hfin

end Generic

section FinalFrame

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  {form : SmoothTwoForm I M}

/-- **Final-time frame ends** (`chordFinalFrameData A hω` with the moved lower brane): zero-Hamiltonian
regime, from the retained nondegeneracy of `A` through `nondegeneratePair_chordFinalFrame`. -/
theorem finalFrame_endpointRegime (hω : form.IsSymplectic) (A : StripData form)
    (L₀ L₁ : BraneData I M)
    (hnd : NondegeneratePair (I₀ := L₀.model) (I₁ := L₁.model) A hω.isNondegenerate L₀.embedding
      L₁.embedding (chordFlow A 0)) :
    EndpointRegime hω (chordFinalFrameData A hω) (ContinuationWeight.chordFinalLowerBrane A L₀) L₁ :=
  Or.inl ⟨fun _ _ ↦ rfl, ContinuationWeight.nondegeneratePair_chordFinalFrame A hω L₀ L₁ hnd⟩

/-- The moved lower brane of a final-time frame has closed support when the original one has. -/
theorem finalFrameLower_support_isClosed (hω : form.IsSymplectic) (A : StripData form)
    (L₀ : BraneData I M) (h : IsClosed L₀.support) :
    IsClosed (ContinuationWeight.chordFinalLowerBrane A L₀).support := by
  rw [ContinuationWeight.chordFinalLowerBrane_support]
  exact (h.isCompact.image ((chordFlow_contMDiff A hω.isNondegenerate).comp
    ((contMDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk contMDiff_id)).continuous).isClosed

end FinalFrame

section Ordinary

open JainFirst.Pairwise JainFirst.Unconditional.OrderedLevels JainFirst.Unconditional.OrdinaryStage

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- **Ordinary stages** (every member `P`, every stage `s`, base stage included): compact regime, from
the native nondegeneracy `OrderedLevels.stageNondegenerate` of every stage. -/
theorem ordinaryStage_endpointRegime {a : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) :
    EndpointRegime (sphereProductForm_isSymplectic (Dart E)) (P.data s)
      (graphBranes G φ JainFirst.Floer.V2.Label.vertex) (nativeStageBrane s) :=
  Or.inr ⟨inferInstance, stageNondegenerate G φ a F aL P s⟩

/-- The vertex brane has closed support. -/
theorem vertexBrane_support_isClosed :
    IsClosed (graphBranes G φ JainFirst.Floer.V2.Label.vertex).support := by
  have : CompactSpace (graphBranes G φ JainFirst.Floer.V2.Label.vertex).carrier :=
    inferInstanceAs (CompactSpace (V → TrineLevel))
  exact isClosed_support_of_compactCarrier _
    (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex).isEmbedding.continuous

/-- Every stage brane has closed support. -/
theorem stageBrane_support_isClosed (s : Finset E) : IsClosed (nativeStageBrane s).support := by
  have : CompactSpace (nativeStageBrane s).carrier :=
    inferInstanceAs (CompactSpace (NativeStageCarrier s))
  exact isClosed_support_of_compactCarrier _
    (nativeStageParam_isLagrangianEmbedding s).isEmbedding.continuous

/-- **Retained cylindrical compact ends** (any compact datum with the vertex brane and the trace end brane
`i`: the physical ends `originalHeightData … i` and the selected members `Q.data p i`): compact regime,
from the retained endpoint certificate through the published `nondegeneratePair_chordFlow`. -/
theorem cylindricalCompactEnd_endpointRegime {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (edge : E)
    (A : StripData (sphereProductForm (Dart E))) (i : Finset E × Bool)
    (hEnd : NondegenerateChordEndpoints (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
      (I₁ := nativeStageModel i.1) A (vertexBraneParam G φ)
      (nativeTraceEndStageParam hR hsmall edge i)) :
    EndpointRegime (sphereProductForm_isSymplectic (Dart E)) A
      (graphBranes G φ JainFirst.Floer.V2.Label.vertex) (nativeTraceEndStageBrane hR hsmall edge i) :=
  Or.inr ⟨inferInstance,
    nondegeneratePair_chordFlow A (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
      (graphBranes G φ JainFirst.Floer.V2.Label.vertex).embedding
      (nativeTraceEndStageBrane hR hsmall edge i).embedding
      (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex)
      (nativeTraceEndStageParam_isLagrangianEmbedding hR hsmall edge i)
      (JainFirst.Unconditional.OrdinaryStage.vertexStage_complementary_dimensions G φ i.1).symm hEnd⟩

/-- The trace end branes have closed support. -/
theorem traceEndBrane_support_isClosed {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (edge : E)
    (i : Finset E × Bool) : IsClosed (nativeTraceEndStageBrane hR hsmall edge i).support := by
  have : CompactSpace (nativeTraceEndStageBrane hR hsmall edge i).carrier :=
    inferInstanceAs (CompactSpace (NativeStageCarrier i.1))
  exact isClosed_support_of_compactCarrier _
    (nativeTraceEndStageParam_isLagrangianEmbedding hR hsmall edge i).isEmbedding.continuous

end Ordinary

section CylindricalEdge

open JainFirst.Pairwise JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- **Noncompact outgoing edge-first ends**: every zero-Hamiltonian datum `A` on the edge-first
cylindrical ambient (the seed `actualSharedData … s`, via `actualSharedData_hamiltonian`, and every
selected member `retainedData hQ W p s b`, via `retainedData_hamiltonian_zero`) with the outgoing lower
brane and `upperBrane s`, every stage `s`: zero-Hamiltonian regime, from the retained endpoint
certificate through `retained_outgoing_tangent_isCompl` (transversality of the two branes). -/
theorem cylindricalEdgeOutgoing_endpointRegime (W : NativeCylindricalTestWindow hR)
    (a_cyl : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := nativeVertexModel V) (I₁ := nativeStageModel i.1)
        (originalHeightData hRef upper hUpper a_cyl i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (A : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)))
    (hH : ∀ t x, A.hamiltonian (t, x) = 0) (s : Finset E) :
    EndpointRegime (SmoothTwoForm.IsSymplectic.prod
        GraphTrace.cylindricalTraceAmbientForm_isSymplectic
        (sphereProductForm_isSymplectic (RemainingDart edge)))
      A
      (lowerBrane G φ edge (originalHeightData hRef upper hUpper a_cyl (∅, false))
        (contDiff_cylindricalTestProfile W.H (W.C + 1)))
      (upperBrane edge hR s) := by
  let hA := SmoothTwoForm.IsSymplectic.prod
    GraphTrace.cylindricalTraceAmbientForm_isSymplectic
    (sphereProductForm_isSymplectic (RemainingDart edge))
  let L₀ := lowerBrane G φ edge (originalHeightData hRef upper hUpper a_cyl (∅, false))
    (contDiff_cylindricalTestProfile W.H (W.C + 1))
  refine Or.inl ⟨hH, ?_⟩
  refine nondegeneratePair_zero _ hA.isNondegenerate L₀.embedding
    (upperBrane edge hR s).embedding
    (lowerBrane_isLagrangian G φ edge _ (contDiff_cylindricalTestProfile W.H (W.C + 1)))
    (upperBrane_isLagrangian edge hR s)
    hH ?_
  intro p q hpq
  have hcomp := retained_outgoing_tangent_isCompl G φ edge hR W hRef upper hUpper a_cyl
    hEnd s p q hpq
  change IsCompl (mfderiv L₀.model _ L₀.embedding p).range
    ((mfderiv (upperBrane edge hR s).model _ (upperBrane edge hR s).embedding q).range.map
      LinearMap.id)
  rw [Submodule.map_id]
  dsimp only [L₀, lowerBrane, upperBrane]
  exact hcomp

/-- **Noncompact incoming edge-first ends**: every zero-Hamiltonian datum `A` on the edge-first
ambient with the incoming lower brane and `upperBrane s`, proper stages `edge ∉ s`: zero-Hamiltonian
regime, through `retained_incoming_tangent_isCompl`. -/
theorem cylindricalEdgeIncoming_endpointRegime (W : NativeCylindricalTestWindow hR)
    (a_cyl : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := nativeVertexModel V) (I₁ := nativeStageModel i.1)
        (originalHeightData hRef upper hUpper a_cyl i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (A : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)))
    (hH : ∀ t x, A.hamiltonian (t, x) = 0) (s : Finset E) (he : edge ∉ s) :
    EndpointRegime (SmoothTwoForm.IsSymplectic.prod
        GraphTrace.cylindricalTraceAmbientForm_isSymplectic
        (sphereProductForm_isSymplectic (RemainingDart edge)))
      A
      (lowerBrane G φ edge (originalHeightData hRef upper hUpper a_cyl (∅, false))
        (contDiff_cylindricalTestProfile W.H (-W.C - 2)))
      (upperBrane edge hR s) := by
  let hA := SmoothTwoForm.IsSymplectic.prod
    GraphTrace.cylindricalTraceAmbientForm_isSymplectic
    (sphereProductForm_isSymplectic (RemainingDart edge))
  let L₀ := lowerBrane G φ edge (originalHeightData hRef upper hUpper a_cyl (∅, false))
    (contDiff_cylindricalTestProfile W.H (-W.C - 2))
  refine Or.inl ⟨hH, ?_⟩
  refine nondegeneratePair_zero _ hA.isNondegenerate L₀.embedding
    (upperBrane edge hR s).embedding
    (lowerBrane_isLagrangian G φ edge _ (contDiff_cylindricalTestProfile W.H (-W.C - 2)))
    (upperBrane_isLagrangian edge hR s)
    hH ?_
  intro p q hpq
  have hcomp := retained_incoming_tangent_isCompl G φ edge hR W hRef upper hUpper a_cyl
    hEnd s he p q hpq
  change IsCompl (mfderiv L₀.model _ L₀.embedding p).range
    ((mfderiv (upperBrane edge hR s).model _ (upperBrane edge hR s).embedding q).range.map
      LinearMap.id)
  rw [Submodule.map_id]
  dsimp only [L₀, lowerBrane, upperBrane]
  exact hcomp

/-- The noncompact lower graph branes have closed support (proper embedding). -/
theorem cylindricalLowerBrane_support_isClosed (P : StripData (sphereProductForm (Dart E)))
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile) :
    IsClosed (lowerBrane G φ edge P hprofile).support :=
  isClosed_support_of_isProperMap _ (lowerBrane_isProperMap G φ edge P hprofile)

/-- The noncompact upper trace branes have closed support (proper embedding). -/
theorem cylindricalUpperBrane_support_isClosed (s : Finset E) :
    IsClosed (upperBrane edge hR s).support :=
  isClosed_support_of_isProperMap _ (upperBrane_isProperMap edge hR s)

end CylindricalEdge

end JainFirst.Unconditional.ContinuationChordEnds
