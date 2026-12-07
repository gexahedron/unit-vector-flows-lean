module

public import JainFirst.Unconditional.DiscRightInverse.DiscChart
public import JainFirst.Unconditional.DiscRightInverse.DiscReading
public import JainFirst.Unconditional.DiscRightInverse.Brane
public import JainFirst.Floer.GraphVertexDiscEndpointCoverage
public import JainFirst.Floer.GraphStageDiscEndpointCoverage
public import JainFirst.Floer.GraphDiscEndpointAttachment
public import JainFirst.Native.NativeDiscFacePreglueOrdinary

/-!
# The disc side of every ordinary disc face (lane `disc_right_inverse`, part D2)

For the graph fibres the published intrinsic endpoint sections give, for every fibre element, the
data packaged in `DiscFaceChart` (`DiscChart.lean`), read in the brane of the side:

* `nonempty_discFaceChart_vertex`: lower side, brane `graphBranes G φ Floer.V2.Label.vertex`, from
  `exists_graphVertexNativeFibreEndpointSection_intrinsic`;
* `nonempty_discFaceChart_stage`: upper side, brane `nativeStageBrane s`, from
  `exists_graphStageNativeFibreEndpointSection_intrinsic` (every stage `s`);
* `nonempty_discFaceChart_face`: every face of every stage of every member, both sides, in the brane
  `faceBrane G φ s upper` (the face fibres `OrdinaryFaceFibre` are literally these fibres);
* `nonempty_discFaceInverse_face`: the same with the right inverse `Q_disc` and the lift `K`.

The exponent is any `q : ℝ≥0` with `2 < q` (the published hypothesis); the nodal assembly uses
`q = 4`, the exponent of the strip side.

`DiscFaceChart.toDiscEndpointChart`: the packaged chart satisfies the published per-disc endpoint
predicate `DiscEndpointChart` for the same representative (through
`graphDiscEndpointChart_of_retainedSection`), so the fields are those of the published contract.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.NativeDiscFacePreglue
open JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance discSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

section Generic

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {brane : BraneData I M} {J : SmoothAlmostComplexStructure I M}
  {L : Set M} {μL : DiscClass L → ℤ} {p₀ : L} {a : MaslovTwoEvaluationFiber J μL p₀}
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- The packaged chart satisfies the published endpoint predicate `DiscEndpointChart` for its own
representative. -/
theorem DiscFaceChart.toDiscEndpointChart (c : DiscFaceChart brane J a q) :
    DiscEndpointChart brane J c.disc p₀ q :=
  graphDiscEndpointChart_of_retainedSection brane c.marked c.geometry c.evaluation p₀
    c.disc_value_mark

end Generic

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "J₀" => potentialProductStructure (Dart E)

/-- (D2, lower side) Every vertex-fibre element has a packaged chart in the vertex brane. -/
theorem nonempty_discFaceChart_vertex {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)
    (p₀ : G.vertexConstraint)
    (a : MaslovTwoEvaluationFiber J₀ (mixedStageDiscMaslov G φ none) p₀) :
    Nonempty (DiscFaceChart (graphBranes G φ Floer.V2.Label.vertex) J₀ a (q : ℝ≥0∞)) := by
  obtain ⟨u, hu, hm, planes, d, ⟨e⟩, hg⟩ :=
    exists_graphVertexNativeFibreEndpointSection_intrinsic G φ hq p₀ a
  exact ⟨⟨u, hu, hm, planes, d, e, hg⟩⟩

omit [DecidableEq V] in
/-- (D2, upper side) Every stage-fibre element has a packaged chart in the stage brane. -/
theorem nonempty_discFaceChart_stage {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)
    (s : Finset E) (p₀ : edgeStage s)
    (a : MaslovTwoEvaluationFiber J₀ (mixedStageDiscMaslov G φ (some s)) p₀) :
    Nonempty (DiscFaceChart (nativeStageBrane s) J₀ a (q : ℝ≥0∞)) := by
  obtain ⟨u, hu, hm, planes, d, ⟨e⟩, hg⟩ :=
    exists_graphStageNativeFibreEndpointSection_intrinsic G φ hq s p₀ a
  exact ⟨⟨u, hu, hm, planes, d, e, hg⟩⟩

variable {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}

/-- (D2) Every disc face of every stage of every member, on both sides, has a packaged chart in the
brane of its side. -/
theorem nonempty_discFaceChart_face (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (z : mixedStageChord G (P.data s) s) (upper : Bool) (a : OrdinaryFaceFibre G φ P s z upper)
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) :
    Nonempty (DiscFaceChart (faceBrane G φ s upper) J₀ a (q : ℝ≥0∞)) := by
  cases upper
  · exact nonempty_discFaceChart_vertex G φ hq ⟨z.val chordStart, z.property.1⟩ a
  · exact nonempty_discFaceChart_stage G φ hq s ⟨z.val chordFinish, z.property.2.1⟩ a

/-- (D2) The same with the disc right inverse `Q_disc` and the evaluation lift `K` on the chart. -/
theorem nonempty_discFaceInverse_face (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (z : mixedStageChord G (P.data s) s) (upper : Bool) (a : OrdinaryFaceFibre G φ P s z upper)
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) :
    Nonempty (DiscFaceInverse (faceBrane G φ s upper) J₀ a (q : ℝ≥0∞)) := by
  obtain ⟨c⟩ := nonempty_discFaceChart_face G φ P s z upper a hq
  obtain ⟨d, -⟩ := c.exists_inverse
  exact ⟨d⟩

omit [DecidableEq V] in
/-- The base point of the chart lies over the endpoint of the chord on the side. -/
theorem DiscFaceChart.centre_embedding_face {P : OrdinaryStageFamily G φ axes F aL} {s : Finset E}
    {z : mixedStageChord G (P.data s) s} {upper : Bool} {a : OrdinaryFaceFibre G φ P s z upper}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (c : DiscFaceChart (faceBrane G φ s upper) J₀ a q) :
    (faceBrane G φ s upper).embedding c.evaluation.centre = z.val (sideEndpoint upper) :=
  c.centre_embedding

omit [DecidableEq V] in
/-- The carrier of a face brane is a smooth manifold. -/
theorem faceBrane_isManifold (s : Finset E) (upper : Bool) :
    IsManifold (faceBrane G φ s upper).model 1 (faceBrane G φ s upper).carrier := by
  cases upper
  · change IsManifold (graphBranes G φ Floer.V2.Label.vertex).model 1
      (graphBranes G φ Floer.V2.Label.vertex).carrier
    have := (JainFirst.Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex).1
    exact IsManifold.of_le (n := ∞) (by norm_cast)
  · change IsManifold (nativeStageBrane s).model 1 (nativeStageBrane s).carrier
    have := (nativeStageBrane_valid s).1
    exact IsManifold.of_le (n := ∞) (by norm_cast)

omit [DecidableEq V] in
/-- The embedding of a face brane is differentiable. -/
theorem faceBrane_mdifferentiableAt (s : Finset E) (upper : Bool)
    (y : (faceBrane G φ s upper).carrier) :
    MDifferentiableAt (faceBrane G φ s upper).model (sphereProductModel (Dart E))
      (faceBrane G φ s upper).embedding y := by
  cases upper
  · exact ((graphBranes_embedded G φ Floer.V2.Label.vertex).1.mdifferentiableAt
      (by norm_cast))
  · exact (contMDiff_nativeStageParam s).mdifferentiableAt (by norm_cast)

omit [DecidableEq V] in
/-- **The disc evaluation of a face reads the tangent vector of the variation at the mark**, in the
brane of the side, at the base point `evaluation.centre` over the endpoint of the chord. -/
theorem DiscFaceChart.discEvaluation_reading_face {P : OrdinaryStageFamily G φ axes F aL}
    {s : Finset E} {z : mixedStageChord G (P.data s) s} {upper : Bool}
    {a : OrdinaryFaceFibre G φ P s z upper} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (c : DiscFaceChart (faceBrane G φ s upper) J₀ a q) (v : c.source)
    (ξ : ℂ → (Dart E → EuclideanSpace ℝ (Fin 2))) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedDisc)
    (hv : (v.val.val : ℂ → _ × _ × _) =ᵐ[surfaceMeasure compactDiscNorm Floer.openDisc]
      surfaceJet compactDiscNorm Floer.closedDisc ξ) :
    mfderiv (faceBrane G φ s upper).model (sphereProductModel (Dart E))
        (faceBrane G φ s upper).embedding c.evaluation.centre (c.discEvaluation v) =
      (c.marked.frame 0 1).symm (ξ 1) :=
  c.discEvaluation_reading (faceBrane_isManifold G φ s upper)
    (faceBrane_mdifferentiableAt G φ s upper _) v ξ hξ hv

end JainFirst.Unconditional.DiscRightInverse
