module

public import JainFirst.Unconditional.StageGluing.Frames.Retained

/-!
# Neck continuity of the retained frames: statements (B0)

The frame fields of the structure `RetainedFrames` (`PreglueFrameFamily`, `Frames/Interfaces.lean`)
carry no continuity in the neck length `R`. The explicit construction behind its existence proof
(`Transport.splicedPreglueFrames`, `Frames/Transport/Main.lean`) is continuous in `R`. This file
freezes, without proofs:

* `NeckContinuousFrames W`: for one retained family `W`, the literal preglue `W.frames.map R`, the
  spliced transport matrices, the two alignments and the true first jet of the straightened preglue
  core in the spliced transport depend continuously on `R ∈ [W.frames.start, ∞)`, the first two in
  the compact-open topology on the compactified square (uniformly in `s ∈ ℝ`), the jet uniformly on
  the closed strip;
* `ExistsNeckContinuousRetainedFrames G φ`: every broken pair carries a retained family with these
  clauses (proved from the explicit construction: `existsNeckContinuousRetainedFrames`, `Main.lean`;
  plan `research/agents/stage_gluing/neck_continuity/PLAN.md`). The retained family
  `retainedFrames G φ hw u v` (`Frames/Main.lean`) is chosen from it, and its neck continuity is
  `retainedFrames_neckContinuous`.

Every clause is about ambient quantities: positions in `Vec3`, matrices in `M₃` and their strip
derivatives. The trace planes of the restored chart, `(W.restored R _).nativeChart.planes`
(`mixedStageCompatibleCoreSpatialPlanes`), additionally read the model fibre through the manifold
chart of the unit sphere at the transport base point `U_R(½, ½)` (`StripProductTransport.tangentFromModel`);
that chart frame is `stereographic'` with a `Classical.choice` orthonormal basis
(`OrthonormalBasis.fromOrthogonalSpanSingleton`, `stdOrthonormalBasis`), and the base point moves
with `R`. Continuity in `R` of the planes in the model fibre is therefore not asked here and is not a
consequence of these clauses; the source identifications of the moving splice sources are stated
after a constant fibre isometry that replaces that chart frame (PLAN.md, section "Chart frame").
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames.NeckContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

section Family

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}

/-- The neck ray `[W.frames.start, ∞)` of a retained family, with the subspace topology of `ℝ`. -/
abbrev NeckRay (W : RetainedFrames G φ hw u v) : Type := Ici W.frames.start

/-- The geometric core of the literal preglue `W.frames.map R` (its original-construction
certificate read as a full physical preglue). -/
abbrev neckCore (W : RetainedFrames G φ hw u v) (R : NeckRay W) : MixedStageCompatibleCoreMap G s :=
  FullPhysicalPreglue.core G ((W.frames.construction R.val R.property).physical G φ P)

/-- The true first jet at `z` of the straightened literal preglue core in the spliced transport at
the neck length `R`: time, raw positions `U_R(z) ∈ Vec3` per dart, transport matrices
`T_R(z) ∈ M₃` per dart, and the within-derivatives of these on the closed strip in the directions
`(1, 0)` and `(0, 1)` (`mixedStageCompatibleCoreSpatialJetAt`). On the closed strip it is the jet
background of every restored coefficient section over this transport (`CoefficientSection.background_eq`). -/
abbrev neckJet (W : RetainedFrames G φ hw u v) (R : NeckRay W) (z : ℝ × ℝ) :
    RoundGraphSpatialJetFeatures E :=
  mixedStageCompatibleCoreSpatialJetAt G W.axes (neckCore W R) (W.frames.transport R.val R.property) z

/-- **B0: neck continuity of one retained family.** On the whole neck ray `R ∈ [W.frames.start, ∞)`
(subspace topology of `ℝ`):

* `map`: the literal preglue `W.frames.map R : C(Square, Pt)` is continuous in `R` for the
  compact-open topology; the square is compact, so this is uniform convergence on the compactified
  square, i.e. uniformly in `(s, t) ∈ ℝ × [0, 1]` including both ends;
* `matrix`: for every dart `d`, the spliced transport matrix
  `((W.frames.transport R _).coords d).matrix : C(Square, M₃)` is continuous in `R` (same topology);
* `leftAlign`, `rightAlign`: for every dart, the two constant alignments `W.frames.leftAlign R d`,
  `W.frames.rightAlign R d ∈ M₃` are continuous in `R`;
* `jet`: at every base neck `R₀`, the true first jets `neckJet W R` converge to `neckJet W R₀`
  uniformly on the whole closed strip `Floer.closedStrip` as `R → R₀` within the ray. This is
  the `C¹`-in-`(s, t)` clause: the first strip derivatives of the raw straightened preglue and of the
  transport matrices are sup-continuous in `R`.

These are the ambient continuity inputs of the projector profiles of the moving trace planes and
their `s`-derivatives (`projectionContinuousWeightedSourceGaugeFamily`, inputs `p`, `dp`) and of the
jet background of the restored equation. The projector profiles also need the continuity of
straightening (`continuous_straightened_family`, `Matrices.lean`) and the constant fibre isometry
replacing the chart frame at the moving base point (PLAN.md, section "Chart frame"). The clauses do not
give continuity of the literal chart planes, nor of the restored tubes, radii, coefficient sections,
offsets or regions. -/
structure NeckContinuousFrames (W : RetainedFrames G φ hw u v) : Prop where
  /-- The literal preglue is continuous in the neck length (compact-open topology). -/
  map : Continuous fun R : NeckRay W ↦ W.frames.map R.val
  /-- The spliced transport matrices are continuous in the neck length (compact-open topology). -/
  matrix : ∀ d : Dart E,
    Continuous fun R : NeckRay W ↦ ((W.frames.transport R.val R.property).coords d).matrix
  /-- The left alignments are continuous in the neck length. -/
  leftAlign : ∀ d : Dart E, Continuous fun R : NeckRay W ↦ W.frames.leftAlign R.val d
  /-- The right alignments are continuous in the neck length. -/
  rightAlign : ∀ d : Dart E, Continuous fun R : NeckRay W ↦ W.frames.rightAlign R.val d
  /-- The true first jets converge uniformly on the closed strip at every base neck. -/
  jet : ∀ R₀ : NeckRay W,
    TendstoUniformlyOn (fun R : NeckRay W ↦ neckJet W R) (neckJet W R₀) (𝓝 R₀) Floer.closedStrip

end Family

/-- **B0, existence statement.** For every member `P` of the class with its weight `δ`
(`StageWeight`), every stage `s` (the base stage included), every chord triple and every matching
broken pair `(u, v)` of `P(s)`, some retained uniformly framed family of the pair is neck-continuous.
Proved from the explicit spliced construction (`existsNeckContinuousRetainedFrames`, `Main.lean`);
`retainedFrames` (`Frames/Main.lean`) is chosen from it (`retainedFramesOf`, `Retained.lean`), and
`retainedFrames_neckContinuous` records its neck continuity. -/
def ExistsNeckContinuousRetainedFrames {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
    ∃ W : RetainedFrames G φ hw u v, NeckContinuousFrames W

end JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
