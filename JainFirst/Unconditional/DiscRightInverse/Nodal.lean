module

public import JainFirst.Unconditional.DiscRightInverse.Disc
public import JainFirst.Unconditional.DiscRightInverse.NodeEvaluation
public import JainFirst.Unconditional.DiscRightInverse.NodalData

/-!
# The nodal inverse of every disc face (lane `disc_right_inverse`, part D3)

Action `uniform-right-inverse`, first half: the classical inverse of the limit operator. A disc face
of a member `P` with `StageWeight G φ P δ` at a stage `s ≠ ∅` is a chord `z` of `P.data s`, a side
`upper` and an element `a` of the Maslov-two evaluation fibre at the endpoint of `z` on that side.
Its node is the boundary point `(s₀, 0)` (lower side) or `(s₀, 1)` (upper side) of the stationary
strip `chordStationaryStrip (P.data s) z`.

`NodalFaceInverse P hw hs z upper a s₀` is ONE bundle carrying

* `disc`: the chosen disc chart of `a` (`DiscFaceChart`, exponent `4`: the representative marked
  at `1`, planes, the retained marked section, the intrinsic evaluation in the brane
  `faceBrane G φ s upper`, the physical endpoint clauses); its operator `D_disc = disc.operator`
  and its evaluation `ev_disc = disc.discEvaluation`;
* `nodal : NodalInverseData D_disc D_strip ev_disc ev_node` (`NodalData.lean`): the disc right
  inverse `Q_disc`, the strip right inverse `Q_strip`, the lift `K` of `ev_disc` into `ker D_disc`,
  their equations, and the matched right inverse `R` of the ACTUAL node-matched operator
  `(D_disc ⊕ D_strip)` restricted to `{(ξ, η) : ev_disc ξ = ev_node η}` with the bound
  `‖R‖ ≤ (1 + ‖K‖ (‖ev_disc‖ + ‖ev_node‖)) max ‖Q_disc‖ ‖Q_strip‖`.

Here `D_strip = (selectedSection G φ P hw hs (chordStationaryStrip (P.data s) z)).linearization`
literally, and `ev_node = faceNodeEvaluation … s₀ upper disc.evaluation.centre` is the strip
evaluation of Agent S at the node of the same side (`lowerNodeEvaluation` / `upperNodeEvaluation`),
read in the SAME brane chart at the SAME base point as `ev_disc`, with values in the SAME space
`(faceBrane G φ s upper).modelSpace`. Nothing is supplied: the disc chart comes from the published
endpoint sections, `Q_disc` and `K` from their Fredholm property and kernel-evaluation
surjectivity, `Q_strip` from `stationaryRetainedLinearizationInvertible` (Agent S's
`stripInverse`), `R` from `nodalPair_rightInverse_norm`.

`nonempty_nodalFaceInverse`: the bundle exists for every face of every proper stage of every member
and every node.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.NativeDiscFacePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Native.Gluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance nodalSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

local instance nodalStripExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The exponent of the disc side (that of the strip side). -/
abbrev discExponent : ℝ≥0∞ := ((4 : ℝ≥0) : ℝ≥0∞)

instance discExponent_fact : Fact (1 ≤ discExponent) := ⟨by norm_num [discExponent]⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "J₀" => potentialProductStructure (Dart E)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "μD" => surfaceMeasure compactDiscNorm Floer.openDisc

variable {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}

/-- The retained section of the stationary strip of a face. -/
abbrev faceStripSection (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s) :
    CompletedPhysicalSection G φ axes (chordStationaryStrip (P.data s) z) δ :=
  selectedSection G φ P hw hs (chordStationaryStrip (P.data s) z)

/-- **The node evaluation of the side `upper`** (Agent S): `lowerNodeEvaluation` at `(s₀, 0)` in the
vertex brane, `upperNodeEvaluation` at `(s₀, 1)` in the stage brane, read in the brane chart at the
base point `y`. -/
def faceNodeEvaluation (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s)
    (s₀ : ℝ) : (upper : Bool) → (y : (faceBrane G φ s upper).carrier) →
      StripW1p δ (faceStripSection G φ P hw hs z).planes 4 →L[ℝ] (faceBrane G φ s upper).modelSpace
  | false, y => lowerNodeEvaluation G φ P hw hs z s₀ y
  | true, y => upperNodeEvaluation G φ P hw hs z s₀ y

/-- **The nodal inverse of a disc face**: ONE bundle of the chosen disc chart of `a` and the nodal
inverse data (`Q_disc`, `Q_strip`, `K`, `R` with their equations and the bound) of the ACTUAL
operators: `D_disc = disc.operator`, `D_strip` the retained linearization of the stationary strip,
`ev_disc = disc.discEvaluation`, and `ev_node` the node evaluation of the side at `s₀`, read in the
brane chart at the base point `disc.evaluation.centre` of the same chart. -/
structure NodalFaceInverse (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s)
    (upper : Bool) (a : OrdinaryFaceFibre G φ P s z upper) (s₀ : ℝ) where
  /-- The chosen disc chart of `a`. -/
  disc : DiscFaceChart (faceBrane G φ s upper) J₀ a discExponent
  /-- `Q_disc`, `Q_strip`, `K`, `R` for the actual operators and evaluations. -/
  nodal : NodalInverseData disc.operator (faceStripSection G φ P hw hs z).linearization
    disc.discEvaluation (faceNodeEvaluation G φ P hw hs z s₀ upper disc.evaluation.centre)

namespace NodalFaceInverse

variable {G φ} {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
  {s : Finset E} {hs : s ≠ ∅} {z : mixedStageChord G (P.data s) s} {upper : Bool}
  {a : OrdinaryFaceFibre G φ P s z upper} {s₀ : ℝ}
  (N : NodalFaceInverse G φ P hw hs z upper a s₀)

/-- `ev_node`, at the base point of the chosen disc chart. -/
abbrev nodeEvaluation := faceNodeEvaluation G φ P hw hs z s₀ upper N.disc.evaluation.centre

/-- `R`. -/
abbrev inverse := N.nodal.inverse

/-- The norm of `R`. -/
abbrev inverseNorm : ℝ := N.nodal.inverseNorm

/-- The actual node-matched operator `(D_disc ⊕ D_strip)` on `{ev_disc ξ = ev_node η}`. -/
abbrev matchedOperator :=
  (N.disc.operator.prodMap (faceStripSection G φ P hw hs z).linearization).domRestrict
    (nodeDifference N.disc.discEvaluation N.nodeEvaluation).ker

theorem matchedOperator_comp_inverse :
    N.matchedOperator.comp N.inverse =
      ContinuousLinearMap.id ℝ (Lp Fibre discExponent μD × StripLp (E := Fibre) 4) :=
  N.nodal.inverse_spec

/-- The matched operator is onto. -/
theorem matchedOperator_surjective : Surjective N.matchedOperator :=
  N.nodal.matched_surjective

/-- The bound of `nodalPair_rightInverse_norm`. -/
theorem inverseNorm_le :
    N.inverseNorm ≤ (1 + ‖N.nodal.lift‖ * (‖N.disc.discEvaluation‖ + ‖N.nodeEvaluation‖)) *
      max ‖N.nodal.discInverse‖ ‖N.nodal.stripInverse‖ :=
  N.nodal.inverse_norm

/-- The base point of both evaluations lies over the endpoint of the chord on the side. -/
theorem centre_embedding :
    (faceBrane G φ s upper).embedding N.disc.evaluation.centre = z.val (sideEndpoint upper) :=
  N.disc.centre_embedding

end NodalFaceInverse

/-- The strip side: the retained linearization of the stationary strip has a right inverse
(Agent S's `stripInverse`, from `stationaryRetainedLinearizationInvertible`). -/
theorem exists_faceStripInverse (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s) :
    ∃ Q : StripLp (E := Fibre) 4 →L[ℝ] StripW1p δ (faceStripSection G φ P hw hs z).planes 4,
      (faceStripSection G φ P hw hs z).linearization.comp Q =
        ContinuousLinearMap.id ℝ (StripLp (E := Fibre) 4) :=
  ⟨stripInverse G φ P hw hs z, (stripInverse_spec G φ P hw hs z).1⟩

/-- Every chosen disc chart of a face carries its nodal inverse (the chart is kept). -/
theorem DiscFaceChart.exists_nodalFaceInverse (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s)
    (upper : Bool) (a : OrdinaryFaceFibre G φ P s z upper) (s₀ : ℝ)
    (c : DiscFaceChart (faceBrane G φ s upper) J₀ a discExponent) :
    ∃ N : NodalFaceInverse G φ P hw hs z upper a s₀, N.disc = c := by
  obtain ⟨Q', hQ'⟩ := exists_faceStripInverse G φ P hw hs z
  obtain ⟨N, -⟩ := exists_nodalInverseData c.operator
    (faceStripSection G φ P hw hs z).linearization c.discEvaluation
    (faceNodeEvaluation G φ P hw hs z s₀ upper c.evaluation.centre)
    c.operator_isFredholm c.operator_surjective c.discEvaluation_kernel_onto Q' hQ'
  exact ⟨⟨c, N⟩, rfl⟩

/-- **(D3) Every disc face has its nodal inverse.** For every member `P`, weight `δ` with
`StageWeight`, stage `s ≠ ∅`, chord `z`, side `upper`, fibre element `a` and node `s₀`, the bundle
`NodalFaceInverse` exists: the chosen disc chart, `Q_disc`, `K`, `Q_strip`, and the right inverse of
the actual node-matched operator with the bound of `nodalPair_rightInverse_norm`. -/
theorem nonempty_nodalFaceInverse (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s)
    (upper : Bool) (a : OrdinaryFaceFibre G φ P s z upper) (s₀ : ℝ) :
    Nonempty (NodalFaceInverse G φ P hw hs z upper a s₀) := by
  obtain ⟨c⟩ := nonempty_discFaceChart_face G φ P s z upper a (q := 4) (by norm_num)
  obtain ⟨N, -⟩ := DiscFaceChart.exists_nodalFaceInverse G φ P hw hs z upper a s₀ c
  exact ⟨N⟩

end JainFirst.Unconditional.DiscRightInverse
