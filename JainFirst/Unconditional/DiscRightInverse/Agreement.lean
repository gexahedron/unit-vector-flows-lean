module

public import JainFirst.Unconditional.DiscRightInverse.Nodal

/-!
# The matching condition is the physical node condition (lane `disc_right_inverse`, D3)

The two evaluations of a `NodalFaceInverse` are read in the same brane chart at the same base point
`disc.evaluation.centre` (over the endpoint of the chord on the side). On smooth variations both
read the physical tangent vector of the variation at the node:

* disc: `DiscFaceChart.discEvaluation_reading_face` (`Disc.lean`), the vector
  `(disc.marked.frame 0 1)⁻¹ (ξ 1)` at the mark `1`;
* strip: `lowerNodeEvaluation_smooth`, `upperNodeEvaluation_smooth` (Agent S), the vector
  `(C.chart.frame 0 (s₀, side))⁻¹ (η (s₀, side))` at the node.

`NodalFaceInverse.discEvaluation_eq_nodeEvaluation_iff`: since the tangent map of the brane
embedding is injective (the brane is a Lagrangian immersion), the matching condition
`ev_disc ξ = ev_node η` of the matched operator holds exactly when these two physical tangent
vectors agree (read in the common model `Dart E → ℝ²` by the identity casts
`tangentSpaceCastModel`). So the matched source is the classical space of pairs of variations that
agree at the node.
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

local instance agreementSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

local instance agreementStripExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))

omit [DecidableEq V] in
/-- The tangent map of the brane of a face is injective. -/
theorem faceBrane_mfderiv_injective (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (s : Finset E) (upper : Bool) (y : (faceBrane G φ s upper).carrier) :
    Injective (mfderiv (faceBrane G φ s upper).model Iₛ (faceBrane G φ s upper).embedding y) := by
  cases upper
  · exact (vertexBrane_valid G φ).2.1.isImmersion.mfderiv_injective (by simp) y
  · exact (nativeStageBrane_valid s).2.1.isImmersion.mfderiv_injective (by simp) y

omit [DecidableEq V] in
/-- **The matching condition is agreement of the physical tangent vectors at the node.** For a
smooth disc variation `ξ` (weighted jet `v` in the marked slice) and a smooth strip variation `η`
(weighted jet `x`), `ev_disc v = ev_node x` iff the tangent vector `(frame_disc 0 1)⁻¹ (ξ 1)` of the
disc variation at the mark equals the tangent vector `(frame_strip 0 node)⁻¹ (η node)` of the strip
variation at the node `(s₀, sideTime upper)`. -/
theorem NodalFaceInverse.discEvaluation_eq_nodeEvaluation_iff
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    {s : Finset E} {hs : s ≠ ∅} {z : mixedStageChord G (P.data s) s} {upper : Bool}
    {a : OrdinaryFaceFibre G φ P s z upper} {s₀ : ℝ}
    (N : NodalFaceInverse G φ P hw hs z upper a s₀)
    (v : N.disc.source) (ξ : ℂ → Fibre) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedDisc)
    (hv : (v.val.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[surfaceMeasure compactDiscNorm Floer.openDisc]
      surfaceJet compactDiscNorm Floer.closedDisc ξ)
    (x : StripW1p δ (faceStripSection G φ P hw hs z).planes 4) (η : ℝ × ℝ → Fibre)
    (hη : ContDiffOn ℝ ∞ η Floer.closedStrip)
    (hx : (x.val : ℝ × ℝ → Fibre × Fibre × Fibre) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ η) :
    N.disc.discEvaluation v = N.nodeEvaluation x ↔
      tangentSpaceCastModel Iₛ (N.disc.marked.map 0 1) ((N.disc.marked.frame 0 1).symm (ξ 1)) =
        tangentSpaceCastModel Iₛ
          (stripMap ((faceStripSection G φ P hw hs z).chart.map 0) (s₀, sideTime upper))
          (((faceStripSection G φ P hw hs z).chart.frame 0 (s₀, sideTime upper)).symm
            (η (s₀, sideTime upper))) := by
  have hinj := faceBrane_mfderiv_injective G φ s upper N.disc.evaluation.centre
  have hD := N.disc.discEvaluation_reading_face G φ v ξ hξ hv
  have hy := N.disc.centre_embedding_face G φ
  cases upper
  · have hS := lowerNodeEvaluation_smooth G φ P hw hs z s₀ hy η x hη hx
    have e1 : tangentSpaceCastModel Iₛ (N.disc.marked.map 0 1)
        ((N.disc.marked.frame 0 1).symm (ξ 1)) =
        (mfderiv (faceBrane G φ s false).model Iₛ (faceBrane G φ s false).embedding
          N.disc.evaluation.centre (N.disc.discEvaluation v) : Fibre) := hD.symm
    have e2 : tangentSpaceCastModel Iₛ
        (stripMap ((faceStripSection G φ P hw hs z).chart.map 0) (s₀, sideTime false))
        (((faceStripSection G φ P hw hs z).chart.frame 0 (s₀, sideTime false)).symm
          (η (s₀, sideTime false))) =
        (mfderiv (faceBrane G φ s false).model Iₛ (faceBrane G φ s false).embedding
          N.disc.evaluation.centre (N.nodeEvaluation x) : Fibre) := hS.symm
    constructor
    · intro h
      exact e1.trans ((congrArg (mfderiv (faceBrane G φ s false).model Iₛ
        (faceBrane G φ s false).embedding N.disc.evaluation.centre) h).trans e2.symm)
    · intro h
      exact hinj (e1.symm.trans (h.trans e2))
  · have hS := upperNodeEvaluation_smooth G φ P hw hs z s₀ hy η x hη hx
    have e1 : tangentSpaceCastModel Iₛ (N.disc.marked.map 0 1)
        ((N.disc.marked.frame 0 1).symm (ξ 1)) =
        (mfderiv (faceBrane G φ s true).model Iₛ (faceBrane G φ s true).embedding
          N.disc.evaluation.centre (N.disc.discEvaluation v) : Fibre) := hD.symm
    have e2 : tangentSpaceCastModel Iₛ
        (stripMap ((faceStripSection G φ P hw hs z).chart.map 0) (s₀, sideTime true))
        (((faceStripSection G φ P hw hs z).chart.frame 0 (s₀, sideTime true)).symm
          (η (s₀, sideTime true))) =
        (mfderiv (faceBrane G φ s true).model Iₛ (faceBrane G φ s true).embedding
          N.disc.evaluation.centre (N.nodeEvaluation x) : Fibre) := hS.symm
    constructor
    · intro h
      exact e1.trans ((congrArg (mfderiv (faceBrane G φ s true).model Iₛ
        (faceBrane G φ s true).embedding N.disc.evaluation.centre) h).trans e2.symm)
    · intro h
      exact hinj (e1.symm.trans (h.trans e2))

end JainFirst.Unconditional.DiscRightInverse
