module

public import JainFirst.Unconditional.DiscAlignedPreglue.NodeBounds
public import JainFirst.Unconditional.DiscAlignedPreglue.Selection

/-!
# Uniform nodal inverses before the attaching nodes are chosen

The disc inverse and evaluation lift can be fixed on the retained analytic chart before the
attaching point varies.  The actual completed stationary section has a uniformly bounded
physical node evaluation (`NodeBounds.lean`).  The explicit nodal matching formula therefore
has one bound for ALL real attaching nodes.  Taking a finite maximum gives one bound for the
complete original proper-stage face carrier before any node assignment.

This is the actual nodal limit operator on its matching kernel, in the original fixed norms.
It does not assert an inverse for an inserted preglue operator or the scale-dependent splice
estimates.  The original chart, full chords, branes, positive strip weight and disc class are
preserved throughout.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.Unconditional

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise NativeDiscFacePreglue
open OrdinaryStage SelectedWeight DiscRightInverse DiscResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance uniformNodalSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

local instance uniformNodalExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Abstract

variable {X Y X' Y' T ι : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Fix both component inverses and the disc evaluation lift.  A uniform bound on the other
physical evaluation then gives a uniform bound on the actual matched inverse for every
parameter, while keeping all three chosen component maps unchanged. -/
theorem DiscRightInverse.exists_uniform_nodalInverseData
    (D : X →L[ℝ] Y) (D' : X' →L[ℝ] Y') (ev : X →L[ℝ] T)
    (ev' : ι → X' →L[ℝ] T)
    (Q : Y →L[ℝ] X) (hQ : D.comp Q = ContinuousLinearMap.id ℝ Y)
    (Q' : Y' →L[ℝ] X') (hQ' : D'.comp Q' = ContinuousLinearMap.id ℝ Y')
    (K : T →L[ℝ] D.ker)
    (hK : (ev.domRestrict D.ker).comp K = ContinuousLinearMap.id ℝ T)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ t, ‖ev' t‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t,
      ∃ N : NodalInverseData D D' ev (ev' t),
        N.discInverse = Q ∧ N.stripInverse = Q' ∧ N.lift = K ∧ N.bound ≤ C := by
  let C := (1 + ‖K‖ * (‖ev‖ + B)) * max ‖Q‖ ‖Q'‖
  refine ⟨C, by dsimp [C]; positivity, fun t ↦ ?_⟩
  obtain ⟨N, hNQ, hNQ', hNK⟩ :=
    exists_nodalInverseData_of D D' ev (ev' t) Q hQ Q' hQ' K hK
  refine ⟨N, hNQ, hNQ', hNK, ?_⟩
  change (1 + ‖N.lift‖ * (‖ev‖ + ‖ev' t‖)) *
    max ‖N.discInverse‖ ‖N.stripInverse‖ ≤ C
  rw [hNK, hNQ, hNQ']
  dsimp [C]
  apply mul_le_mul_of_nonneg_right _ ((norm_nonneg Q).trans (le_max_left _ _))
  apply add_le_add_left _ 1
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg K)
  exact add_le_add_left (hbound t) ‖ev‖

end Abstract

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}

local notation "J₀" => potentialProductStructure (Dart E)
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))

/-- On every fixed original proper-stage chart, construct actual nodal inverses with one bound
chosen before ALL real attaching nodes.  The component inverses and disc evaluation lift are
chosen from the published regularity once, and the physical node bound is derived from the
retained completed section; none of those inputs is assumed separately. -/
theorem DiscRightInverse.DiscFaceChart.exists_nodalFaceInverse_uniform_node
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    (z : mixedStageChord G (P.data s) s) (upper : Bool)
    (a : OrdinaryFaceFibre G φ P s z upper)
    (c : DiscFaceChart (faceBrane G φ s upper) J₀ a discExponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ node : ℝ,
      ∃ N : NodalFaceInverse G φ P hw hs z upper a node,
        N.disc = c ∧ N.nodal.bound ≤ C ∧ N.inverseNorm ≤ C := by
  obtain ⟨Q, hQ⟩ := exists_rightInverse_of_surjective_isFredholm c.operator
    c.operator_isFredholm c.operator_surjective
  obtain ⟨K, hK⟩ := exists_kernel_lift c.operator c.discEvaluation
    c.discEvaluation_kernel_onto
  obtain ⟨B, hB, hbound⟩ :=
    exists_faceNodeEvaluation_uniform_bound G φ P hw hs z upper c.evaluation.centre
  obtain ⟨C, hC, hdata⟩ := exists_uniform_nodalInverseData c.operator
    (faceStripSection G φ P hw hs z).linearization c.discEvaluation
    (fun node ↦ faceNodeEvaluation G φ P hw hs z node upper c.evaluation.centre)
    Q hQ (stripInverse G φ P hw hs z) (stripInverse_spec G φ P hw hs z).1 K hK hB hbound
  refine ⟨C, hC, fun node ↦ ?_⟩
  obtain ⟨N, _, _, _, hN⟩ := hdata node
  exact ⟨⟨c, N⟩, rfl, hN, N.inverseNorm_le_bound.trans hN⟩

namespace DiscAlignedPreglue

/-- One bound, fixed BEFORE any node assignment, works for the complete original finite
proper-stage carrier.  Every nodal inverse uses the same initially selected analytic chart and
the physical preglue is exactly `selectedPreglue` at every node and scale. -/
theorem exists_selectedNodalInverse_uniform_node
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ node : OrdinaryFaceCarrier P s → ℝ,
      ∃ data : ∀ face : OrdinaryFaceCarrier P s,
        NodalFaceInverse G φ P hw hs face.1 face.2.1 face.2.2 (node face),
      ∀ face,
        (data face).disc = selectedChart G φ P s face ∧
        (data face).nodal.bound ≤ C ∧ (data face).inverseNorm ≤ C ∧
        ∀ (r ε : ℝ) (hε : 0 < ε),
          (data face).disc.alignedPreglue hω r hε =
            selectedPreglue G φ P s face r hε := by
  have := finite_ordinaryFaceCarrier (P := P) s
  have hex := fun face : OrdinaryFaceCarrier P s ↦
    DiscFaceChart.exists_nodalFaceInverse_uniform_node G φ P hw hs face.1 face.2.1 face.2.2
      (selectedChart G φ P s face)
  choose bound hboundNonneg hbound using hex
  obtain ⟨M, hM⟩ := (Set.finite_range bound).bddAbove
  refine ⟨max M 0, le_max_right M 0, fun node ↦ ?_⟩
  have hdata := fun face : OrdinaryFaceCarrier P s ↦ hbound face (node face)
  choose data hchart hnorm hnorm' using hdata
  refine ⟨data, fun face ↦ ?_⟩
  have hb : bound face ≤ max M 0 := (hM ⟨face, rfl⟩).trans (le_max_left M 0)
  refine ⟨hchart face, (hnorm face).trans hb, (hnorm' face).trans hb, ?_⟩
  intro r ε hε
  change (data face).disc.alignedPreglue hω r hε =
    (selectedChart G φ P s face).alignedPreglue hω r hε
  rw [hchart face]

end DiscAlignedPreglue

end JainFirst.Unconditional
