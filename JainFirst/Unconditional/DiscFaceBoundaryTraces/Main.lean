module

public import JainFirst.Unconditional.DiscFaceBoundaryTraces.Ordinary
public import JainFirst.Unconditional.DiscFaceBoundaryTraces.Trine

/-!
# Exact boundary traces of the retained disc-face sections

This is the original action `collar-coverage--disc-slice-boundary-traces`.
It supplies one positive coordinate radius for the unchanged joint W,
before every original ordinary or local-S face, node and positive scale.
Every sufficiently small inverse tube coordinate of a physical brane
point belongs to precisely the original completed boundary trace plane.
Actual nearby physical brane points have unique inverse coordinates in
the original full tube ball.  No correction, collar, replacement tube,
different weight or new packet is selected here.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscFaceBoundaryTraces

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open OrdinaryStage SelectedWeight DiscNonlinear

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

/-- The complete original boundary-trace action on the same retained W
and its supplied uniform-frame packet.  The common radius is chosen
before both kinds of faces, all attaching nodes, and all positive scales. -/
theorem exists_joint_boundary_coordinates
    (W : RetainedJointOriginalDiscW P δ) (U : RetainedJointOriginalUniformFrames W) :
    ∃ r > (0 : ℝ), r < W.radius ∧
      OrdinaryBoundaryCoordinatesAt W r ∧ TrineBoundaryCoordinatesAt W r := by
  obtain ⟨rO, hrO, hrOW, hO⟩ := exists_ordinary_boundary_coordinates W U
  obtain ⟨rT, hrT, _, hT⟩ := exists_trine_boundary_coordinates W U
  refine ⟨min rO rT, lt_min hrO hrT, (min_le_left _ _).trans_lt hrOW, ?_, ?_⟩
  · intro stage c node ε hε side s
    exact (hO stage c node ε hε side s).mono (min_le_left _ _)
  · intro x faceSide b node ε hε side s
    exact (hT x faceSide b node ε hε side s).mono (min_le_right _ _)

/-- Apply the already proved uniform-frame constructor to this supplied
W.  This preserves the original ordinary member, packet and positive
weight, and selects no new face section or physical representative. -/
theorem exists_joint_boundary_coordinates_of_physical_domains
    (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains) :
    ∃ r > (0 : ℝ), r < W.radius ∧
      OrdinaryBoundaryCoordinatesAt W r ∧ TrineBoundaryCoordinatesAt W r := by
  obtain ⟨U⟩ := W.exists_joint_original_uniform_frames hw hεL hπ hW
  exact exists_joint_boundary_coordinates W U

end JainFirst.Unconditional.DiscFaceBoundaryTraces
