module

public import JainFirst.Unconditional.DiscFaceBoundaryTraces.Main

/-!
# Independent consumer of the original disc-face trace contract

The statement below expands the original ordinary and local-S tubes and
completed trace planes.  One radius is chosen before every face, node,
positive scale and boundary point.  In addition to both pointwise iff
statements, an arbitrary already supplied inverse reader is proved to
take nearby original brane points into these same planes.  Its values
are only assumed to lie in the original tube radius and to recover the
physical point; no boundary property of that reader is assumed.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscFaceBoundaryTraces

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open _root_.JainFirst.Pairwise
open _root_.JainFirst.Pairwise.TrineAmbient
open OrdinaryStage SelectedWeight DiscNonlinear

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "OF" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "OP" => (Dart E → UnitSphere)
local notation "TF" => TrineArcFibre
local notation "TP" => TrineProduct
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex

/-- Expanded original-contract consumer.  The same radius controls both
families and the original inverse coordinates, including every empty-stage
row and every original local-S face. -/
theorem retained_joint_boundary_original_contract
    (W : RetainedJointOriginalDiscW P δ)
    (U : RetainedJointOriginalUniformFrames W) :
    ∃ r > (0 : ℝ), r < W.radius ∧
      (∀ (stage : Finset E) (c : RetainedOrdinaryDiscCarrier P stage)
        (node ε : ℝ) (hε : 0 < ε) (side : Bool) (s : ℝ),
        let Q := (W.ordinaryMeasured stage c node ε hε).native
        ∀ v : OF, ‖v‖ < r →
          (Q.tube.tube ((s, if side then 1 else 0), v) ∈
            (if side then nativeStageBrane stage else B₀).support ↔
            v ∈ Q.chart.planes side s)) ∧
      (∀ (j : RetainedOriginalTrineDiscCarrier F aL)
        (node ε : ℝ) (hε : 0 < ε) (side : Bool) (s : ℝ),
        let Q := (W.trineMeasured j.1 j.2.1 j.2.2 node ε hε).native
        ∀ v : TF, ‖v‖ < r →
          (Q.tube.tube ((s, if side then 1 else 0), v) ∈
            (trineArcBrane side).support ↔ v ∈ Q.chart.planes side s)) ∧
      (∀ (stage : Finset E) (c : RetainedOrdinaryDiscCarrier P stage)
        (node ε : ℝ) (hε : 0 < ε) (side : Bool) (s : ℝ),
        let Q := (W.ordinaryMeasured stage c node ε hε).native
        ∀ (read : OP → OF) (y : OP),
          y ∈ (if side then nativeStageBrane stage else B₀).support →
          dist y (Q.tube.tube ((s, if side then 1 else 0), 0)) < r →
          read y ∈ ball (0 : OF) Q.tube.radius →
          Q.tube.tube ((s, if side then 1 else 0), read y) = y →
          read y ∈ Q.chart.planes side s) ∧
      (∀ (j : RetainedOriginalTrineDiscCarrier F aL)
        (node ε : ℝ) (hε : 0 < ε) (side : Bool) (s : ℝ),
        let Q := (W.trineMeasured j.1 j.2.1 j.2.2 node ε hε).native
        ∀ (read : TP → TF) (y : TP), y ∈ (trineArcBrane side).support →
          dist y (Q.tube.tube ((s, if side then 1 else 0), 0)) < r →
          read y ∈ ball (0 : TF) Q.tube.radius →
          Q.tube.tube ((s, if side then 1 else 0), read y) = y →
          read y ∈ Q.chart.planes side s) := by
  obtain ⟨r, hr, hrW, hOrdinary, hTrine⟩ :=
    exists_joint_boundary_coordinates W U
  refine ⟨r, hr, hrW, ?_, ?_, ?_, ?_⟩
  · intro stage c node ε hε side s Q v hv
    exact (hOrdinary stage c node ε hε side s).trace_iff v
      (mem_ball_zero_iff.mpr hv)
  · intro j node ε hε side s Q v hv
    exact (hTrine j.1 j.2.1 j.2.2 node ε hε side s).trace_iff v
      (mem_ball_zero_iff.mpr hv)
  · intro stage c node ε hε side s Q read y hy hNear hRadius hRecover
    obtain ⟨v, hv, _, hUnique⟩ :=
      (hOrdinary stage c node ε hε side s).inverse y hy hNear
    exact (hUnique (read y) hRadius hRecover).symm ▸ hv.1
  · intro j node ε hε side s Q read y hy hNear hRadius hRecover
    obtain ⟨v, hv, _, hUnique⟩ :=
      (hTrine j.1 j.2.1 j.2.2 node ε hε side s).inverse y hy hNear
    exact (hUnique (read y) hRadius hRecover).symm ▸ hv.1

end JainFirst.Unconditional.DiscFaceBoundaryTraces
