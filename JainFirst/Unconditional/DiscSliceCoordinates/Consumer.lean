module

public import JainFirst.Unconditional.DiscSliceCoordinates.Main

/-!
# Expanded consumer of the original disc-face coordinate contract

One positive physical tolerance and one positive value bound precede every
ordinary stage, full original face, node and sufficiently small positive
scale, and every original local-S face. The state belongs to that row's
actual conformal completion and original region, and its literal map is
the supplied same-ended native strip. The value norm is read through the
original source equivalence; no source-norm smallness is assumed or asserted.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscSliceCoordinates

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeBaseStage OrdinaryStage SelectedWeight DiscNonlinear DiscNonlinear.TrineFace
open NativeDiscFacePreglue

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ rate : ℝ}

/-- Expanded original-contract consumer. The actual compactified preglue
appears in the distance premise and bound, and the same retained measured
section supplies the source, region, map and physical value reader. -/
theorem retained_joint_coordinates_original_contract
    (W : RetainedJointOriginalDiscW P δ)
    (U : RetainedJointOriginalUniformFrames W) (hw : StageWeight G φ P δ)
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ),
      (∀ (stage : Finset E) (c : RetainedOrdinaryDiscCarrier P stage)
        (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        ∀ w : Strip (P.data stage) c.1 c.1,
          dist w.map (ordinaryPreglue c.2.2 node hε) < η →
          let Q := W.ordinaryMeasured stage c node ε hε
          ∃ b : FaceConformalW1p c.2.1 node ε δ Q.native.chart.planes,
            b ∈ Q.region ∧ Q.map b = w.map ∧
              ‖Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm b)‖ ≤
                C * dist w.map (ordinaryPreglue c.2.2 node hε)) ∧
      (∀ (j : RetainedOriginalTrineDiscCarrier F aL)
        (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        ∀ w : Strip (F.data aL) j.1 j.1,
          dist w.map (TrineFace.preglue j.2.2 node hε) < η →
          let Q := W.trineMeasured j.1 j.2.1 j.2.2 node ε hε
          ∃ b : FaceConformalW1p j.2.1 node ε δ Q.native.chart.planes,
            b ∈ Q.region ∧ Q.map b = w.map ∧
              ‖Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm b)‖ ≤
                C * dist w.map (TrineFace.preglue j.2.2 node hε)) := by
  obtain ⟨η, hη, hOrdinary, hTrine⟩ :=
    exists_joint_original_coordinates W U hw hPacket
  exact ⟨η, hη, U.bound, U.bound_pos, hOrdinary, hTrine⟩

end JainFirst.Unconditional.DiscSliceCoordinates
