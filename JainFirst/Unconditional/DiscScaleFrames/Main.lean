module

public import JainFirst.Unconditional.DiscScaleFrames.LocalChart
public import JainFirst.Unconditional.DiscScaleFrames.SourceActual
public import JainFirst.Unconditional.DiscScaleFrames.TubeTrine
public import JainFirst.Unconditional.DiscScaleFrames.PhysicalTubeOrdinary

/-!
# Positive-scale frames for every original face of the retained W

This is the actual action consumer. Both ordinary (including empty-stage)
and local-S rows use the same W, its original positive weight and its exact
completed sections. Each local frame packet retains the already named
source gauge, the canonical measured target map and the actual compact tube.
No additional continuity, projector, inverse-bound or tube premise is used.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscScaleFrames

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue DiscNonlinear
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Pos" => Ioi (0 : ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ)

/-- Every original ordinary row has the required retained local frame
family. The stage is arbitrary, so the registered base stage is included. -/
def ordinaryFrames (hw : StageWeight G φ P δ)
    (stage : Finset E) (c : RetainedOrdinaryDiscCarrier P stage) (node : ℝ) (a₀ : Pos) :
    DiscScaleFrameFamily (fun ε : Pos ↦ W.ordinaryMeasured stage c node ε.val ε.property) a₀ where
  gauge := W.actualOrdinarySourceGauge stage c node hw a₀
  weight_nonneg := hw.1.le
  radius := W.radius
  radius_pos := W.radius_pos
  radius_eq := fun ε ↦ W.ordinaryMeasured_original_radius stage c node ε.val ε.property
  compactTube_continuous := continuous_retainedOrdinary_compactTube W hw stage c node a₀

/-- The source map is literally the same named ordinary identification
retained before any equation or correction statement. -/
theorem ordinaryFrames_source_eq (hw : StageWeight G φ P δ)
    (stage : Finset E) (c : RetainedOrdinaryDiscCarrier P stage) (node : ℝ) (a₀ : Pos)
    (a : (W.actualOrdinarySourceGauge stage c node hw a₀).neighborhood) :
    (ordinaryFrames W hw stage c node a₀).source a =
      W.ordinarySourceMap stage c node hw a₀ a := rfl

/-- The literal local-S family of the same W has its retained local frame
family, at the same weight and without any new local datum. -/
def trineFrames (hδ : 0 ≤ δ) (hεL : 0 < εL) (hπ : εL < Real.pi)
    (x : HamiltonianChord (F.data aL) globalTrine globalEquators) (side : Bool)
    (b : RetainedOriginalTrineFaceFibre F aL x side) (node : ℝ) (a₀ : Pos) :
    DiscScaleFrameFamily (fun ε : Pos ↦ W.trineMeasured x side b node ε.val ε.property) a₀ where
  gauge := W.actualTrineSourceGauge x side b node hεL hπ a₀
  weight_nonneg := hδ
  radius := W.radius
  radius_pos := W.radius_pos
  radius_eq := fun ε ↦ W.trineMeasured_original_radius x side b node ε.val ε.property
  compactTube_continuous := continuous_retainedTrineCompactTube W hεL hπ x side b node

theorem trineFrames_source_eq (hδ : 0 ≤ δ) (hεL : 0 < εL) (hπ : εL < Real.pi)
    (x : HamiltonianChord (F.data aL) globalTrine globalEquators) (side : Bool)
    (b : RetainedOriginalTrineFaceFibre F aL x side) (node : ℝ) (a₀ : Pos)
    (a : (W.actualTrineSourceGauge x side b node hεL hπ a₀).neighborhood) :
    (trineFrames W hδ hεL hπ x side b node a₀).source a =
      W.trineSourceMap x side b node hεL hπ a₀ hδ a := rfl

/-- Full original-carrier existence for the action: the same retained W
supports local positive-scale frames at every face, node and base scale.
All identities, local inverse bounds, actual trace readbacks, common source
balls and native map continuity are exported by `DiscScaleFrameFamily`. -/
theorem original_disc_scale_frames (hw : StageWeight G φ P δ)
    (hεL : 0 < εL) (hπ : εL < Real.pi) :
    (∀ (stage : Finset E) (c : RetainedOrdinaryDiscCarrier P stage) (node : ℝ) (a₀ : Pos),
      Nonempty (DiscScaleFrameFamily
        (fun ε : Pos ↦ W.ordinaryMeasured stage c node ε.val ε.property) a₀)) ∧
    (∀ (x : HamiltonianChord (F.data aL) globalTrine globalEquators) (side : Bool)
      (b : RetainedOriginalTrineFaceFibre F aL x side) (node : ℝ) (a₀ : Pos),
      Nonempty (DiscScaleFrameFamily
        (fun ε : Pos ↦ W.trineMeasured x side b node ε.val ε.property) a₀)) :=
  ⟨fun stage c node a₀ ↦ ⟨ordinaryFrames W hw stage c node a₀⟩,
   fun x side b node a₀ ↦ ⟨trineFrames W hw.1.le hεL hπ x side b node a₀⟩⟩

end JainFirst.Unconditional.DiscScaleFrames
