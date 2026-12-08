module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceJointPositiveScaleCoordinate
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscOrdinaryActualTransportChoice
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscUniformMidpointCoeffDomain
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryWFeatureReadback

/-!
# The original ordinary face, jointly in positive scale and strip position

The fixed disc, fixed marked lift, and fixed original Hamiltonian determine
the finite features before a scale is selected. Their readback is exactly
the transport already retained in W, including when the stage is empty.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscScaleFrames

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise DiscNonlinear
open OrdinaryStage

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {stage : Finset E} {x : mixedStageChord G (P.data stage) stage} {upper : Bool}
  {b : OrdinaryFaceFibre G φ P stage x upper}
  (R : RetainedOrdinaryDiscActualTransport b) (node : ℝ)

local notation "D" => Dart E
local notation "Pt" => D → UnitSphere
local notation "Iₛ" => sphereProductModel D
local notation "Input" => ℝ × (ℝ × ℝ)
local notation "Aₛ" => retainedNativeDiscAxes G φ axes εL stage

/-- The literal original marked insertion, with positive scale as a variable. -/
def jointPositiveScaleOrdinaryInsertion (p : Input) : ℂ :=
  ordinaryMarkedInsertion b node p.1 p.2

theorem contDiffOn_jointPositiveScaleOrdinaryInsertion :
    ContDiffOn ℝ ∞ (jointPositiveScaleOrdinaryInsertion (b := b) node)
      positiveScaleClosedStrip :=
  contDiffOn_const.mul (contDiffOn_jointPositiveScale_discCoordinate upper node)

/-- Time, actual unwound position, and the same retained rotation matrices. -/
def jointPositiveScaleOrdinaryFeatures (p : Input) : RoundGraphSpatialFeature E :=
  (p.2.2,
    (fun d ↦ ofLp (ordinaryUnwoundDisc b (ordinaryMarkedInsertion b node p.1 p.2) d : Vec3)),
    fun d ↦ R.fixedLift d (ordinaryMarkedInsertion b node p.1 p.2))

theorem contDiffOn_jointPositiveScaleOrdinaryFeatures :
    ContDiffOn ℝ ∞ (jointPositiveScaleOrdinaryFeatures R node) positiveScaleClosedStrip := by
  let g := jointPositiveScaleOrdinaryInsertion (b := b) node
  have hg := contDiffOn_jointPositiveScaleOrdinaryInsertion (b := b) node
  have hMap : MapsTo g positiveScaleClosedStrip closedDisc :=
    fun p hp ↦ ordinaryMarkedInsertion_mapsTo b node hp.1 hp.2
  have hRaw : ContDiffOn ℝ ∞
      (fun q : ℂ ↦ fun d : D ↦ ofLp (ordinaryUnwoundDisc b q d : Vec3)) closedDisc := by
    apply contDiffOn_pi.2
    intro d
    have hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞
        (fun q ↦ ordinaryUnwoundDisc b q d) closedDisc :=
      (contMDiff_apply (i := d) : ContMDiff Iₛ (𝓡 2) ∞ (fun y : Pt ↦ y d)).comp_contMDiffOn
        (ordinaryUnwoundDisc_smooth b)
    exact (contMDiff_unitSphere_raw.comp_contMDiffOn hf).contDiffOn
  exact (contDiff_snd.comp contDiff_snd).contDiffOn.prodMk
    ((hRaw.comp hg hMap).prodMk ((contDiffOn_pi.2 R.fixedLift_smooth).comp hg hMap))

theorem jointPositiveScaleOrdinaryFeatures_eq_actual
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData Aₛ).hamiltonian)
    (ε : ℝ) (hε : 0 < ε) (p : ℝ × ℝ) (hp : p ∈ Floer.closedStrip) :
    jointPositiveScaleOrdinaryFeatures R node (ε,p) =
      mixedStageCompatibleCoreSpatialFeatureMap G Aₛ (ordinaryDiscFaceCore b node hε)
        (R.transport node ε hε) p :=
  (DiscNonlinear.DiscSpliceCutoff.ordinary_native_feature_readback_fixedLift b hH
    R.fixedLift node ε hε (R.transport node ε hε) (R.matrix_readback node ε hε) hp).symm

theorem jointPositiveScaleOrdinaryFeatures_eq_exterior
    (ε : ℝ) (p : ℝ × ℝ) (hFar : 1/4 ≤ |p.1-node|) :
    jointPositiveScaleOrdinaryFeatures R node (ε,p) =
      (p.2,(fun d ↦ ofLp (x.val chordStart d : Vec3)),fun _ ↦ 1) := by
  unfold jointPositiveScaleOrdinaryFeatures
  rw [ordinaryMarkedInsertion_of_far b node ε hFar, ordinaryUnwoundDisc_mark]
  exact Prod.ext rfl (Prod.ext rfl (funext R.fixedLift_at_mark))

/-- The fixed reference ambient map is literally equal to every scale's
native ambient map. The original chord supplies their common midpoint. -/
theorem ordinaryPositiveScale_ambient_eq
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData Aₛ).hamiltonian)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) (ε : ℝ) (hε : 0 < ε) :
    mixedStageCompatibleCoreSpatialAmbient G φ Aₛ (ordinaryDiscFaceCore b node hε₀) =
      mixedStageCompatibleCoreSpatialAmbient G φ Aₛ (ordinaryDiscFaceCore b node hε) := by
  apply nativeDiscSpatialAmbient_eq_of_midpoint
  exact (ordinaryDiscFace_straightened_transport_midpoint b hH node hε₀).trans
    (ordinaryDiscFace_straightened_transport_midpoint b hH node hε).symm

end JainFirst.Unconditional.DiscScaleFrames
