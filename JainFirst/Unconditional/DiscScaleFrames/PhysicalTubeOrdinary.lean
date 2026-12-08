module

public import JainFirst.Unconditional.DiscScaleFrames.CompactCoordinate
public import JainFirst.Unconditional.DiscScaleFrames.OrdinaryFeatures
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Native.SliceStationaryStrips
import all Mathlib.Basic.Real.Basic

/-!
# Joint continuity of the actual retained ordinary disc tubes

The original fixed lift is evaluated on the literal compactified marked
insertion.  Its finite-strip readback determines the complete original
feature map by density, including both end paths.  Every scale has the
same original unwound midpoint, so one existing smooth ambient tube reads
the entire family.  The final result is the actual tube already recorded
in W, for proper stages and for the empty stage alike.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscScaleFrames

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise DiscNonlinear
open OrdinaryStage SelectedWeight
open JainFirst.Native.Slice.Block (denseRange_stripParameter)

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Pos" => Ioi (0 : ℝ)

section OriginalFace

variable {stage : Finset E} {x : mixedStageChord G (P.data stage) stage} {upper : Bool}
  {b : OrdinaryFaceFibre G φ P stage x upper}
  (R : RetainedOrdinaryDiscActualTransport b) (node : ℝ)

local notation "Aₛ" => retainedNativeDiscAxes G φ axes εL stage

/-- The original marked insertion on the complete native square. -/
def compactOrdinaryInsertion (p : Pos × Square) : ℂ :=
  ((fibreDisc b).mark : ℂ) * compactDiscCoordinate upper node p.1 p.2

theorem continuous_compactOrdinaryInsertion :
    Continuous (compactOrdinaryInsertion (b := b) node) :=
  continuous_const.mul (continuous_compactDiscCoordinate upper node)

theorem compactOrdinaryInsertion_mem (p : Pos × Square) :
    compactOrdinaryInsertion (b := b) node p ∈ closedDisc := by
  rw [closedDisc,mem_closedBall_zero_iff,compactOrdinaryInsertion,norm_mul]
  have hMark : ‖((fibreDisc b).mark : ℂ)‖ = 1 := by
    simpa only [discBoundary,mem_sphere_zero_iff_norm] using (fibreDisc b).mark.property
  rw [hMark,one_mul]
  exact mem_closedBall_zero_iff.1 (compactDiscCoordinate_mem upper node p.1 p.2)

theorem compactOrdinaryInsertion_finite (ε : Pos) (s : ℝ) (t : ChordInterval) :
    compactOrdinaryInsertion (b := b) node (ε,(stripParameter s,t)) =
      ordinaryMarkedInsertion b node ε.val (s,t) := by
  unfold compactOrdinaryInsertion ordinaryMarkedInsertion
  rw [compactDiscCoordinate_finite]

/-- The same original finite features on every point of the compactified
square, with no change of the fixed lift or marked disc. -/
def compactPositiveScaleOrdinaryFeatures (p : Pos × Square) : RoundGraphSpatialFeature E :=
  ((p.2.2 : ℝ),
    (fun d ↦ ofLp (ordinaryUnwoundDisc b (compactOrdinaryInsertion (b := b) node p) d : Vec3)),
    fun d ↦ R.fixedLift d (compactOrdinaryInsertion (b := b) node p))

theorem continuous_compactPositiveScaleOrdinaryFeatures :
    Continuous (compactPositiveScaleOrdinaryFeatures R node) := by
  have hInsertion := continuous_compactOrdinaryInsertion (b := b) node
  have hUnwound : Continuous (fun p : Pos × Square ↦
      ordinaryUnwoundDisc b (compactOrdinaryInsertion (b := b) node p)) :=
    (ordinaryUnwoundDisc_smooth b).continuousOn.comp_continuous hInsertion
      (compactOrdinaryInsertion_mem (b := b) node)
  have hRaw : Continuous (fun p : Pos × Square ↦ fun d : D ↦
      ofLp (ordinaryUnwoundDisc b (compactOrdinaryInsertion (b := b) node p) d : Vec3)) := by
    apply continuous_pi
    intro d
    exact (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
      (continuous_subtype_val.comp ((continuous_apply d).comp hUnwound))
  have hLift : Continuous (fun p : Pos × Square ↦ fun d : D ↦
      R.fixedLift d (compactOrdinaryInsertion (b := b) node p)) :=
    continuous_pi fun d ↦ (R.fixedLift_smooth d).continuousOn.comp_continuous
      hInsertion (compactOrdinaryInsertion_mem (b := b) node)
  exact (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).prodMk
    (hRaw.prodMk hLift)

theorem compactPositiveScaleOrdinaryFeatures_finite
    (ε : Pos) (s : ℝ) (t : ChordInterval) :
    compactPositiveScaleOrdinaryFeatures R node (ε,(stripParameter s,t)) =
      jointPositiveScaleOrdinaryFeatures R node (ε.val,(s,t)) := by
  unfold compactPositiveScaleOrdinaryFeatures jointPositiveScaleOrdinaryFeatures
  rw [compactOrdinaryInsertion_finite]

/-- The finite-strip formula identifies the same retained features on
the entire compactified square.  In particular, both original ends are retained. -/
theorem compactPositiveScaleOrdinaryFeatures_eq_actual
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData Aₛ).hamiltonian)
    (ε : Pos) (q : Square) :
    compactPositiveScaleOrdinaryFeatures R node (ε,q) =
      mixedStageCompatibleCoreSpatialFeatures G Aₛ (ordinaryDiscFaceCore b node ε.property)
        (R.transport node ε.val ε.property) q := by
  let e : ℝ × ChordInterval → Square := Prod.map stripParameter id
  have he : DenseRange e := denseRange_stripParameter.prodMap denseRange_id
  have h₀ : Continuous (fun q : Square ↦ compactPositiveScaleOrdinaryFeatures R node (ε,q)) :=
    (continuous_compactPositiveScaleOrdinaryFeatures R node).comp
      (continuous_const.prodMk continuous_id)
  have h₁ := (mixedStageCompatibleCoreSpatialFeatures G Aₛ
    (ordinaryDiscFaceCore b node ε.property) (R.transport node ε.val ε.property)).continuous
  have hEq : (fun q : Square ↦ compactPositiveScaleOrdinaryFeatures R node (ε,q)) =
      (mixedStageCompatibleCoreSpatialFeatures G Aₛ
        (ordinaryDiscFaceCore b node ε.property) (R.transport node ε.val ε.property) :
          Square → RoundGraphSpatialFeature E) := by
    apply he.equalizer h₀ h₁
    funext p
    rcases p with ⟨s,t⟩
    change compactPositiveScaleOrdinaryFeatures R node (ε,(stripParameter s,t)) = _
    rw [compactPositiveScaleOrdinaryFeatures_finite]
    have h := jointPositiveScaleOrdinaryFeatures_eq_actual R node hH
      ε.val ε.property (s,t) t.property
    change jointPositiveScaleOrdinaryFeatures R node (ε.val,(s,t)) =
      mixedStageCompatibleCoreSpatialFeatures G Aₛ (ordinaryDiscFaceCore b node ε.property)
        (R.transport node ε.val ε.property) (stripParameter s,chordParameter (t : ℝ)) at h
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    rwa [ht] at h
  exact congrFun hEq q

/-- The original ordinary compact tube is continuous jointly in every
positive scale, the full compactified source point, and the original fibre.
The reference scale freezes only the existing common-midpoint ambient formula. -/
theorem continuous_ordinaryActual_compactTube
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData Aₛ).hamiltonian)
    (ε₀ : Pos) :
    Continuous (fun p : Pos × (Square × Fibre) ↦
      mixedStageCompatibleCoreSpatialCompactTube G φ Aₛ
        (ordinaryDiscFaceCore b node p.1.property)
        (R.transport node p.1.val p.1.property) p.2) := by
  have hFeatures : Continuous (fun p : Pos × (Square × Fibre) ↦
      compactPositiveScaleOrdinaryFeatures R node (p.1,p.2.1)) :=
    (continuous_compactPositiveScaleOrdinaryFeatures R node).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hAmbient := (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ Aₛ
    (ordinaryDiscFaceCore b node ε₀.property)).continuous.comp
      (hFeatures.prodMk (continuous_snd.comp continuous_snd))
  apply continuous_pi
  intro d
  apply continuous_induced_rng.2
  refine ((continuous_apply d).comp hAmbient).congr fun p ↦ ?_
  change mixedStageCompatibleCoreSpatialAmbient G φ Aₛ
    (ordinaryDiscFaceCore b node ε₀.property)
    (compactPositiveScaleOrdinaryFeatures R node (p.1,p.2.1),p.2.2) d = _
  rw [ordinaryPositiveScale_ambient_eq (b := b) node hH
    ε₀.val ε₀.property p.1.val p.1.property]
  rw [compactPositiveScaleOrdinaryFeatures_eq_actual R node hH]
  exact congrFun (congrFun (mixedStageCompatibleCoreSpatialAmbient_eq_compactTube G φ Aₛ
    (ordinaryDiscFaceCore b node p.1.property) (R.transport node p.1.val p.1.property)
    p.2.1) p.2.2) d

end OriginalFace

section RetainedFamily

variable {δ : ℝ} (W : RetainedJointOriginalDiscW P δ)

/-- The exact tube chosen by the original joint W has the required joint
positive-scale continuity, at every ordinary stage including the empty stage. -/
theorem continuous_retainedOrdinary_compactTube
    (hw : StageWeight G φ P δ)
    (stage : Finset E) (c : RetainedOrdinaryDiscCarrier P stage) (node : ℝ) (ε₀ : Pos) :
    Continuous (fun p : Pos × (Square × Fibre) ↦
      (W.ordinaryMeasured stage c node p.1.val p.1.property).native.tube.compactTube p.2) := by
  have h := continuous_ordinaryActual_compactTube ((W.ordinary stage).frames c) node
    (retainedNativeDiscAxes_hamiltonian hw c.1) ε₀
  refine h.congr fun p ↦ ?_
  exact congrFun (((W.ordinary stage).rows c node p.1.val p.1.property).property.2.2.1).symm p.2

end RetainedFamily

end JainFirst.Unconditional.DiscScaleFrames
