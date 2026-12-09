module

public import JainFirst.Unconditional.DiscNonlinear.OrdinaryDiscUnwoundGeometry
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryWFeatureComponents

/-! The exact finite feature on the original ordinary marked preglue.
The matrix component is the given transport's own fixed lift evaluated
at the literal marked insertion. This is equality on the closed strip,
not a smooth extension of the two original boundary traces. -/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise
open OrdinaryStage

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset E} {x : mixedStageChord G (P.data s) s} {upper : Bool}

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Point" => (ℝ × ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- Read all primary finite features from the original marked-disc lift
and its actual insertion, on the interior and both signed edges. -/
theorem ordinary_native_feature_readback_fixedLift
    (b : OrdinaryFaceFibre G φ P s x upper)
    {readAxes : D → Vec3}
    (hH : (P.data s).hamiltonian = (mixedStageRoundData readAxes).hamiltonian)
    (R : D → ℂ → M₃) (node ε : ℝ) (hε : 0 < ε)
    (T : StripProductTransport ((ordinaryDiscFaceCore b node hε).straightened readAxes))
    (hT : EqOn (stripMap T.matrixMap)
      (fun z d ↦ R d (ordinaryMarkedInsertion b node ε z)) Floer.closedStrip) :
    EqOn (mixedStageCompatibleCoreSpatialFeatureMap G readAxes (ordinaryDiscFaceCore b node hε) T)
      (fun q : Point ↦
        (q.2,(fun d ↦ ofLp (ordinaryUnwoundDisc b (ordinaryMarkedInsertion b node ε q) d : Vec3)),
          fun d ↦ R d (ordinaryMarkedInsertion b node ε q))) Floer.closedStrip := by
  intro q hq
  have hTime : (chordParameter q.2 : ℝ) = q.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hq)
  have hBase := ordinaryDiscFace_straightened_eq_fixed_disc b hH node hε hq
  have hRaw : (fun d : D ↦ ofLp
      (stripMap ((ordinaryDiscFaceCore b node hε).straightened readAxes) q d : Vec3)) =
        (fun d : D ↦ ofLp (ordinaryUnwoundDisc b (ordinaryMarkedInsertion b node ε q) d : Vec3)) :=
    congrArg (fun w : Pt ↦ fun d : D ↦ ofLp (w d : Vec3)) hBase
  change mixedStageCompatibleCoreSpatialFeatures G readAxes (ordinaryDiscFaceCore b node hε) T
    (stripParameter q.1,chordParameter q.2) = _
  rw [native_primary_square_feature_physical_components (ordinaryDiscFaceCore b node hε) readAxes T
    (stripParameter q.1,chordParameter q.2)]
  change ((chordParameter q.2 : ℝ),
    (fun d : D ↦ ofLp (stripMap ((ordinaryDiscFaceCore b node hε).straightened readAxes) q d : Vec3)),
    stripMap T.matrixMap q) = _
  rw [hTime,hRaw,hT hq]

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinary_native_feature_readback_fixedLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinary_native_feature_readback_fixedLift
