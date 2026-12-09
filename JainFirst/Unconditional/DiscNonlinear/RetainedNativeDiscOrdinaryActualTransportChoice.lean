module

public import JainFirst.Unconditional.DiscNonlinear.OrdinaryDiscUniformActualTransport
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSectionOrdinaryPrescribed

/-! The ordinary slice chooses one fixed lift for each actual original
face before ever selecting that face's node or positive scale. -/

public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise
open OrdinaryStage DiscResidual SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset E} {x : mixedStageChord G (P.data s) s} {upper : Bool}

local notation "D" => Dart E
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Aₛ" => retainedNativeDiscAxes G φ axes εL s

variable (b : OrdinaryFaceFibre G φ P s x upper)

/-- The chosen transport is literally the fixed matrix lift composed
with the published insertion, with one retained estimate and no change
of frame for later section constructions. -/
structure RetainedOrdinaryDiscActualTransport where
  fixedLift : D → ℂ → M₃
  fixedLift_smooth : ∀ d, ContDiffOn ℝ ∞ (fixedLift d) closedDisc
  fixedLift_at_mark : ∀ d, fixedLift d (fibreDisc b).mark = 1
  derivativeBound : ℝ
  derivativeBound_nonneg : 0 ≤ derivativeBound
  transport : ∀ (node ε : ℝ) (hε : 0 < ε),
    StripProductTransport ((ordinaryDiscFaceCore b node hε).straightened Aₛ)
  matrix_readback : ∀ (node ε : ℝ) (hε : 0 < ε),
    EqOn (stripMap (transport node ε hε).matrixMap)
      (fun z d ↦ fixedLift d (ordinaryMarkedInsertion b node ε z)) Floer.closedStrip
  derivative_bound : ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
    ∀ z ∈ Floer.closedStrip,
      scaleFactor ε (sideCoordinate upper node z) *
        ‖fderivWithin ℝ (stripMap (transport node ε hε).matrixMap) Floer.closedStrip z‖ ≤ derivativeBound

/-- Select the transport on the exact original stage family, with the
literal base height when that stage is empty. -/
theorem exists_retained_ordinaryDiscActualTransport {δ : ℝ}
    (hW : StageWeight G φ P δ) :
    Nonempty (RetainedOrdinaryDiscActualTransport b) := by
  obtain ⟨R, C, hC, hR, hMark, hT⟩ := exists_ordinaryDiscFace_uniform_actual_transport b
    (retainedNativeDiscAxes_hamiltonian hW x)
  choose T hRead hDer using hT
  exact ⟨⟨R,hR,hMark,C,hC,T,hRead,hDer⟩⟩

/-- The chosen normal frame is literally identity on the entire original
strip outside the fixed support, not just asymptotically small. -/
theorem RetainedOrdinaryDiscActualTransport.matrix_identity_off_cutoff
    (W : RetainedOrdinaryDiscActualTransport b) (node ε : ℝ) (hε : 0 < ε)
    {p : ℝ × ℝ} (hp : p ∈ Floer.closedStrip) (hfar : 1 / 4 ≤ |p.1 - node|) :
    ∀ d : D, stripMap (W.transport node ε hε).matrixMap p d = 1 := by
  intro d
  rw [congrFun (W.matrix_readback node ε hε hp) d]
  change W.fixedLift d (ordinaryMarkedInsertion b node ε p) = 1
  rw [ordinaryMarkedInsertion_of_far b node ε hfar, W.fixedLift_at_mark]

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_retained_ordinaryDiscActualTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_retained_ordinaryDiscActualTransport

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedOrdinaryDiscActualTransport.matrix_identity_off_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedOrdinaryDiscActualTransport.matrix_identity_off_cutoff

end JainFirst.Unconditional.DiscNonlinear
