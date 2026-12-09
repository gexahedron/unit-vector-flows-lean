module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFacePhysicalPacket
public import JainFirst.Pairwise.OrdinaryStagePreglueBaseAxes
import all JainFirst.Pairwise.OrdinaryStagePreglueBaseAxes
import all JainFirst.Unconditional.SelectedWeight.Interfaces

/-! The original ordinary face section uses the literal base product at
the empty stage and the unchanged height datum at every actual height stage. -/

public noncomputable section

open TauCeti

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.OrdinaryStagePreglue
open OrdinaryStage SelectedWeight

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 45000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset E} {x : mixedStageChord G (P.data s) s} {upper : Bool}

variable (a : OrdinaryFaceFibre G φ P s x upper) (node : ℝ) {ε : ℝ} (hε : 0 < ε)

/-- Preserve the original base product datum at the empty stage, and the
original height datum at all other stages carrying an actual face. -/
theorem exists_ordinary_disc_face_physical_packet_all_stages
    {δ : ℝ} (hw : StageWeight G φ P δ) :
    OrdinaryDiscFacePhysicalPacket a node hε
      (if s = ∅ then baseAxes G φ εL else axes) δ := by
  apply exists_ordinary_disc_face_physical_packet_of_hamiltonian a node hε hw.1
  by_cases hs : s = ∅
  · rw [ite_eq_left hs, hs]
    exact base_height G φ P
  · rw [ite_eq_right hs]
    apply P.height s
    refine ⟨hs, ?_⟩
    rintro ⟨rfl, hd⟩
    exact (hw.2.2 hd).false x

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_ordinary_disc_face_physical_packet_all_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_ordinary_disc_face_physical_packet_all_stages

end JainFirst.Unconditional.DiscNonlinear
