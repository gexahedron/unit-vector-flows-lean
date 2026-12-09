module

public import JainFirst.Native.NativeDiscFacePreglueOrdinary
public import JainFirst.Pairwise.MixedStageCompatibleCoreMap
import all JainFirst.Floer.V4.PairExistence.ChordFlowStrip
import all JainFirst.Native.NativeDiscFacePreglueOrdinary

/-!
# The literal proper-stage minimal-disc preglue as a geometric centre

The centre retains the original representative, attachment coordinate and
positive scale. Both ends are the original full Hamiltonian chord;
Hamiltonian straightening makes the actual exterior identically constant.
-/

@[expose] public noncomputable section

open Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.NativeDiscFacePreglue JainFirst.Unconditional.OrdinaryStage

namespace JainFirst.Unconditional.DiscNonlinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset E} {x : mixedStageChord G (P.data s) s} {upper : Bool}

local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))

/-- The actual closed-strip preglue, without imposing the equation on its
centre or choosing another representative of the disc. -/
def ordinaryDiscFaceCore (a : OrdinaryFaceFibre G φ P s x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) : MixedStageCompatibleCoreMap G s :=
  ⟨ordinaryPreglue a node hε, (ordinaryPreglue_geometry a node hε).1,
    (ordinaryPreglue_geometry a node hε).2.2.2.1,
    (ordinaryPreglue_geometry a node hε).2.2.2.2⟩

@[simp] theorem ordinaryDiscFaceCore_map (a : OrdinaryFaceFibre G φ P s x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (ordinaryDiscFaceCore a node hε).map = ordinaryPreglue a node hε := rfl

/-- Hamiltonian straightening retains both full compactified ends. -/
theorem ordinaryDiscFaceCore_straightened_end
    {readAxes : Dart E → Vec3}
    (hH : (P.data s).hamiltonian = (mixedStageRoundData readAxes).hamiltonian)
    (a : OrdinaryFaceFibre G φ P s x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (positive : Bool) (t : ChordInterval) :
    (ordinaryDiscFaceCore a node hε).straightened readAxes
      (if positive = true then chordFinish else chordStart, t) = x.val chordStart := by
  rw [MixedStageCompatibleCoreMap.straightened_apply, ordinaryDiscFaceCore_map,
    ← mixedStageCompatibleCore_chordFlow_eq readAxes hH]
  have he : ordinaryPreglue a node hε
      (if positive = true then chordFinish else chordStart, t) = x.val t := by
    cases positive
    · exact (ordinaryPreglue_geometry a node hε).2.1 t
    · exact (ordinaryPreglue_geometry a node hε).2.2.1 t
  rw [he, ← chord_eq_flow (P.data s) hω x t,
    chordFlow_trans (P.data s) hω, chordFlow_self]

/-- At the sharp longitudinal exterior bound, the original inverse-flow
preglue is the constant initial point of the original chord. -/
theorem ordinaryDiscFaceCore_straightened_far
    {readAxes : Dart E → Vec3}
    (hH : (P.data s).hamiltonian = (mixedStageRoundData readAxes).hamiltonian)
    (a : OrdinaryFaceFibre G φ P s x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) {z : ℝ × ℝ}
    (hz : z ∈ Floer.closedStrip) (hfar : 1 / 4 ≤ |z.1 - node|) :
    stripMap ((ordinaryDiscFaceCore a node hε).straightened readAxes) z = x.val chordStart := by
  change chordFlow (mixedStageRoundData readAxes) (chordParameter z.2 : ℝ) 0
    (stripMap (ordinaryPreglue a node hε) z) = _
  rw [← mixedStageCompatibleCore_chordFlow_eq readAxes hH]
  have he : stripMap (ordinaryPreglue a node hε) z = x.val (chordParameter z.2) :=
    fibrePreglue_eq_chord_of_far hω a node hε hz hfar
  rw [he, ← chord_eq_flow (P.data s) hω x (chordParameter z.2),
    chordFlow_trans (P.data s) hω, chordFlow_self]

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ordinaryDiscFaceCore_straightened_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinaryDiscFaceCore_straightened_end

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ordinaryDiscFaceCore_straightened_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinaryDiscFaceCore_straightened_far

end JainFirst.Unconditional.DiscNonlinear
