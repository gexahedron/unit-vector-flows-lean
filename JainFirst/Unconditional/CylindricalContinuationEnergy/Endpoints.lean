module

public import JainFirst.Unconditional.CylindricalAlignedMembers.Chords
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry

/-!
# Finiteness of the original complete endpoint carriers

Both moving directions use the same retained outgoing and incoming chord
carriers. This file transfers their established finiteness along the literal
endpoint profile equalities, without assuming any finiteness of solutions.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalContinuationEnergy

open JainFirst.Analysis JainFirst.Floer JainFirst.Pairwise
  GraphTrace NativeCylindricalOriginalEnds NativeCylindricalGraph NativeCylindricalReindex
  CylindricalGraphBraneAttachment NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "A" => retainedData hQ W p s b
local notation "Upper" => NativeInterface.V2.BraneData.support (upperBrane edge hR s)

/-- The negative-end full chord carrier is finite in either original
moving direction at a proper stage. -/
theorem retained_moving_start_chords_finite (he : edge ∉ s) (forward : Bool) :
    Finite (HamiltonianChord A
      (movingLowerTrack G edge hRef upper hUpper WB a forward chordStart) Upper) := by
  have hm : movingProfile WB forward chordStart =
      if forward then (WB).outgoingProfile else (WB).incomingProfile := by
    unfold movingProfile
    rw [movingBoundaryClock_chordStart]
    cases forward <;> funext x <;>
      simp [PlanarGraphContinuation.height] <;>
      ring
  unfold movingLowerTrack
  rw [hm, upperBrane_support]
  cases forward
  · exact retainedData_incoming_chords_finite hQ W s p b he
  · exact retainedData_outgoing_chords_finite hQ W s p b

/-- The positive-end full chord carrier is finite in either original
moving direction at a proper stage. -/
theorem retained_moving_finish_chords_finite (he : edge ∉ s) (forward : Bool) :
    Finite (HamiltonianChord A
      (movingLowerTrack G edge hRef upper hUpper WB a forward chordFinish) Upper) := by
  have hm : movingProfile WB forward chordFinish =
      if forward then (WB).incomingProfile else (WB).outgoingProfile := by
    unfold movingProfile
    rw [movingBoundaryClock_chordFinish]
    cases forward <;> funext x <;>
      simp [PlanarGraphContinuation.height] <;>
      ring
  unfold movingLowerTrack
  rw [hm, upperBrane_support]
  cases forward
  · exact retainedData_outgoing_chords_finite hQ W s p b
  · exact retainedData_incoming_chords_finite hQ W s p b he

end JainFirst.Unconditional.CylindricalContinuationEnergy
