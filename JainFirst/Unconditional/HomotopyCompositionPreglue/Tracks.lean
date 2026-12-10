module

public import JainFirst.Unconditional.HomotopyCompositionPreglue.Generic
public import JainFirst.Pairwise.NativeRelativeContinuationMovingTracks

/-!
# The original round-trip tracks for the composition splice

The middle of the retained homotopy is the actual common brane of the two
comparison components. Its two exterior pieces are the original translated
comparison tracks. These identities hold for both directions and every neck
at least two; no component, boundary embedding or endpoint is reselected.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.HomotopyCompositionPreglue

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {ρ : ℝ} {hρ : 0 < ρ} (W : NativeCylindricalTestWindow hρ) (a : Dart E → Vec3)

local notation "Track" => movingLowerTrack G edge hRef upper hUpper W a
local notation "RoundTrack" =>
  NativeRelativeContinuationMoving.lowerTrack G edge hRef upper hUpper W a

omit [Fintype V] in
/-- The literal original comparison track is constant on its negative collar. -/
theorem movingTrack_nonpos (forward : Bool) {s : ℝ} (hs : s ≤ 0) :
    Track forward (stripParameter s) = Track forward chordStart := by
  unfold movingLowerTrack movingProfile
  rw [movingBoundaryClock_nonpos forward hs, movingBoundaryClock_chordStart]

omit [Fintype V] in
/-- The literal original comparison track is constant on its positive collar. -/
theorem movingTrack_one_le (forward : Bool) {s : ℝ} (hs : 1 ≤ s) :
    Track forward (stripParameter s) = Track forward chordFinish := by
  unfold movingLowerTrack movingProfile
  rw [movingBoundaryClock_one_le forward hs, movingBoundaryClock_chordFinish]

omit [Fintype V] in
/-- The two comparison tracks meet at the same original middle brane. -/
theorem movingTrack_opposite_start (forward : Bool) :
    Track (!forward) chordStart = Track forward chordFinish := by
  unfold movingLowerTrack movingProfile
  rw [movingBoundaryClock_chordStart, movingBoundaryClock_chordFinish]
  cases forward <;> rfl

omit [Fintype V] in
/-- Reversing the comparison returns to the original outer lower brane. -/
theorem movingTrack_opposite_finish (forward : Bool) :
    Track (!forward) chordFinish = Track forward chordStart := by
  unfold movingLowerTrack movingProfile
  rw [movingBoundaryClock_chordFinish, movingBoundaryClock_chordStart]
  cases forward <;> rfl

omit [Fintype V] in
/-- Every exact track clause needed by the literal composition splice is
proved for the original round trip, in both comparison directions. -/
theorem movingCompositionTracks (forward : Bool) {τ : ℝ} (hτ : 2 ≤ τ) :
    CompositionTracks (Track forward) (Track (!forward)) (RoundTrack forward τ)
      (Track forward chordFinish) τ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact NativeRelativeContinuationMoving.lowerTrack_left
      G edge hRef upper hUpper W a forward (by linarith)
  · intro s hs
    exact NativeRelativeContinuationMoving.lowerTrack_right
      G edge hRef upper hUpper W a forward (by linarith)
  · intro s hs
    exact NativeRelativeContinuationMoving.lowerTrack_middle
      G edge hRef upper hUpper W a forward ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · intro s hs
    exact movingTrack_one_le G edge hRef upper hUpper W a forward (by linarith [hs.1])
  · intro s hs
    rw [movingTrack_nonpos G edge hRef upper hUpper W a (!forward) (by linarith [hs.2]),
      movingTrack_opposite_start G edge hRef upper hUpper W a forward]
  · exact NativeRelativeContinuationMoving.lowerTrack_chordStart
      G edge hRef upper hUpper W a forward τ
  · rw [NativeRelativeContinuationMoving.lowerTrack_chordFinish,
      movingTrack_opposite_finish G edge hRef upper hUpper W a forward]

end JainFirst.Unconditional.HomotopyCompositionPreglue
