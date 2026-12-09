module

public import JainFirst.Pairwise.NativeContinuationEndpointCapsFamilyApplication
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import JainFirst.Pairwise.NativeRelativeContinuationMovingTracks
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Pairwise.ContinuationChartCaps
import all JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry
import all JainFirst.Pairwise.NativeRelativeContinuationMovingTracks

/-!
# Endpoint caps of the literal two-parameter relative continuation

The original end charts are selected once before the neck, both relative
parameters and every solution. The datum is exactly the published translated
family of the two supplied comparison members, with their original selected
parameters. Both tails have the original starting clock, including for the
reverse round trip. Their thresholds are `-T` and `T + 1`; no upper bound on
the nonnegative neck and no new choice of weight or endpoint is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 Analysis Unconditional.ContinuationData
  GraphTrace CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds
  NativeCylindricalReindex NativeCylindricalGraph NativeCylindricalCommonWeightPicker
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary
  Unconditional.CylindricalAlignedMembers NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4200000

namespace NativeRelativeContinuationMoving

/-- The literal left tail of the round trip has its original starting clock. -/
theorem compactClock_negative_tail (forward : Bool) {T r : ℝ}
    (hT : 0 ≤ T) (hr : r ≤ -T) :
    compactClock forward T (stripParameter r) =
      NativeCylindricalSelectedComparison.movingBoundaryClock forward chordStart := by
  rw [compactClock_stripParameter, clock_negative_tail hT hr,
    movingBoundaryClock_chordStart]
  cases forward <;> norm_num

/-- The right tail returns to that same starting clock, in both directions. -/
theorem compactClock_positive_tail (forward : Bool) {T r : ℝ}
    (hT : 0 ≤ T) (hr : T + 1 ≤ r) :
    compactClock forward T (stripParameter r) =
      NativeCylindricalSelectedComparison.movingBoundaryClock forward chordStart := by
  rw [compactClock_stripParameter, clock_positive_tail hT hr,
    movingBoundaryClock_chordStart]
  cases forward <;> norm_num

end NativeRelativeContinuationMoving

namespace NativeCylindricalSelectedComparison

open NativeRelativeContinuationMoving

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "LowerFibre" => compactSupport edge (originalMovedLower G hRef Up hUp axes)

/-- One original chart pair caps every actual relative continuation strip at
every nonnegative neck. Both selected comparison members and parameters,
the entire original chords, and the original packet weight are retained.
The two independent relative parameters are not identified. -/
theorem selectedRelativeContinuation_fullEndpointCaps_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (Kfirst : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (Ksecond : Family G φ edge hRef Up hUp hR WB s axes Datum (!forward))
    (bfirst bsecond : HilbertParameters)
    (input output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart)
      (upperBrane edge hR s).support) :
    ∃ (n : ℕ) (ψminus ψplus : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n)
      Target (BoundaryCoordinates n) ∞),
      ∀ T ≥ (0 : ℝ), ∀ (c : HilbertParameters × HilbertParameters)
        (u : ContinuationStrip
          (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
          (lowerTrack G edge hRef Up hUp WB axes forward T)
          (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
        Nonempty (SameEndFullProductEndpointCaps WB forward u LowerFibre
          (upperBrane edge hR s).support ψminus ψplus
          (fun r ↦ compactClock forward T (stripParameter r)) (-T) (T + 1)) := by
  obtain ⟨n, ψminus, ψplus, hCaps⟩ :=
    selectedRoundTrip_fullEndpointCapCharts_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he Kfirst input output
  refine ⟨n, ψminus, ψplus, ?_⟩
  intro T hT c u
  have hExact := translatedData_exact_tails Kfirst.family Ksecond.family
    bfirst bsecond hT c
  refine hCaps Unit
    (fun _ ↦ translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
    (fun _ ↦ lowerTrack G edge hRef Up hUp WB axes forward T)
    (fun _ _ ↦ (upperBrane edge hR s).support)
    (fun _ r ↦ compactClock forward T (stripParameter r))
    (fun _ ↦ -T) (fun _ ↦ T + 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ () u
  · intro _
    filter_upwards [eventually_le_atBot (-T)] with r hr
    unfold ContinuationData.AgreesOnSlice
    exact ⟨hExact.hamiltonian r (Or.inl hr), hExact.complexStructure r (Or.inl hr)⟩
  · intro _
    filter_upwards [eventually_ge_atTop (T + 1)] with r hr
    unfold ContinuationData.AgreesOnSlice
    exact ⟨hExact.hamiltonian r (Or.inr hr), hExact.complexStructure r (Or.inr hr)⟩
  · intro _
    filter_upwards [eventually_le_atBot (-T)] with r hr
    change cobordismFixedBoundaryLower
        (PlanarGraphContinuation.height (WB).outgoingProfile (WB).incomingProfile
          (compactClock forward T (stripParameter r))) LowerFibre = _
    rw [compactClock_negative_tail forward hT hr]
    rfl
  · intro _
    filter_upwards [eventually_ge_atTop (T + 1)] with r hr
    change cobordismFixedBoundaryLower
        (PlanarGraphContinuation.height (WB).outgoingProfile (WB).incomingProfile
          (compactClock forward T (stripParameter r))) LowerFibre = _
    rw [compactClock_positive_tail forward hT hr]
    rfl
  · intro _
    exact lowerTrack_chordStart G edge hRef Up hUp WB axes forward T
  · intro _
    exact lowerTrack_chordFinish G edge hRef Up hUp WB axes forward T
  · intro _ _
    rfl
  · intro _ r hr
    exact compactClock_negative_tail forward hT hr
  · intro _ r hr
    exact compactClock_positive_tail forward hT hr

end NativeCylindricalSelectedComparison

end JainFirst.Pairwise
