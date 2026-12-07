module

public import JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaBranes
public import JainFirst.Pairwise.NativeContinuationEndpointActualAreaApplication

/-!
# Invariant area correction on the original selected continuation families

The invariant native area of the same capped relative class differs from the
original physical strip plus full-product collar by exactly the two retained
cap areas. It has the established zero-correction limit and arbitrary eventual
allowance. All geometric inputs of the area evaluator come from the actual
native branes; no smooth-lift, isotropy or area-equality premise is added.

The original charts precede the allowance, neck, both relative parameters and
solution. The canonical cap and chain witnesses are exactly those returned by
the established endpoint construction, at the same original packet weight.
This does not identify classes at distinct cuts or their whole-strip limit.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis Unconditional.ContinuationData
  GraphTrace CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds
  NativeCylindricalReindex NativeCylindricalGraph NativeCylindricalCommonWeightPicker
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary
  Unconditional.CylindricalAlignedMembers NativeRelativeContinuationMoving
  NativeContinuationBoundaryCollar NativeContinuationEndpointChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4200000

section SelectedFamilies

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "σ" => NativeCylindricalEdgeFirst.edgeForm RD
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
local notation "FixedLower" => cobordismFixedBoundaryLower
  (NativeCylindricalTestWindow.outgoingProfile (WB)) LowerFibre
local notation "FixedUpper" =>
  NativeInterface.V2.BraneData.support (upperBrane edge hR s)

/-- Original packet-weight data give an arbitrarily small invariant-area
correction for every selected comparison strip. The cap readbacks and the
canonical chain refer to the identical original maps, charts and cuts. -/
theorem selectedContinuation_invariantAreaCorrection_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (input : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordFinish) FixedUpper)
    (output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper) :
    ∃ (n : ℕ) (ψminus ψplus : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n)
      Target (BoundaryCoordinates n) ∞),
      ∀ η > (0 : ℝ), ∀ (c : HilbertParameters)
        (u : ContinuationStrip (K.family.data c)
          (movingLowerTrack G edge hRef Up hUp WB axes forward)
          (fun _ ↦ FixedUpper) input.val output.val),
        ∃ caps : FullProductEndpointCaps WB forward u LowerFibre FixedUpper ψminus ψplus,
          ∃ hSewn : caps.SewnReadbacks WB,
          ActualSewnCapReadbacks
            (actualCollaredSquare WB (continuous_movingBoundaryClock forward) u
              LowerFibre (fun _ ↦ rfl))
            caps.negativeCut caps.positiveCut
            (fun k ↦ endpointSewnCap WB (movingBoundaryClock forward chordStart)
              (stripChartCap ψminus (stripMap u.map) (caps.negativeCut k)))
            (fun k ↦ endpointSewnCap WB (movingBoundaryClock forward chordFinish)
              (stripChartCap ψplus (stripMap u.map) (caps.positiveCut k)))
            FixedLower FixedUpper ∧
          (∀ k, fixedBoundaryArea G φ edge hRef Up hUp WB s axes
              (caps.cappedWindow WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k).polygonClass -
            actualStripAndCollarArea WB (movingBoundaryClock forward) u
              (caps.negativeCut k) (caps.positiveCut k) =
            caps.negativeSewnArea WB k - caps.positiveSewnArea WB k) ∧
          Tendsto (fun k ↦ fixedBoundaryArea G φ edge hRef Up hUp WB s axes
              (caps.cappedWindow WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k).polygonClass -
            actualStripAndCollarArea WB (movingBoundaryClock forward) u
              (caps.negativeCut k) (caps.positiveCut k)) atTop (𝓝 0) ∧
          ∃ N : ℕ, ∀ k ≥ N,
            |fixedBoundaryArea G φ edge hRef Up hUp WB s axes
                (caps.cappedWindow WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k).polygonClass -
              actualStripAndCollarArea WB (movingBoundaryClock forward) u
                (caps.negativeCut k) (caps.positiveCut k)| < η := by
  obtain ⟨n, ψminus, ψplus, hCaps⟩ :=
    selectedContinuation_endpointCorrection_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he K input output
  refine ⟨n, ψminus, ψplus, ?_⟩
  intro η hη c u
  obtain ⟨caps, hSewn, hReadbacks, hArea, hLimit, N, hN⟩ := hCaps η hη c u
  have hClass (k : ℕ) :=
    fixedBoundaryArea_polygonClass_eq G φ edge hRef Up hUp WB s axes
      (caps.cappedWindow WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k)
  refine ⟨caps, hSewn, hReadbacks, ?_, ?_, N, ?_⟩
  · intro k
    rw [hClass k]
    exact hArea k
  · simpa only [hClass] using hLimit
  · intro k hk
    rw [hClass k]
    exact hN k hk

/-- The same invariant-area allowance applies to the actual original relative
family, at every nonnegative neck and both independent relative parameters.
The chosen comparison families, base parameters, packet weight and full
endpoint paths are retained. The canonical chain uses these exact caps. -/
theorem selectedRelativeContinuation_invariantAreaCorrection_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (Kfirst : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (Ksecond : Family G φ edge hRef Up hUp hR WB s axes Datum (!forward))
    (bfirst bsecond : HilbertParameters)
    (input output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper) :
    ∃ (n : ℕ) (ψminus ψplus : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n)
      Target (BoundaryCoordinates n) ∞),
      ∀ η > (0 : ℝ), ∀ (T : ℝ) (hT : 0 ≤ T), ∀ (c : HilbertParameters × HilbertParameters)
        (u : ContinuationStrip
          (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
          (lowerTrack G edge hRef Up hUp WB axes forward T)
          (fun _ ↦ FixedUpper) input.val output.val),
        let hPhysicalClock : ContDiff ℝ ∞
            (fun r : ℝ ↦ compactClock forward T (stripParameter r)) :=
          (contDiff_compactClock_stripParameter forward).comp
            (contDiff_const.prodMk contDiff_id)
        ∃ caps : SameEndFullProductEndpointCaps WB forward u LowerFibre FixedUpper
          ψminus ψplus (fun r ↦ compactClock forward T (stripParameter r)) (-T) (T + 1),
          ∃ hSewn : caps.SewnReadbacks WB,
          ActualSewnCapReadbacks
            (actualCollaredSquare WB (continuous_relativeCompactClock forward hT) u
              LowerFibre (fun _ ↦ rfl))
            caps.negativeCut caps.positiveCut
            (fun k ↦ endpointSewnCap WB (movingBoundaryClock forward chordStart)
              (stripChartCap ψminus (stripMap u.map) (caps.negativeCut k)))
            (fun k ↦ endpointSewnCap WB (movingBoundaryClock forward chordStart)
              (stripChartCap ψplus (stripMap u.map) (caps.positiveCut k)))
            FixedLower FixedUpper ∧
          (∀ k, fixedBoundaryArea G φ edge hRef Up hUp WB s axes
              (caps.cappedWindow WB hPhysicalClock (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k).polygonClass -
            actualStripAndCollarArea WB (compactClock forward T) u
              (caps.negativeCut k) (caps.positiveCut k) =
            caps.negativeSewnArea WB k - caps.positiveSewnArea WB k) ∧
          Tendsto (fun k ↦ fixedBoundaryArea G φ edge hRef Up hUp WB s axes
              (caps.cappedWindow WB hPhysicalClock (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k).polygonClass -
            actualStripAndCollarArea WB (compactClock forward T) u
              (caps.negativeCut k) (caps.positiveCut k)) atTop (𝓝 0) ∧
          ∃ N : ℕ, ∀ k ≥ N,
            |fixedBoundaryArea G φ edge hRef Up hUp WB s axes
                (caps.cappedWindow WB hPhysicalClock (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k).polygonClass -
              actualStripAndCollarArea WB (compactClock forward T) u
                (caps.negativeCut k) (caps.positiveCut k)| < η := by
  obtain ⟨n, ψminus, ψplus, hCaps⟩ :=
    selectedRelativeContinuation_endpointCorrection_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he Kfirst Ksecond bfirst bsecond input output
  refine ⟨n, ψminus, ψplus, ?_⟩
  intro η hη T hT c u
  dsimp only
  let hPhysicalClock : ContDiff ℝ ∞
      (fun r : ℝ ↦ compactClock forward T (stripParameter r)) :=
    (contDiff_compactClock_stripParameter forward).comp
      (contDiff_const.prodMk contDiff_id)
  obtain ⟨caps, hSewn, hReadbacks, hArea, hLimit, N, hN⟩ := hCaps η hη T hT c u
  have hClass (k : ℕ) :=
    fixedBoundaryArea_polygonClass_eq G φ edge hRef Up hUp WB s axes
      (caps.cappedWindow WB hPhysicalClock (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k)
  refine ⟨caps, hSewn, hReadbacks, ?_, ?_, N, ?_⟩
  · intro k
    rw [hClass k]
    exact hArea k
  · simpa only [hClass] using hLimit
  · intro k hk
    rw [hClass k]
    exact hN k hk

end SelectedFamilies

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
