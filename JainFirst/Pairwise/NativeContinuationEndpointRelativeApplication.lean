module

public import JainFirst.Pairwise.NativeContinuationEndpointActualChainApplication

/-!
# Actual endpoint caps and smooth relative chains for the selected families

These are the paper-facing applications of the original cap charts, literal
collar readbacks and common smooth finite window. Each returned capped
window is identified, field by field, with the same caps and physical
window. Its `polygonClass_eq_ofChains` theorem gives the actual smooth
ambient chain and labelled sides; `polygonClass_boundary` cancels the two
internal seams and retains the complete two cap-centre paths.

The relative statement uses the published two-independent-parameter
`translatedData`, both original selected comparison parameters, all
nonnegative necks and both directions. The original packet weight and
full chords are unchanged. The chart pair precedes every area allowance,
neck, relative parameter and solution. The later cut index may depend on
the solution. No collared Maslov or geometric index identity is asserted.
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
local notation "FixedLower" => cobordismFixedBoundaryLower
  (NativeCylindricalTestWindow.outgoingProfile (WB)) LowerFibre
local notation "FixedUpper" =>
  NativeInterface.V2.BraneData.support (upperBrane edge hR s)

/-- The selected one-way comparison has actual full-product sewn caps and
an explicitly identified smooth cap-window chain at every retained cut.
The same caps attach to the same original collared square and have
arbitrarily small summed absolute signed area. -/
theorem selectedContinuation_actualCappedWindows_of_originalPacketWeight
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
          caps.SewnReadbacks WB ∧
          ActualSewnCapReadbacks
            (actualCollaredSquare WB (continuous_movingBoundaryClock forward) u
              LowerFibre (fun _ ↦ rfl))
            caps.negativeCut caps.positiveCut
            (fun k ↦ endpointSewnCap WB (movingBoundaryClock forward chordStart)
              (stripChartCap ψminus (stripMap u.map) (caps.negativeCut k)))
            (fun k ↦ endpointSewnCap WB (movingBoundaryClock forward chordFinish)
              (stripChartCap ψplus (stripMap u.map) (caps.positiveCut k)))
            FixedLower FixedUpper ∧
          Tendsto (fun k ↦ |caps.negativeSewnArea WB k| + |caps.positiveSewnArea WB k|)
            atTop (𝓝 0) ∧
          (∃ N : ℕ, ∀ k ≥ N,
            |caps.negativeSewnArea WB k| + |caps.positiveSewnArea WB k| < η) ∧
          ∀ k, ∃ C : SmoothCappedWindow I (stripLabels FixedLower FixedUpper),
            C.negative = endpointSewnCap WB (movingBoundaryClock forward chordStart)
                (stripChartCap ψminus (stripMap u.map) (caps.negativeCut k)) ∧
            C.window = actualSewnWindow WB (movingBoundaryClock forward) u
                (caps.negativeCut k) (caps.positiveCut k) ∧
            C.positive = endpointSewnCap WB (movingBoundaryClock forward chordFinish)
                (stripChartCap ψplus (stripMap u.map) (caps.positiveCut k)) := by
  obtain ⟨n, ψminus, ψplus, hCaps⟩ :=
    selectedContinuation_smallSewnEndpointCaps_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he K input output
  refine ⟨n, ψminus, ψplus, ?_⟩
  intro η hη c u
  obtain ⟨caps, hSewn, hArea, hSmall⟩ := hCaps η hη c u
  refine ⟨caps, hSewn, caps.actual_sewn_readbacks WB (fun _ ↦ rfl) hSewn,
    hArea, hSmall, ?_⟩
  intro k
  exact ⟨caps.cappedWindow WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k, rfl, rfl, rfl⟩

/-- The exact relative two-parameter producer supplies the same actual
caps, collar and smooth relative-chain pieces at every nonnegative neck.
All clock and label identifications are derived from that producer; no
new smoothness, endpoint, chain or area hypothesis is introduced. -/
theorem selectedRelativeContinuation_actualCappedWindows_of_originalPacketWeight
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
        ∃ caps : SameEndFullProductEndpointCaps WB forward u LowerFibre FixedUpper
          ψminus ψplus (fun r ↦ compactClock forward T (stripParameter r)) (-T) (T + 1),
          caps.SewnReadbacks WB ∧
          ActualSewnCapReadbacks
            (actualCollaredSquare WB (continuous_relativeCompactClock forward hT) u
              LowerFibre (fun _ ↦ rfl))
            caps.negativeCut caps.positiveCut
            (fun k ↦ endpointSewnCap WB (movingBoundaryClock forward chordStart)
              (stripChartCap ψminus (stripMap u.map) (caps.negativeCut k)))
            (fun k ↦ endpointSewnCap WB (movingBoundaryClock forward chordStart)
              (stripChartCap ψplus (stripMap u.map) (caps.positiveCut k)))
            FixedLower FixedUpper ∧
          Tendsto (fun k ↦ |caps.negativeSewnArea WB k| + |caps.positiveSewnArea WB k|)
            atTop (𝓝 0) ∧
          (∃ N : ℕ, ∀ k ≥ N,
            |caps.negativeSewnArea WB k| + |caps.positiveSewnArea WB k| < η) ∧
          ∀ k, ∃ C : SmoothCappedWindow I (stripLabels FixedLower FixedUpper),
            C.negative = endpointSewnCap WB (movingBoundaryClock forward chordStart)
                (stripChartCap ψminus (stripMap u.map) (caps.negativeCut k)) ∧
            C.window = actualSewnWindow WB (compactClock forward T) u
                (caps.negativeCut k) (caps.positiveCut k) ∧
            C.positive = endpointSewnCap WB (movingBoundaryClock forward chordStart)
                (stripChartCap ψplus (stripMap u.map) (caps.positiveCut k)) := by
  obtain ⟨n, ψminus, ψplus, hCaps⟩ :=
    selectedRelativeContinuation_smallSewnEndpointCaps_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he Kfirst Ksecond bfirst bsecond input output
  refine ⟨n, ψminus, ψplus, ?_⟩
  intro η hη T hT c u
  obtain ⟨caps, hSewn, hArea, hSmall⟩ := hCaps η hη T hT c u
  have hStart : compactClock forward T chordStart = movingBoundaryClock forward chordStart := by
    rw [compactClock_chordStart, movingBoundaryClock_chordStart]
  have hFinish : compactClock forward T chordFinish = movingBoundaryClock forward chordStart := by
    rw [compactClock_chordFinish, movingBoundaryClock_chordStart]
  have hPhysicalClock : ContDiff ℝ ∞
      (fun r : ℝ ↦ compactClock forward T (stripParameter r)) :=
    (contDiff_compactClock_stripParameter forward).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨caps, hSewn,
    caps.actual_sewn_readbacks WB (continuous_relativeCompactClock forward hT)
      hStart hFinish (fun _ ↦ rfl) hSewn, hArea, hSmall, ?_⟩
  intro k
  exact ⟨caps.cappedWindow WB hPhysicalClock (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k,
    rfl, rfl, rfl⟩

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
