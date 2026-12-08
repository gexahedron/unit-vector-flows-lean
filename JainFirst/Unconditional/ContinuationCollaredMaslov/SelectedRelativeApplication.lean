module

public import JainFirst.Unconditional.ContinuationCollaredMaslov.NativeSections
public import JainFirst.Unconditional.ContinuationCollaredMaslov.CappedMaslov
public import JainFirst.Unconditional.ContinuationCollaredClass.SelectedRelativeClassApplication
import all JainFirst.Pairwise.ContinuationChartCaps

/-!
# Geometric Maslov of the literal two-parameter relative continuation producer

One original endpoint chart pair is selected before either nonnegative neck,
both independent relative parameters and both actual solutions.  The two
comparison families and their original selected parameters remain fixed.
The literal `translatedData`, compact clocks and retained full-path caps
then identify the native geometric Maslov of every sufficiently late capped
difference with that of the original collared difference.

The character is the constructed native tangent character on the complete
ambient product, with its lower and upper labels retained.  This application
does not identify the two necks, the relative parameters or their interior
continuation data.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredMaslov

open Floer Floer.V4 Analysis _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.GraphTrace
  _root_.JainFirst.Pairwise.CylindricalGraphBraneAttachment
  _root_.JainFirst.Pairwise.NativeCylindricalOriginalEnds
  _root_.JainFirst.Pairwise.NativeCylindricalReindex _root_.JainFirst.Pairwise.NativeCylindricalGraph
  _root_.JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  _root_.JainFirst.Pairwise.NativeCylindricalSelectedComparison
  _root_.JainFirst.Pairwise.NativeRelativeContinuationMoving
  _root_.JainFirst.Pairwise.NativeContinuationBoundaryCollar
  Unconditional.ContinuationData Unconditional.ContinuationCollaredClass
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary
  Unconditional.CylindricalAlignedMembers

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
local notation "FixedUpper" => NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Labels" => stripLabels
  (cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre) FixedUpper
local notation "C" => originalCollaredNativeSections G φ edge hRef Up hUp hR WB axes s

/-- The literal translated relative producer has the geometric collared
Maslov identification for two independent nonnegative necks and independent
relative parameter pairs.  Both retained cap records use the original
common chart pair and the constructed native full-product character. -/
theorem selectedRelativeContinuation_geometricMaslov_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (Kfirst : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (Ksecond : Family G φ edge hRef Up hUp hR WB s axes Datum (!forward))
    (bfirst bsecond : HilbertParameters)
    (input output : HamiltonianChord Datum
      (Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack
        G edge hRef Up hUp WB axes forward chordStart) FixedUpper) :
    ∃ (n : ℕ) (ψminus ψplus : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n)
      Target (BoundaryCoordinates n) ∞),
      ∃ (_Gminus : CenteredBoundaryGeometry ψminus (output.val chordStart)
          (Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack
            G edge hRef Up hUp WB axes forward chordStart) FixedUpper)
        (_Gplus : CenteredBoundaryGeometry ψplus (input.val chordStart)
          (Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack
            G edge hRef Up hUp WB axes forward chordStart) FixedUpper),
      ∀ (T T' : ℝ) (hT : 0 ≤ T) (hT' : 0 ≤ T')
        (c d : HilbertParameters × HilbertParameters)
        (u : ContinuationStrip
          (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
          (lowerTrack G edge hRef Up hUp WB axes forward T)
          (fun _ ↦ FixedUpper) input.val output.val)
        (v : ContinuationStrip
          (translatedData Kfirst.family Ksecond.family bfirst bsecond T' d)
          (lowerTrack G edge hRef Up hUp WB axes forward T')
          (fun _ ↦ FixedUpper) input.val output.val),
        ∃ (capsU : SameEndFullProductEndpointCaps WB forward u LowerFibre FixedUpper
            ψminus ψplus (fun r ↦ compactClock forward T (stripParameter r)) (-T) (T + 1))
          (capsV : SameEndFullProductEndpointCaps WB forward v LowerFibre FixedUpper
            ψminus ψplus (fun r ↦ compactClock forward T' (stripParameter r)) (-T') (T' + 1)),
        ∃ (hSewnU : capsU.SewnReadbacks WB) (hSewnV : capsV.SewnReadbacks WB),
        let hPhysicalClock : ContDiff ℝ ∞
            (fun r : ℝ ↦ compactClock forward T (stripParameter r)) :=
          (contDiff_compactClock_stripParameter forward).comp (contDiff_const.prodMk contDiff_id)
        let hPhysicalClock' : ContDiff ℝ ∞
            (fun r : ℝ ↦ compactClock forward T' (stripParameter r)) :=
          (contDiff_compactClock_stripParameter forward).comp (contDiff_const.prodMk contDiff_id)
        ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
          ∃ hclosed : PolygonClass.boundary (X := TopCat.of Target) Labels
              ((capsU.cappedWindow WB hPhysicalClock
                  (fun _ ↦ rfl) (fun _ ↦ rfl) hSewnU j).polygonClass -
                (capsV.cappedWindow WB hPhysicalClock'
                  (fun _ ↦ rfl) (fun _ ↦ rfl) hSewnV k).polygonClass) = 0,
            (C).maslov
              ⟨(capsU.cappedWindow WB hPhysicalClock
                  (fun _ ↦ rfl) (fun _ ↦ rfl) hSewnU j).polygonClass -
                (capsV.cappedWindow WB hPhysicalClock'
                  (fun _ ↦ rfl) (fun _ ↦ rfl) hSewnV k).polygonClass, hclosed⟩ =
              (C).maslov (actualCollaredClosedDifference WB
                (continuous_relativeCompactClock forward hT)
                (continuous_relativeCompactClock forward hT') u v LowerFibre FixedUpper
                (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
                ((compactClock_chordStart forward T).trans (compactClock_chordStart forward T').symm)
                ((compactClock_chordFinish forward T).trans (compactClock_chordFinish forward T').symm)) := by
  obtain ⟨n, ψminus, ψplus, ⟨Gminus⟩, ⟨Gplus⟩, hCaps⟩ :=
    selectedRoundTrip_fullEndpointCapChartsWithGeometry_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he Kfirst input output
  have hAllCaps : ∀ (T : ℝ) (hT : 0 ≤ T) (c : HilbertParameters × HilbertParameters)
      (u : ContinuationStrip
        (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
        (lowerTrack G edge hRef Up hUp WB axes forward T)
        (fun _ ↦ FixedUpper) input.val output.val),
      Nonempty (SameEndFullProductEndpointCaps WB forward u LowerFibre FixedUpper
        ψminus ψplus (fun r ↦ compactClock forward T (stripParameter r)) (-T) (T + 1)) := by
    intro T hT c u
    have hExact := translatedData_exact_tails Kfirst.family Ksecond.family bfirst bsecond hT c
    refine hCaps Unit
      (fun _ ↦ translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
      (fun _ ↦ lowerTrack G edge hRef Up hUp WB axes forward T)
      (fun _ _ ↦ FixedUpper)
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
  refine ⟨n, ψminus, ψplus, Gminus, Gplus, fun T T' hT hT' c d u v ↦ ?_⟩
  obtain ⟨capsU⟩ := hAllCaps T hT c u
  obtain ⟨capsV⟩ := hAllCaps T' hT' d v
  have hMinus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) output
  have hPlus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) input
  let hSewnU := capsU.sewn_readbacks WB hMinus hPlus
    (lowerTrack_chordStart G edge hRef Up hUp WB axes forward T)
    (lowerTrack_chordFinish G edge hRef Up hUp WB axes forward T) rfl rfl
    (fun r hr ↦ compactClock_negative_tail forward hT hr)
    (fun r hr ↦ compactClock_positive_tail forward hT hr)
  let hSewnV := capsV.sewn_readbacks WB hMinus hPlus
    (lowerTrack_chordStart G edge hRef Up hUp WB axes forward T')
    (lowerTrack_chordFinish G edge hRef Up hUp WB axes forward T') rfl rfl
    (fun r hr ↦ compactClock_negative_tail forward hT' hr)
    (fun r hr ↦ compactClock_positive_tail forward hT' hr)
  have hStartU : compactClock forward T chordStart =
      Pairwise.NativeCylindricalSelectedComparison.movingBoundaryClock forward chordStart := by
    rw [compactClock_chordStart,
      Pairwise.NativeCylindricalSelectedComparison.movingBoundaryClock_chordStart]
  have hFinishU : compactClock forward T chordFinish =
      Pairwise.NativeCylindricalSelectedComparison.movingBoundaryClock forward chordStart := by
    rw [compactClock_chordFinish,
      Pairwise.NativeCylindricalSelectedComparison.movingBoundaryClock_chordStart]
  have hPhysicalClock : ContDiff ℝ ∞
      (fun r : ℝ ↦ compactClock forward T (stripParameter r)) :=
    (contDiff_compactClock_stripParameter forward).comp (contDiff_const.prodMk contDiff_id)
  have hPhysicalClock' : ContDiff ℝ ∞
      (fun r : ℝ ↦ compactClock forward T' (stripParameter r)) :=
    (contDiff_compactClock_stripParameter forward).comp (contDiff_const.prodMk contDiff_id)
  let Gm := Gminus.relabel (lowerTrack_chordStart G edge hRef Up hUp WB axes forward T).symm rfl
  let Gp := Gplus.relabel (lowerTrack_chordFinish G edge hRef Up hUp WB axes forward T).symm rfl
  refine ⟨capsU, capsV, hSewnU, hSewnV, ?_⟩
  exact relativeCappedWindows_geometricMaslov_eq_original WB C capsU capsV
    (continuous_relativeCompactClock forward hT) (continuous_relativeCompactClock forward hT')
    hPhysicalClock hPhysicalClock' hStartU hFinishU
    ((compactClock_chordStart forward T).trans (compactClock_chordStart forward T').symm)
    ((compactClock_chordFinish forward T).trans (compactClock_chordFinish forward T').symm)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hSewnU hSewnV
    (fun r hr ↦ compactClock_negative_tail forward hT hr)
    (fun r hr ↦ compactClock_positive_tail forward hT hr)
    (fun r hr ↦ compactClock_negative_tail forward hT' hr)
    (fun r hr ↦ compactClock_positive_tail forward hT' hr) Gm Gp hMinus hPlus

end JainFirst.Unconditional.ContinuationCollaredMaslov
