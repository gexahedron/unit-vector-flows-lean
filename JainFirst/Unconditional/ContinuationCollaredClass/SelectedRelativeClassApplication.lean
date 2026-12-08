module

public import JainFirst.Unconditional.ContinuationCollaredClass.ClassIdentification
public import JainFirst.Unconditional.ContinuationCollaredClass.RetainedCharts
public import JainFirst.Pairwise.NativeContinuationEndpointRelativeCaps
public import JainFirst.Pairwise.NativeContinuationEndpointRelativeSewn
public import JainFirst.Pairwise.NativeContinuationEndpointRelativeApplication
import all JainFirst.Pairwise.ContinuationChartCaps

/-!
# The collared class of the literal two-parameter relative producer

The two supplied comparison families and their original selected parameters
are retained. The charts are chosen once before the neck, both independent
relative parameters and every solution. Exact tails of `translatedData` and
the literal `compactClock` discharge the whole-strip comparison hypotheses.

This is an application to the published relative producer. It does not
construct the separately owned original selected-family contract or identify
the two comparison or relative parameters.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Unconditional.ContinuationCollaredClass
open Floer Floer.V4 Analysis Unconditional.ContinuationData
  GraphTrace CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds
  NativeCylindricalReindex NativeCylindricalGraph NativeCylindricalCommonWeightPicker
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary
  Unconditional.CylindricalAlignedMembers NativeRelativeContinuationMoving
  NativeContinuationBoundaryCollar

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

/-- Every actual strip of the literal translated relative producer has
the original collared class with the exact two full end corrections. One
original chart pair precedes all nonnegative necks and both relative parameters. -/
theorem selectedRelativeContinuation_collaredClassIdentification_of_originalPacketWeight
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
      ∃ (_Gminus : CenteredBoundaryGeometry ψminus (output.val chordStart)
          (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper)
        (_Gplus : CenteredBoundaryGeometry ψplus (input.val chordStart)
          (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper),
      ∀ (T : ℝ) (hT : 0 ≤ T) (c : HilbertParameters × HilbertParameters)
        (u : ContinuationStrip
          (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
          (lowerTrack G edge hRef Up hUp WB axes forward T)
          (fun _ ↦ FixedUpper) input.val output.val),
        ∃ caps : SameEndFullProductEndpointCaps WB forward u LowerFibre FixedUpper
          ψminus ψplus (fun r ↦ compactClock forward T (stripParameter r)) (-T) (T + 1),
        ∃ hSewn : caps.SewnReadbacks WB,
        let hPhysicalClock : ContDiff ℝ ∞
            (fun r : ℝ ↦ compactClock forward T (stripParameter r)) :=
          (contDiff_compactClock_stripParameter forward).comp (contDiff_const.prodMk contDiff_id)
        ∃ N : ℕ, ∀ k ≥ N,
          (caps.cappedWindow WB hPhysicalClock (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k).polygonClass =
            actualCollaredClass WB (continuous_relativeCompactClock forward hT) u
              LowerFibre FixedUpper (fun _ ↦ rfl) (fun _ ↦ rfl) +
            actualCollarEndCorrection WB (continuous_relativeCompactClock forward hT) u
              LowerFibre FixedUpper (fun _ ↦ rfl) (fun _ ↦ rfl) 1 -
            actualCollarEndCorrection WB (continuous_relativeCompactClock forward hT) u
              LowerFibre FixedUpper (fun _ ↦ rfl) (fun _ ↦ rfl) 0 := by
  obtain ⟨n,ψminus,ψplus,⟨Gminus⟩,⟨Gplus⟩,hCaps⟩ :=
    selectedRoundTrip_fullEndpointCapChartsWithGeometry_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he Kfirst input output
  refine ⟨n,ψminus,ψplus,Gminus,Gplus,fun T hT c u ↦ ?_⟩
  have hExact := translatedData_exact_tails Kfirst.family Ksecond.family
    bfirst bsecond hT c
  have hExists : Nonempty (SameEndFullProductEndpointCaps WB forward u LowerFibre FixedUpper
      ψminus ψplus (fun r ↦ compactClock forward T (stripParameter r)) (-T) (T + 1)) := by
    refine hCaps Unit
      (fun _ ↦ translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
      (fun _ ↦ lowerTrack G edge hRef Up hUp WB axes forward T)
      (fun _ _ ↦ FixedUpper)
      (fun _ r ↦ compactClock forward T (stripParameter r))
      (fun _ ↦ -T) (fun _ ↦ T + 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ () u
    · intro _
      filter_upwards [eventually_le_atBot (-T)] with r hr
      unfold ContinuationData.AgreesOnSlice
      exact ⟨hExact.hamiltonian r (Or.inl hr),hExact.complexStructure r (Or.inl hr)⟩
    · intro _
      filter_upwards [eventually_ge_atTop (T + 1)] with r hr
      unfold ContinuationData.AgreesOnSlice
      exact ⟨hExact.hamiltonian r (Or.inr hr),hExact.complexStructure r (Or.inr hr)⟩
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
  obtain ⟨caps⟩ := hExists
  have hMinus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) output
  have hPlus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) input
  let hSewn := caps.sewn_readbacks WB hMinus hPlus
    (lowerTrack_chordStart G edge hRef Up hUp WB axes forward T)
    (lowerTrack_chordFinish G edge hRef Up hUp WB axes forward T) rfl rfl
    (fun r hr ↦ compactClock_negative_tail forward hT hr)
    (fun r hr ↦ compactClock_positive_tail forward hT hr)
  have hStart : compactClock forward T chordStart = movingBoundaryClock forward chordStart := by
    rw [compactClock_chordStart,movingBoundaryClock_chordStart]
  have hFinish : compactClock forward T chordFinish = movingBoundaryClock forward chordStart := by
    rw [compactClock_chordFinish,movingBoundaryClock_chordStart]
  have hPhysicalClock : ContDiff ℝ ∞
      (fun r : ℝ ↦ compactClock forward T (stripParameter r)) :=
    (contDiff_compactClock_stripParameter forward).comp (contDiff_const.prodMk contDiff_id)
  let Gm := Gminus.relabel (lowerTrack_chordStart G edge hRef Up hUp WB axes forward T).symm rfl
  let Gp := Gplus.relabel (lowerTrack_chordFinish G edge hRef Up hUp WB axes forward T).symm rfl
  refine ⟨caps,hSewn,?_⟩
  exact caps.eventually_cappedWindow_class_identification WB
    (continuous_relativeCompactClock forward hT) hPhysicalClock hStart hFinish
    (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn
    (fun r hr ↦ compactClock_negative_tail forward hT hr)
    (fun r hr ↦ compactClock_positive_tail forward hT hr) Gm Gp hMinus hPlus

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
