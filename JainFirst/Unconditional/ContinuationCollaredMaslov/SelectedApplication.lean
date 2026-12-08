module

public import JainFirst.Unconditional.ContinuationCollaredMaslov.NativeSections
public import JainFirst.Unconditional.ContinuationCollaredMaslov.CappedMaslov
public import JainFirst.Unconditional.ContinuationCollaredClass.SelectedClassApplication

/-!
# The geometric Maslov of the original selected continuation strips

The original packet supplies one endpoint chart pair before the auxiliary
parameters.  The native determinant character is constructed on the exact
fixed lower and upper branes before any solution.  For any two solutions
with the same full ends, arbitrary late cuts of their retained cap records
evaluate to the same geometric integer as their original collared difference.
The interior auxiliary parameters are independent.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredMaslov

open Floer Floer.V4 Analysis _root_.JainFirst.Pairwise Pairwise.GraphTrace
  Pairwise.CylindricalGraphBraneAttachment Pairwise.NativeCylindricalOriginalEnds
  Pairwise.NativeCylindricalReindex Pairwise.NativeCylindricalGraph
  Pairwise.NativeCylindricalCommonWeightPicker Pairwise.NativeCylindricalSelectedComparison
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

/-- The actual selected one-way families, in both directions, satisfy the
geometric Maslov identification with one original endpoint chart pair.
Neither the full tangent character nor the equality of closed classes is
an input, and the two auxiliary parameters and late cut indices vary independently. -/
theorem selectedContinuation_geometricMaslov_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (input : HamiltonianChord Datum
      (Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB axes forward chordFinish) FixedUpper)
    (output : HamiltonianChord Datum
      (Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper) :
    ∃ (n : ℕ) (ψminus ψplus : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n)
      Target (BoundaryCoordinates n) ∞),
      ∃ (_Gminus : CenteredBoundaryGeometry ψminus (output.val chordStart)
          (Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper)
        (_Gplus : CenteredBoundaryGeometry ψplus (input.val chordStart)
          (Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB axes forward chordFinish) FixedUpper),
      ∀ (c d : HilbertParameters)
        (u : ContinuationStrip (K.family.data c)
          (Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB axes forward)
          (fun _ ↦ FixedUpper) input.val output.val)
        (v : ContinuationStrip (K.family.data d)
          (Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB axes forward)
          (fun _ ↦ FixedUpper) input.val output.val),
        ∃ (capsU : FullProductEndpointCaps WB forward u LowerFibre FixedUpper ψminus ψplus)
          (capsV : FullProductEndpointCaps WB forward v LowerFibre FixedUpper ψminus ψplus),
        ∃ (hSewnU : capsU.SewnReadbacks WB) (hSewnV : capsV.SewnReadbacks WB),
        ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
          ∃ hclosed : PolygonClass.boundary (X := TopCat.of Target) Labels
              ((capsU.cappedWindow WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewnU j).polygonClass -
                (capsV.cappedWindow WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewnV k).polygonClass) = 0,
            (C).maslov
              ⟨(capsU.cappedWindow WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewnU j).polygonClass -
                (capsV.cappedWindow WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewnV k).polygonClass, hclosed⟩ =
              (C).maslov (actualCollaredClosedDifference WB
                (continuous_movingBoundaryClock forward) (continuous_movingBoundaryClock forward)
                u v LowerFibre FixedUpper
                (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl) := by
  obtain ⟨n, ψminus, ψplus, ⟨Gminus⟩, ⟨Gplus⟩, hCaps⟩ :=
    selectedContinuation_fullEndpointCapsWithGeometry_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he K input output
  refine ⟨n, ψminus, ψplus, Gminus, Gplus, fun c d u v ↦ ?_⟩
  obtain ⟨capsU⟩ := hCaps c u
  obtain ⟨capsV⟩ := hCaps d v
  have hMinus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) output
  have hPlus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) input
  let hSewnU := capsU.sewn_readbacks WB hMinus hPlus (fun _ ↦ rfl) (fun _ ↦ rfl)
  let hSewnV := capsV.sewn_readbacks WB hMinus hPlus (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨capsU, capsV, hSewnU, hSewnV, ?_⟩
  exact cappedWindows_geometricMaslov_eq_original WB C capsU capsV
    (fun _ ↦ rfl) (fun _ ↦ rfl) hSewnU hSewnV Gminus Gplus hMinus hPlus

end JainFirst.Unconditional.ContinuationCollaredMaslov
