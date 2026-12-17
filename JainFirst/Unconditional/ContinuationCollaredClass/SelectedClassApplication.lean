module

public import JainFirst.Unconditional.ContinuationCollaredClass.ClassIdentification
public import JainFirst.Unconditional.ContinuationCollaredClass.RetainedCharts

/-!
# Cut-independent classes for the original selected continuation maps

The original-packet endpoint producer is called once. Its two charts and
their geometry precede every auxiliary parameter and every solution. Each
actual solution then retains one full-product cap record; its literal sewn
windows have one eventual integral class. No second chart or cap selection
is identified with the first choice.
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

/-- The literal original-packet continuation maps admit one pair of
retained endpoint charts and, for every actual solution, one actual cap
record whose late capped windows have equal integral classes. The datum,
packet weight, full chords and all endpoint sewing paths are unchanged. -/
theorem selectedContinuation_cutIndependentCappedWindows_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (input : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordFinish)
      (upperBrane edge hR s).support)
    (output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart)
      (upperBrane edge hR s).support) :
    ∃ (n : ℕ) (ψminus ψplus : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n)
      Target (BoundaryCoordinates n) ∞),
      ∃ (_Gminus : CenteredBoundaryGeometry ψminus (output.val chordStart)
          (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart)
          (upperBrane edge hR s).support)
        (_Gplus : CenteredBoundaryGeometry ψplus (input.val chordStart)
          (movingLowerTrack G edge hRef Up hUp WB axes forward chordFinish)
          (upperBrane edge hR s).support),
      ∀ (c : HilbertParameters)
        (u : ContinuationStrip (K.family.data c)
          (movingLowerTrack G edge hRef Up hUp WB axes forward)
          (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
        ∃ caps : FullProductEndpointCaps WB forward u LowerFibre
          (upperBrane edge hR s).support ψminus ψplus,
        ∃ hSewn : caps.SewnReadbacks WB,
        ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
          (caps.cappedWindow WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn j).polygonClass =
            (caps.cappedWindow WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k).polygonClass := by
  obtain ⟨n,ψminus,ψplus,⟨Gminus⟩,⟨Gplus⟩,hCaps⟩ :=
    selectedContinuation_fullEndpointCapsWithGeometry_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he K input output
  refine ⟨n,ψminus,ψplus,Gminus,Gplus,fun c u ↦ ?_⟩
  obtain ⟨caps⟩ := hCaps c u
  have hMinus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) output
  have hPlus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) input
  let hSewn := caps.sewn_readbacks WB hMinus hPlus (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨caps,hSewn,?_⟩
  exact caps.eventually_cappedWindow_class_eq WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn
    Gminus Gplus hMinus hPlus

/-- The actual original-packet construction identifies every late capped
window with the SAME original unflattened collar and its two explicit full
end-path correction chains. The endpoint geometry and cap records are
selected once in their original quantifier order. -/
theorem selectedContinuation_collaredClassIdentification_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (input : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordFinish)
      (upperBrane edge hR s).support)
    (output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart)
      (upperBrane edge hR s).support) :
    ∃ (n : ℕ) (ψminus ψplus : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n)
      Target (BoundaryCoordinates n) ∞),
      ∃ (_Gminus : CenteredBoundaryGeometry ψminus (output.val chordStart)
          (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart)
          (upperBrane edge hR s).support)
        (_Gplus : CenteredBoundaryGeometry ψplus (input.val chordStart)
          (movingLowerTrack G edge hRef Up hUp WB axes forward chordFinish)
          (upperBrane edge hR s).support),
      ∀ (c : HilbertParameters)
        (u : ContinuationStrip (K.family.data c)
          (movingLowerTrack G edge hRef Up hUp WB axes forward)
          (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
        ∃ caps : FullProductEndpointCaps WB forward u LowerFibre
          (upperBrane edge hR s).support ψminus ψplus,
        ∃ hSewn : caps.SewnReadbacks WB,
        ∃ N : ℕ, ∀ k ≥ N,
          (caps.cappedWindow WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k).polygonClass =
            actualCollaredClass WB (continuous_movingBoundaryClock forward) u
              LowerFibre (upperBrane edge hR s).support (fun _ ↦ rfl) (fun _ ↦ rfl) +
            actualCollarEndCorrection WB (continuous_movingBoundaryClock forward) u
              LowerFibre (upperBrane edge hR s).support (fun _ ↦ rfl) (fun _ ↦ rfl) 1 -
            actualCollarEndCorrection WB (continuous_movingBoundaryClock forward) u
              LowerFibre (upperBrane edge hR s).support (fun _ ↦ rfl) (fun _ ↦ rfl) 0 := by
  obtain ⟨n,ψminus,ψplus,⟨Gminus⟩,⟨Gplus⟩,hCaps⟩ :=
    selectedContinuation_fullEndpointCapsWithGeometry_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he K input output
  refine ⟨n,ψminus,ψplus,Gminus,Gplus,fun c u ↦ ?_⟩
  obtain ⟨caps⟩ := hCaps c u
  have hMinus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) output
  have hPlus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) input
  let hSewn := caps.sewn_readbacks WB hMinus hPlus (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨caps,hSewn,?_⟩
  exact caps.eventually_cappedWindow_class_identification WB
    (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn Gminus Gplus hMinus hPlus

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
