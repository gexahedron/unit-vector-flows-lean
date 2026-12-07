module

public import JainFirst.Pairwise.NativeContinuationEndpointAreaFamily

/-!
# Small endpoint caps at the original selected packet and weight

These are the paper-facing entry points. The existing original packet weight
supplies the endpoint charts and rates. There is no separate cap, area, decay,
or confinement hypothesis. The same full paths and original endpoints are
retained for both comparison directions and all exact-tail round-trip families.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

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

/-- For the actual selected comparison, charts precede every requested area
allowance, auxiliary parameter and solution. The caps use the original packet,
weight, full product and complete sheared endpoint paths. -/
theorem selectedContinuation_smallEndpointCaps_of_originalPacketWeight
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
      ∀ η > (0 : ℝ), ∀ (c : HilbertParameters)
        (u : ContinuationStrip (K.family.data c)
          (movingLowerTrack G edge hRef Up hUp WB axes forward)
          (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
        ∃ caps : FullProductEndpointCaps WB forward u LowerFibre
          (upperBrane edge hR s).support ψminus ψplus,
          ∃ N : ℕ, ∀ k ≥ N,
            |caps.negativeArea WB k| + |caps.positiveArea WB k| < η := by
  obtain ⟨n, ψminus, ψplus, hCaps⟩ :=
    selectedContinuation_fullEndpointCaps_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he K input output
  refine ⟨n, ψminus, ψplus, ?_⟩
  intro η hη c u
  obtain ⟨caps⟩ := hCaps c u
  refine ⟨caps, caps.exists_small_area_cuts WB ?_ ?_ hη⟩
  · exact Native.Gluing.chord_constant_of_zeroHamiltonian Datum
      (retainedData_hamiltonian_zero hQ W s p b) output
  · exact Native.Gluing.chord_constant_of_zeroHamiltonian Datum
      (retainedData_hamiltonian_zero hQ W s p b) input

/-- The original selected packet also supplies arbitrarily small caps for
every same-endpoint exact-tail family, uniformly in its neck parameters. The
actual family-to-clock attachment remains explicit in the quantified result. -/
theorem selectedRoundTrip_smallEndpointCapCharts_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (input output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart)
      (upperBrane edge hR s).support) :
    SmallSameEndFullProductCapCharts WB forward Datum LowerFibre
      (upperBrane edge hR s).support input.val output.val := by
  exact smallSameEndFullProductCapCharts_of_caps WB forward Datum LowerFibre
    (upperBrane edge hR s).support input.val output.val
    (Native.Gluing.chord_constant_of_zeroHamiltonian Datum
      (retainedData_hamiltonian_zero hQ W s p b) output)
    (Native.Gluing.chord_constant_of_zeroHamiltonian Datum
      (retainedData_hamiltonian_zero hQ W s p b) input)
    (selectedRoundTrip_fullEndpointCapCharts_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he K input output)

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
