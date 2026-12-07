module

public import JainFirst.Pairwise.NativeContinuationEndpointSewnArea

/-!
# Small sewn caps on the original selected comparison

The existing endpoint-cap record carries the same raw maps, charts and cuts.
This file applies the added-band construction to those literal raw caps. Both
full sewn paths use the same explicit transverse parameter, and their full
product areas tend to zero without changing the selected datum or weight.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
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

section OriginalCaps

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))
local notation "σ" => NativeCylindricalEdgeFirst.edgeForm ι

variable {forward : Bool} {K : ContinuationData (NativeCylindricalEdgeFirst.edgeForm ι)}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {u : ContinuationStrip K lower upper input output}
  {L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere))}
  {U : Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {n : ℕ} {ψminus ψplus : PartialDiffeomorph
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel ι)) 𝓘(ℝ, BoundaryCoordinates n)
    (CobordismFixedBoundaryAmbient (ι → UnitSphere)) (BoundaryCoordinates n) ∞}

/-- The two complete sewn-path readbacks of the same original raw caps.
Both original full end maps and both actual finite-cut slices are retained. -/
def FullProductEndpointCaps.SewnReadbacks
    (caps : FullProductEndpointCaps W forward u L U ψminus ψplus) : Prop :=
  (∀ k, SewnEndpointCapAtPaths
    (endpointSewnCap W (movingBoundaryClock forward chordStart)
      (stripChartCap ψminus (stripMap u.map) (caps.negativeCut k)))
    (endpointSewnPath W (movingBoundaryClock forward chordStart)
      (fun t ↦ u.map (chordStart, chordParameter t)))
    (endpointSewnPath W (movingBoundaryClock forward (stripParameter (caps.negativeCut k)))
      (fun t ↦ stripMap u.map (caps.negativeCut k, t)))
    (cobordismFixedBoundaryLower W.outgoingProfile L) U) ∧
  (∀ k, SewnEndpointCapAtPaths
    (endpointSewnCap W (movingBoundaryClock forward chordFinish)
      (stripChartCap ψplus (stripMap u.map) (caps.positiveCut k)))
    (endpointSewnPath W (movingBoundaryClock forward chordFinish)
      (fun t ↦ u.map (chordFinish, chordParameter t)))
    (endpointSewnPath W (movingBoundaryClock forward (stripParameter (caps.positiveCut k)))
      (fun t ↦ stripMap u.map (caps.positiveCut k, t)))
    (cobordismFixedBoundaryLower W.outgoingProfile L) U)

/-- The literal original end labels supply the sewn-cap construction on
both retained sequences. No charts or cut sequences are chosen again. -/
theorem FullProductEndpointCaps.sewn_readbacks
    (caps : FullProductEndpointCaps W forward u L U ψminus ψplus)
    (hMinus : ∀ t, output t = output chordStart)
    (hPlus : ∀ t, input t = input chordStart)
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower (movingProfile W forward c) L)
    (hUpper : ∀ c, upper c = U) : caps.SewnReadbacks W := by
  constructor
  · intro k
    have hclock : movingBoundaryClock forward (stripParameter (caps.negativeCut k)) =
        movingBoundaryClock forward chordStart := by
      rw [movingBoundaryClock_nonpos forward (caps.cuts k).1, movingBoundaryClock_chordStart]
    rw [hclock]
    refine sewnEndpointCapAtPaths_stripChartCap W
      (movingBoundaryClock forward chordStart) ψminus (stripMap u.map)
      (caps.negativeCut k) (x := output chordStart) L U ?_ ?_
    · simpa only [hLower chordStart, hUpper chordStart, movingProfile] using caps.negative_raw k
    · intro t
      exact (u.atOutput (chordParameter t)).trans (hMinus (chordParameter t))
  · intro k
    have hclock : movingBoundaryClock forward (stripParameter (caps.positiveCut k)) =
        movingBoundaryClock forward chordFinish := by
      rw [movingBoundaryClock_one_le forward (caps.cuts k).2.1, movingBoundaryClock_chordFinish]
    rw [hclock]
    refine sewnEndpointCapAtPaths_stripChartCap W
      (movingBoundaryClock forward chordFinish) ψplus (stripMap u.map)
      (caps.positiveCut k) (x := input chordStart) L U ?_ ?_
    · simpa only [hLower chordFinish, hUpper chordFinish, movingProfile] using caps.positive_raw k
    · intro t
      exact (u.atInput (chordParameter t)).trans (hPlus (chordParameter t))

/-- Full native area of the negative sewn cap on the original chosen cut. -/
def FullProductEndpointCaps.negativeSewnArea
    (caps : FullProductEndpointCaps W forward u L U ψminus ψplus) (k : ℕ) : ℝ :=
  ∫ z in unitSquare, planeAreaDensity (σ).val
    (endpointSewnCap W (movingBoundaryClock forward chordStart)
      (stripChartCap ψminus (stripMap u.map) (caps.negativeCut k))) z

/-- Full native area of the positive sewn cap on its original chosen cut. -/
def FullProductEndpointCaps.positiveSewnArea
    (caps : FullProductEndpointCaps W forward u L U ψminus ψplus) (k : ℕ) : ℝ :=
  ∫ z in unitSquare, planeAreaDensity (σ).val
    (endpointSewnCap W (movingBoundaryClock forward chordFinish)
      (stripChartCap ψplus (stripMap u.map) (caps.positiveCut k))) z

/-- The sum of the two absolute sewn-cap areas tends to zero on the same
original sequences. The raw chart caps discharge their transverse plateaus. -/
theorem FullProductEndpointCaps.sewn_area_tendsto
    (caps : FullProductEndpointCaps W forward u L U ψminus ψplus)
    (hMinus : ∀ t, output t = output chordStart)
    (hPlus : ∀ t, input t = input chordStart) :
    Tendsto (fun k ↦ |caps.negativeSewnArea W k| + |caps.positiveSewnArea W k|)
      atTop (𝓝 0) := by
  have hm := tendsto_area_endpointSewnCap_atOutput W u.map
    (fun t ↦ (u.atOutput t).trans (hMinus t)) caps.negative_tendsto
    caps.negative_raw
    (fun k ↦ stripChartCap_lower_transverse_plateau ψminus (stripMap u.map) (caps.negativeCut k))
    caps.negative_raw_area (movingBoundaryClock forward chordStart)
  have hp := tendsto_area_endpointSewnCap_atInput W u.map
    (fun t ↦ (u.atInput t).trans (hPlus t)) caps.positive_tendsto
    caps.positive_raw
    (fun k ↦ stripChartCap_lower_transverse_plateau ψplus (stripMap u.map) (caps.positiveCut k))
    caps.positive_raw_area (movingBoundaryClock forward chordFinish)
  simpa only [negativeSewnArea, positiveSewnArea, abs_zero, zero_add] using hm.abs.add hp.abs

/-- Any positive allowance applies to the actual sewn caps after a later
index; a solution-independent cut threshold is not asserted. -/
theorem FullProductEndpointCaps.exists_small_sewn_area_cuts
    (caps : FullProductEndpointCaps W forward u L U ψminus ψplus)
    (hMinus : ∀ t, output t = output chordStart)
    (hPlus : ∀ t, input t = input chordStart) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ k ≥ N, |caps.negativeSewnArea W k| + |caps.positiveSewnArea W k| < η :=
  eventually_atTop.1 ((caps.sewn_area_tendsto W hMinus hPlus).eventually (Iio_mem_nhds hη))

end OriginalCaps

section Selected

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

/-- The actual selected comparison has smooth full-product sewn caps with
arbitrarily small summed area. The original packet, weight, full paths,
charts and exhausting raw-cap sequences are retained in both directions. -/
theorem selectedContinuation_smallSewnEndpointCaps_of_originalPacketWeight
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
          caps.SewnReadbacks WB ∧
          Tendsto (fun k ↦ |caps.negativeSewnArea WB k| + |caps.positiveSewnArea WB k|)
            atTop (𝓝 0) ∧
          ∃ N : ℕ, ∀ k ≥ N,
            |caps.negativeSewnArea WB k| + |caps.positiveSewnArea WB k| < η := by
  obtain ⟨n, ψminus, ψplus, hCaps⟩ :=
    selectedContinuation_fullEndpointCaps_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he K input output
  refine ⟨n, ψminus, ψplus, ?_⟩
  intro η hη c u
  obtain ⟨caps⟩ := hCaps c u
  have hMinus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) output
  have hPlus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) input
  exact ⟨caps, caps.sewn_readbacks WB hMinus hPlus (fun _ ↦ rfl) (fun _ ↦ rfl),
    caps.sewn_area_tendsto WB hMinus hPlus,
    caps.exists_small_sewn_area_cuts WB hMinus hPlus hη⟩

end Selected

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
