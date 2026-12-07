module

public import JainFirst.Pairwise.NativeContinuationEndpointRelativeCaps
public import JainFirst.Pairwise.NativeContinuationEndpointSewnArea

/-!
# Sewn endpoint caps for the same relative continuation strip

The cap's raw charts and exhausting cuts remain unchanged. The sewn cap
adjoins the actual lower band to that raw cap, retaining the full compact
factor and the common transverse parameter. Both original ends use the
starting clock. Their signed native areas tend to zero on those same cuts;
no area, confinement or newly selected decay estimate is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis Unconditional.ContinuationData
  GraphTrace CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds
  NativeCylindricalReindex NativeCylindricalGraph NativeCylindricalCommonWeightPicker
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary
  Unconditional.CylindricalAlignedMembers NativeRelativeContinuationMoving

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4200000

section OriginalCaps

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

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
  {clock : ℝ → ℝ} {cutMinus cutPlus : ℝ}

/-- Full sewn endpoint and finite-cut paths, on the very same raw caps.
The physical clock at each retained cut is exposed rather than replaced
by a different one-way comparison clock. -/
def SameEndFullProductEndpointCaps.SewnReadbacks
    (caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      clock cutMinus cutPlus) : Prop :=
  (∀ k, SewnEndpointCapAtPaths
    (endpointSewnCap W (movingBoundaryClock forward chordStart)
      (stripChartCap ψminus (stripMap u.map) (caps.negativeCut k)))
    (endpointSewnPath W (movingBoundaryClock forward chordStart)
      (fun t ↦ u.map (chordStart, chordParameter t)))
    (endpointSewnPath W (clock (caps.negativeCut k))
      (fun t ↦ stripMap u.map (caps.negativeCut k, t)))
    (cobordismFixedBoundaryLower W.outgoingProfile L) U) ∧
  (∀ k, SewnEndpointCapAtPaths
    (endpointSewnCap W (movingBoundaryClock forward chordStart)
      (stripChartCap ψplus (stripMap u.map) (caps.positiveCut k)))
    (endpointSewnPath W (movingBoundaryClock forward chordStart)
      (fun t ↦ u.map (chordFinish, chordParameter t)))
    (endpointSewnPath W (clock (caps.positiveCut k))
      (fun t ↦ stripMap u.map (caps.positiveCut k, t)))
    (cobordismFixedBoundaryLower W.outgoingProfile L) U)

/-- The literal endpoint labels and tail-clock identities attach both sewn
caps. No assertion about a middle track, cap area or replacement chart is
needed for these original endpoint constructions. -/
theorem SameEndFullProductEndpointCaps.sewn_readbacks
    (caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      clock cutMinus cutPlus)
    (hMinus : ∀ t, output t = output chordStart)
    (hPlus : ∀ t, input t = input chordStart)
    (hLowerMinus : lower chordStart =
      cobordismFixedBoundaryLower (movingProfile W forward chordStart) L)
    (hLowerPlus : lower chordFinish =
      cobordismFixedBoundaryLower (movingProfile W forward chordStart) L)
    (hUpperMinus : upper chordStart = U) (hUpperPlus : upper chordFinish = U)
    (hClockMinus : ∀ a ≤ cutMinus, clock a = movingBoundaryClock forward chordStart)
    (hClockPlus : ∀ a, cutPlus ≤ a → clock a = movingBoundaryClock forward chordStart) :
    caps.SewnReadbacks W := by
  constructor
  · intro k
    rw [hClockMinus (caps.negativeCut k) (caps.cuts k).1]
    refine sewnEndpointCapAtPaths_stripChartCap W
      (movingBoundaryClock forward chordStart) ψminus (stripMap u.map)
      (caps.negativeCut k) (x := output chordStart) L U ?_ ?_
    · simpa only [hLowerMinus, hUpperMinus, movingProfile] using caps.negative_raw k
    · intro t
      exact (u.atOutput (chordParameter t)).trans (hMinus (chordParameter t))
  · intro k
    rw [hClockPlus (caps.positiveCut k) (caps.cuts k).2.1]
    refine sewnEndpointCapAtPaths_stripChartCap W
      (movingBoundaryClock forward chordStart) ψplus (stripMap u.map)
      (caps.positiveCut k) (x := input chordStart) L U ?_ ?_
    · simpa only [hLowerPlus, hUpperPlus, movingProfile] using caps.positive_raw k
    · intro t
      exact (u.atInput (chordParameter t)).trans (hPlus (chordParameter t))

/-- Native full-product area of the negative sewn cap on its retained cut. -/
def SameEndFullProductEndpointCaps.negativeSewnArea
    (caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      clock cutMinus cutPlus) (k : ℕ) : ℝ :=
  ∫ z in unitSquare, planeAreaDensity (σ).val
    (endpointSewnCap W (movingBoundaryClock forward chordStart)
      (stripChartCap ψminus (stripMap u.map) (caps.negativeCut k))) z

/-- The positive sewn cap uses the same starting clock as the negative cap. -/
def SameEndFullProductEndpointCaps.positiveSewnArea
    (caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      clock cutMinus cutPlus) (k : ℕ) : ℝ :=
  ∫ z in unitSquare, planeAreaDensity (σ).val
    (endpointSewnCap W (movingBoundaryClock forward chordStart)
      (stripChartCap ψplus (stripMap u.map) (caps.positiveCut k))) z

/-- Both sewn-cap areas tend to zero on the same original raw-cap cuts.
The original raw chart caps themselves supply the transverse plateaus. -/
theorem SameEndFullProductEndpointCaps.sewn_area_tendsto
    (caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      clock cutMinus cutPlus)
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
    caps.positive_raw_area (movingBoundaryClock forward chordStart)
  simpa only [negativeSewnArea, positiveSewnArea, abs_zero, zero_add] using hm.abs.add hp.abs

/-- Every prescribed allowance holds after a solution-dependent later cut
index in the same exhausting sequences. -/
theorem SameEndFullProductEndpointCaps.exists_small_sewn_area_cuts
    (caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      clock cutMinus cutPlus)
    (hMinus : ∀ t, output t = output chordStart)
    (hPlus : ∀ t, input t = input chordStart) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ k ≥ N,
      |caps.negativeSewnArea W k| + |caps.positiveSewnArea W k| < η :=
  eventually_atTop.1 ((caps.sewn_area_tendsto W hMinus hPlus).eventually (Iio_mem_nhds hη))

end OriginalCaps

section SelectedRelative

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

/-- The exact two-independent-parameter relative family has full-product
sewn caps with vanishing summed absolute signed areas at every nonnegative
neck. One original chart pair precedes the allowance, neck, both relative
parameters and every native strip, with no weight or endpoint reselection. -/
theorem selectedRelativeContinuation_smallSewnEndpointCaps_of_originalPacketWeight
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
      ∀ η > (0 : ℝ), ∀ T ≥ (0 : ℝ), ∀ (c : HilbertParameters × HilbertParameters)
        (u : ContinuationStrip
          (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
          (lowerTrack G edge hRef Up hUp WB axes forward T)
          (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
        ∃ caps : SameEndFullProductEndpointCaps WB forward u LowerFibre
          (upperBrane edge hR s).support ψminus ψplus
          (fun r ↦ compactClock forward T (stripParameter r)) (-T) (T + 1),
          caps.SewnReadbacks WB ∧
          Tendsto (fun k ↦ |caps.negativeSewnArea WB k| + |caps.positiveSewnArea WB k|)
            atTop (𝓝 0) ∧
          ∃ N : ℕ, ∀ k ≥ N,
            |caps.negativeSewnArea WB k| + |caps.positiveSewnArea WB k| < η := by
  obtain ⟨n, ψminus, ψplus, hCaps⟩ :=
    selectedRelativeContinuation_fullEndpointCaps_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he Kfirst Ksecond bfirst bsecond input output
  refine ⟨n, ψminus, ψplus, ?_⟩
  intro η hη T hT c u
  obtain ⟨caps⟩ := hCaps T hT c u
  have hMinus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) output
  have hPlus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) input
  refine ⟨caps, ?_, caps.sewn_area_tendsto WB hMinus hPlus,
    caps.exists_small_sewn_area_cuts WB hMinus hPlus hη⟩
  exact caps.sewn_readbacks WB hMinus hPlus
    (lowerTrack_chordStart G edge hRef Up hUp WB axes forward T)
    (lowerTrack_chordFinish G edge hRef Up hUp WB axes forward T) rfl rfl
    (fun r hr ↦ compactClock_negative_tail forward hT hr)
    (fun r hr ↦ compactClock_positive_tail forward hT hr)

end SelectedRelative

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
