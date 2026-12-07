module

public import JainFirst.Pairwise.NativeContinuationEndpointActualArea
public import JainFirst.Pairwise.NativeContinuationEndpointRelativeApplication

/-!
# Actual endpoint correction bounds on the retained selected families

The smooth chain is the canonical capped window of the same original
caps, charts and cuts. Its correction to the original physical strip plus
the actual lower collar is exactly negative-cap area minus positive-cap
area, and tends to zero. Any prescribed positive allowance precedes the
family parameters and every solution; the later cut index may depend on
the solution.

The relative application retains both original selected comparison
members and parameters and uses their literal two-independent-parameter
`translatedData` at every nonnegative neck. Its smooth physical clock is
derived from the published original tracks. No bound, integrability,
confinement or regularity premise is added to the selected-family inputs.
Whole-strip class invariance and a Maslov identification remain separate.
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
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    𝓘(ℝ, BoundaryCoordinates n)
    (CobordismFixedBoundaryAmbient (ι → UnitSphere)) (BoundaryCoordinates n) ∞}

/-- The actual correction of the same one-way capped-window chain tends
to zero on its original two exhausting cut sequences. -/
theorem FullProductEndpointCaps.chain_area_correction_tendsto
    (caps : FullProductEndpointCaps W forward u L U ψminus ψplus)
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower (movingProfile W forward c) L)
    (hUpper : ∀ c, upper c = U) (hSewn : caps.SewnReadbacks W)
    (hMinus : ∀ t, output t = output chordStart)
    (hPlus : ∀ t, input t = input chordStart) :
    Tendsto (fun k ↦
      (integrationIntCochain (σ).val).hom
          (caps.cappedWindow W hLower hUpper hSewn k).ambientChain -
        actualStripAndCollarArea W (movingBoundaryClock forward) u
          (caps.negativeCut k) (caps.positiveCut k)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro η hη
  filter_upwards [(caps.sewn_area_tendsto W hMinus hPlus).eventually
    (Iio_mem_nhds hη)] with k hk
  simpa only [dist_zero_right, Real.norm_eq_abs] using
    caps.abs_chain_area_correction_lt W hLower hUpper hSewn k hk

variable {clock : ChordInterval → ℝ} {cutMinus cutPlus : ℝ}

/-- The identical conclusion holds for the actual same-end relative
clock, keeping both sewn caps and the canonical smooth window unchanged. -/
theorem SameEndFullProductEndpointCaps.chain_area_correction_tendsto
    (caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      (fun r ↦ clock (stripParameter r)) cutMinus cutPlus)
    (hPhysicalClock : ContDiff ℝ ∞ (fun r : ℝ ↦ clock (stripParameter r)))
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    (hUpper : ∀ c, upper c = U) (hSewn : caps.SewnReadbacks W)
    (hMinus : ∀ t, output t = output chordStart)
    (hPlus : ∀ t, input t = input chordStart) :
    Tendsto (fun k ↦
      (integrationIntCochain (σ).val).hom
          (caps.cappedWindow W hPhysicalClock hLower hUpper hSewn k).ambientChain -
        actualStripAndCollarArea W clock u (caps.negativeCut k) (caps.positiveCut k))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro η hη
  filter_upwards [(caps.sewn_area_tendsto W hMinus hPlus).eventually
    (Iio_mem_nhds hη)] with k hk
  simpa only [dist_zero_right, Real.norm_eq_abs] using
    caps.abs_chain_area_correction_lt W hPhysicalClock hLower hUpper hSewn k hk

end OriginalCaps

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

/-- Original packet-weight data give an arbitrarily small actual endpoint
correction for every selected comparison strip. The cap readbacks and the
canonical chain refer to the identical original maps, charts and cuts. -/
theorem selectedContinuation_endpointCorrection_of_originalPacketWeight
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
          (∀ k, (integrationIntCochain (σ).val).hom
              (caps.cappedWindow WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k).ambientChain -
            actualStripAndCollarArea WB (movingBoundaryClock forward) u
              (caps.negativeCut k) (caps.positiveCut k) =
            caps.negativeSewnArea WB k - caps.positiveSewnArea WB k) ∧
          Tendsto (fun k ↦ (integrationIntCochain (σ).val).hom
              (caps.cappedWindow WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k).ambientChain -
            actualStripAndCollarArea WB (movingBoundaryClock forward) u
              (caps.negativeCut k) (caps.positiveCut k)) atTop (𝓝 0) ∧
          ∃ N : ℕ, ∀ k ≥ N,
            |(integrationIntCochain (σ).val).hom
                (caps.cappedWindow WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k).ambientChain -
              actualStripAndCollarArea WB (movingBoundaryClock forward) u
                (caps.negativeCut k) (caps.positiveCut k)| < η := by
  obtain ⟨n, ψminus, ψplus, hCaps⟩ :=
    selectedContinuation_smallSewnEndpointCaps_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he K input output
  refine ⟨n, ψminus, ψplus, ?_⟩
  intro η hη c u
  obtain ⟨caps, hSewn, _hCapArea, N, hSmall⟩ := hCaps η hη c u
  have hMinus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) output
  have hPlus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) input
  refine ⟨caps, hSewn, caps.actual_sewn_readbacks WB (fun _ ↦ rfl) hSewn,
    (fun k ↦ caps.chain_area_correction WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k),
    caps.chain_area_correction_tendsto WB (fun _ ↦ rfl) (fun _ ↦ rfl)
      hSewn hMinus hPlus, N, ?_⟩
  intro k hk
  exact caps.abs_chain_area_correction_lt WB (fun _ ↦ rfl) (fun _ ↦ rfl)
    hSewn k (hSmall k hk)

/-- The same uniform allowance applies to the actual original relative
family, at every nonnegative neck and both independent relative parameters.
The chosen comparison families, base parameters, packet weight and full
endpoint paths are retained. The canonical chain uses these exact caps. -/
theorem selectedRelativeContinuation_endpointCorrection_of_originalPacketWeight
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
          (∀ k, (integrationIntCochain (σ).val).hom
              (caps.cappedWindow WB hPhysicalClock (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k).
                ambientChain -
            actualStripAndCollarArea WB (compactClock forward T) u
              (caps.negativeCut k) (caps.positiveCut k) =
            caps.negativeSewnArea WB k - caps.positiveSewnArea WB k) ∧
          Tendsto (fun k ↦ (integrationIntCochain (σ).val).hom
              (caps.cappedWindow WB hPhysicalClock (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k).
                ambientChain -
            actualStripAndCollarArea WB (compactClock forward T) u
              (caps.negativeCut k) (caps.positiveCut k)) atTop (𝓝 0) ∧
          ∃ N : ℕ, ∀ k ≥ N,
            |(integrationIntCochain (σ).val).hom
                (caps.cappedWindow WB hPhysicalClock (fun _ ↦ rfl) (fun _ ↦ rfl) hSewn k).
                  ambientChain -
              actualStripAndCollarArea WB (compactClock forward T) u
                (caps.negativeCut k) (caps.positiveCut k)| < η := by
  obtain ⟨n, ψminus, ψplus, hCaps⟩ :=
    selectedRelativeContinuation_smallSewnEndpointCaps_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he Kfirst Ksecond bfirst bsecond input output
  refine ⟨n, ψminus, ψplus, ?_⟩
  intro η hη T hT c u
  dsimp only
  obtain ⟨caps, hSewn, _hCapArea, N, hSmall⟩ := hCaps η hη T hT c u
  have hStart : compactClock forward T chordStart = movingBoundaryClock forward chordStart := by
    rw [compactClock_chordStart, movingBoundaryClock_chordStart]
  have hFinish : compactClock forward T chordFinish = movingBoundaryClock forward chordStart := by
    rw [compactClock_chordFinish, movingBoundaryClock_chordStart]
  have hPhysicalClock : ContDiff ℝ ∞
      (fun r : ℝ ↦ compactClock forward T (stripParameter r)) :=
    (contDiff_compactClock_stripParameter forward).comp (contDiff_const.prodMk contDiff_id)
  have hMinus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) output
  have hPlus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) input
  refine ⟨caps, hSewn,
    caps.actual_sewn_readbacks WB (continuous_relativeCompactClock forward hT)
      hStart hFinish (fun _ ↦ rfl) hSewn,
    (fun k ↦ caps.chain_area_correction WB hPhysicalClock (fun _ ↦ rfl)
      (fun _ ↦ rfl) hSewn k),
    caps.chain_area_correction_tendsto WB hPhysicalClock (fun _ ↦ rfl)
      (fun _ ↦ rfl) hSewn hMinus hPlus, N, ?_⟩
  intro k hk
  exact caps.abs_chain_area_correction_lt WB hPhysicalClock (fun _ ↦ rfl) (fun _ ↦ rfl)
    hSewn k (hSmall k hk)

end SelectedFamilies

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
