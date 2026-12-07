module

public import JainFirst.Pairwise.NativeContinuationEndpointCapsFamily
public import JainFirst.Pairwise.NativeContinuationEndpointCapsApplication

/-!
# Full-path caps for arbitrary clocks with the same original ends

A round trip has equal end clocks. The general clock below is therefore
separate from the one-way comparison straightening. Its exact constant
tails may begin beyond any prescribed neck length. The raw caps and their
area limits are retained under the same pointwise endpoint shear.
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

section GeneralClock

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR) (forward : Bool)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))
local notation "σ" => NativeCylindricalEdgeFirst.edgeForm ι
local notation "Point" => ℝ × ℝ
local notation "endClock" => movingBoundaryClock forward chordStart

/-- The literal full-product physical pullback for an arbitrary clock.
Its values at the two ends are not forced to be different. -/
def endpointClockPullback (clock : ℝ → ℝ) (u : Point → M) (z : Point) : M :=
  endpointShearedPath W (clock z.1) (u z) z.2

omit [Fintype ι] in
/-- A constant tail makes the pushed cap attach to this exact clock's
physical pullback, using the same original cut and transverse flattening. -/
theorem endpointShearedCap_one_eq_clockPullback
    (clock : ℝ → ℝ) (u : Point → M) {a r : ℝ} {cap : Point → M}
    (hclock : clock a = r)
    (hcap : ∀ t, cap (1, t) = u (a, Real.smoothTransition t)) (t : ℝ) :
    endpointShearedCap W r cap (1, t) =
      endpointClockPullback W clock u (a, Real.smoothTransition t) := by
  simp only [endpointShearedCap, endpointClockPullback, hcap, hclock]

variable {K : ContinuationData (NativeCylindricalEdgeFirst.edgeForm ι)}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  (u : ContinuationStrip K lower upper input output)
  (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
  (U : Set (CobordismFixedBoundaryAmbient (ι → UnitSphere)))
  {n : ℕ} (ψminus ψplus : PartialDiffeomorph
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel ι)) 𝓘(ℝ, BoundaryCoordinates n)
    (CobordismFixedBoundaryAmbient (ι → UnitSphere)) (BoundaryCoordinates n) ∞)
  (clock : ℝ → ℝ) (cutMinus cutPlus : ℝ)

/-- Caps at equal original end clocks. Both full original paths, both
literal cuts, the raw caps and both raw area limits remain in the record. -/
structure SameEndFullProductEndpointCaps where
  negativeCut : ℕ → ℝ
  positiveCut : ℕ → ℝ
  negative_tendsto : Tendsto negativeCut atTop atBot
  positive_tendsto : Tendsto positiveCut atTop atTop
  cuts : ∀ k, negativeCut k ≤ cutMinus ∧ cutPlus ≤ positiveCut k ∧ negativeCut k < positiveCut k
  negative_raw : ∀ k,
    RadialEndpointCapAt («I» := I) (stripChartCap ψminus (stripMap u.map) (negativeCut k))
      (output chordStart) (fun t ↦ stripMap u.map (negativeCut k, t))
      (lower chordStart) (upper chordStart)
  positive_raw : ∀ k,
    RadialEndpointCapAt («I» := I) (stripChartCap ψplus (stripMap u.map) (positiveCut k))
      (input chordStart) (fun t ↦ stripMap u.map (positiveCut k, t))
      (lower chordFinish) (upper chordFinish)
  negative_sheared : ∀ k,
    EndpointCapAtPaths
      (endpointShearedCap W endClock
        (stripChartCap ψminus (stripMap u.map) (negativeCut k)))
      (fun t ↦ endpointShearedPath W endClock (output (chordParameter t)) t)
      (fun t ↦ endpointClockPullback W clock (stripMap u.map) (negativeCut k, t))
      (cobordismFixedBoundaryLower W.outgoingProfile L) U
  positive_sheared : ∀ k,
    EndpointCapAtPaths
      (endpointShearedCap W endClock
        (stripChartCap ψplus (stripMap u.map) (positiveCut k)))
      (fun t ↦ endpointShearedPath W endClock (input (chordParameter t)) t)
      (fun t ↦ endpointClockPullback W clock (stripMap u.map) (positiveCut k, t))
      (cobordismFixedBoundaryLower W.outgoingProfile L) U
  negative_raw_area : Tendsto (fun k ↦ ∫ z in unitSquare,
    planeAreaDensity (σ).val (stripChartCap ψminus (stripMap u.map) (negativeCut k)) z)
    atTop (𝓝 0)
  positive_raw_area : Tendsto (fun k ↦ ∫ z in unitSquare,
    planeAreaDensity (σ).val (stripChartCap ψplus (stripMap u.map) (positiveCut k)) z)
    atTop (𝓝 0)

/-- The same original end charts cap every exact-tail clock, with no bound
on the distance between its two tails. -/
theorem sameEndFullProductEndpointCaps_of_radial
    (hMinus : ∀ t, output t = output chordStart)
    (hPlus : ∀ t, input t = input chordStart)
    (hLowerMinus : lower chordStart =
      cobordismFixedBoundaryLower (movingProfile W forward chordStart) L)
    (hLowerPlus : lower chordFinish =
      cobordismFixedBoundaryLower (movingProfile W forward chordStart) L)
    (hUpperMinus : upper chordStart = U) (hUpperPlus : upper chordFinish = U)
    (hClockMinus : ∀ a ≤ cutMinus, clock a = endClock)
    (hClockPlus : ∀ a, cutPlus ≤ a → clock a = endClock)
    (hCaps : u.EndpointCapsAtCharts ψminus ψplus cutMinus cutPlus) :
    Nonempty (SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      clock cutMinus cutPlus) := by
  obtain ⟨a, b, ha, hb, hcuts, hrawMinus, hrawPlus, hareaMinus, hareaPlus⟩ := hCaps
  refine ⟨⟨a, b, ha, hb, hcuts, hrawMinus, hrawPlus, ?_, ?_, hareaMinus, hareaPlus⟩⟩
  · intro k
    refine ⟨contMDiff_endpointShearedCap W _ (hrawMinus k).smooth, ?_, ?_, ?_, ?_⟩
    · intro t
      change endpointShearedCap W endClock _ (0, t) =
        endpointShearedPath W endClock (output (chordParameter (Real.smoothTransition t)))
          (Real.smoothTransition t)
      rw [endpointShearedCap_zero W _ (hrawMinus k).centre,
        hMinus (chordParameter (Real.smoothTransition t))]
    · exact endpointShearedCap_one_eq_clockPullback W clock (stripMap u.map)
        (hClockMinus (a k) (hcuts k).1) (hrawMinus k).attaching
    · exact endpointShearedCap_lower W forward chordStart L
        (fun q ↦ hLowerMinus ▸ (hrawMinus k).lower q)
    · exact endpointShearedCap_upper_mem W _
        (fun q ↦ hUpperMinus ▸ (hrawMinus k).upper q)
  · intro k
    refine ⟨contMDiff_endpointShearedCap W _ (hrawPlus k).smooth, ?_, ?_, ?_, ?_⟩
    · intro t
      change endpointShearedCap W endClock _ (0, t) =
        endpointShearedPath W endClock (input (chordParameter (Real.smoothTransition t)))
          (Real.smoothTransition t)
      rw [endpointShearedCap_zero W _ (hrawPlus k).centre,
        hPlus (chordParameter (Real.smoothTransition t))]
    · exact endpointShearedCap_one_eq_clockPullback W clock (stripMap u.map)
        (hClockPlus (b k) (hcuts k).2.1) (hrawPlus k).attaching
    · exact endpointShearedCap_lower W forward chordStart L
        (fun q ↦ hLowerPlus ▸ (hrawPlus k).lower q)
    · exact endpointShearedCap_upper_mem W _
        (fun q ↦ hUpperPlus ▸ (hrawPlus k).upper q)

end GeneralClock

section Family

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR) (forward : Bool)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))
local notation "σ" => NativeCylindricalEdgeFirst.edgeForm ι
local notation "endClock" => movingBoundaryClock forward chordStart

/-- One chart pair works for every same-endpoint family and arbitrary
neck-dependent clocks and thresholds. Data and clock readbacks are kept
explicit so that no actual relative-homotopy producer is silently replaced. -/
def SameEndFullProductCapCharts (A : StripData σ)
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere))) (U : Set M)
    (input output : C(ChordInterval, M)) : Prop :=
  ∃ (n : ℕ) (ψminus ψplus : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n)
    M (BoundaryCoordinates n) ∞),
    ∀ (P : Type) (data : P → ContinuationData σ)
      (lower upper : P → ChordInterval → Set M)
      (clock : P → ℝ → ℝ) (cutMinus cutPlus : P → ℝ),
      (∀ p, ∀ᶠ r in atBot, (data p).AgreesOnSlice A r) →
      (∀ p, ∀ᶠ r in atTop, (data p).AgreesOnSlice A r) →
      (∀ p, ∀ᶠ r in atBot, lower p (stripParameter r) =
        cobordismFixedBoundaryLower (movingProfile W forward chordStart) L) →
      (∀ p, ∀ᶠ r in atTop, lower p (stripParameter r) =
        cobordismFixedBoundaryLower (movingProfile W forward chordStart) L) →
      (∀ p, lower p chordStart =
        cobordismFixedBoundaryLower (movingProfile W forward chordStart) L) →
      (∀ p, lower p chordFinish =
        cobordismFixedBoundaryLower (movingProfile W forward chordStart) L) →
      (∀ p c, upper p c = U) →
      (∀ p a, a ≤ cutMinus p → clock p a = endClock) →
      (∀ p a, cutPlus p ≤ a → clock p a = endClock) →
      ∀ (p : P) (u : ContinuationStrip (data p) (lower p) (upper p) input output),
        Nonempty (SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
          (clock p) (cutMinus p) (cutPlus p))

/-- Promote the already fixed raw chart family to the exact full-path
caps for every equal-end clock. -/
theorem sameEndFullProductCapCharts_of_radialCharts
    (A : StripData σ) (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (U : Set M) (input output : C(ChordInterval, M))
    (hMinus : ∀ t, output t = output chordStart)
    (hPlus : ∀ t, input t = input chordStart)
    (hCharts : SameEndpointCapCharts A
      (cobordismFixedBoundaryLower (movingProfile W forward chordStart) L) U input output) :
    SameEndFullProductCapCharts W forward A L U input output := by
  obtain ⟨n, ψminus, ψplus, hCaps⟩ := hCharts
  refine ⟨n, ψminus, ψplus, ?_⟩
  intro P data lower upper clock cutMinus cutPlus hdataMinus hdataPlus
    hlowerMinus hlowerPlus hlowerMinusEnd hlowerPlusEnd hupper hclockMinus hclockPlus p u
  exact sameEndFullProductEndpointCaps_of_radial W forward u L U ψminus ψplus
    (clock p) (cutMinus p) (cutPlus p) hMinus hPlus
    (hlowerMinusEnd p) (hlowerPlusEnd p) (hupper p chordStart) (hupper p chordFinish)
    (hclockMinus p) (hclockPlus p)
    (hCaps P data lower upper hdataMinus hdataPlus hlowerMinus hlowerPlus
      hlowerMinusEnd hlowerPlusEnd hupper p (cutMinus p) (cutPlus p) u)

end Family

section SelectedRoundTrip

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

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

/-- The actual selected packet supplies one chart pair for the full-path
endpoint caps of every round-trip family retaining those exact endpoints.
The original datum, full chords and weight are unchanged for all necks. -/
theorem selectedRoundTrip_fullEndpointCapCharts_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (input output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart)
      (upperBrane edge hR s).support) :
    SameEndFullProductCapCharts WB forward Datum LowerFibre
      (upperBrane edge hR s).support input.val output.val := by
  exact sameEndFullProductCapCharts_of_radialCharts WB forward Datum LowerFibre
    (upperBrane edge hR s).support input.val output.val
    (Native.Gluing.chord_constant_of_zeroHamiltonian Datum
      (retainedData_hamiltonian_zero hQ W s p b) output)
    (Native.Gluing.chord_constant_of_zeroHamiltonian Datum
      (retainedData_hamiltonian_zero hQ W s p b) input)
    (selectedRoundTrip_endpointCapCharts_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he K input output)

end SelectedRoundTrip

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
