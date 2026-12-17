module

public import JainFirst.Pairwise.NativeContinuationEndpointCapsSelected
public import JainFirst.Pairwise.NativeContinuationEndpointCapsShear

/-!
# Full-product endpoint caps of the selected comparison

The cap remains a cap to the complete parametrized endpoint path after
straightening. Its raw radial map, its pushed map, and its original cut are
retained together, so area estimates can use the actual radial-cap limit.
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

section FullProduct

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR) (forward : Bool)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))
local notation "σ" => NativeCylindricalEdgeFirst.edgeForm ι
local notation "Point" => ℝ × ℝ

/-- A smooth cap joining two complete paths in the same fixed boundary
pair. Both vertical sides use the same endpoint flattening. -/
structure EndpointCapAtPaths (cap : Point → M) (endPath slice : ℝ → M)
    (L₀ L₁ : Set M) : Prop where
  smooth : ContMDiff 𝓘(ℝ, Point) I ∞ cap
  centre : ∀ t, cap (0, t) = endPath (Real.smoothTransition t)
  attaching : ∀ t, cap (1, t) = slice (Real.smoothTransition t)
  lower : ∀ r, cap (r, 0) ∈ L₀
  upper : ∀ r, cap (r, 1) ∈ L₁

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

/-- Both caps of the same original full-product strip. The raw caps and
the sheared caps use exactly the same chosen charts and cut sequences. -/
structure FullProductEndpointCaps where
  negativeCut : ℕ → ℝ
  positiveCut : ℕ → ℝ
  negative_tendsto : Tendsto negativeCut atTop atBot
  positive_tendsto : Tendsto positiveCut atTop atTop
  cuts : ∀ k, negativeCut k ≤ 0 ∧ 1 ≤ positiveCut k ∧ negativeCut k < positiveCut k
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
      (endpointShearedCap W (movingBoundaryClock forward chordStart)
        (stripChartCap ψminus (stripMap u.map) (negativeCut k)))
      (fun t ↦ planarGaugePullbackCenter W forward u.map (chordStart, chordParameter t))
      (fun t ↦ stripMap (planarGaugePullbackCenter W forward u.map) (negativeCut k, t))
      (cobordismFixedBoundaryLower W.outgoingProfile L) U
  positive_sheared : ∀ k,
    EndpointCapAtPaths
      (endpointShearedCap W (movingBoundaryClock forward chordFinish)
        (stripChartCap ψplus (stripMap u.map) (positiveCut k)))
      (fun t ↦ planarGaugePullbackCenter W forward u.map (chordFinish, chordParameter t))
      (fun t ↦ stripMap (planarGaugePullbackCenter W forward u.map) (positiveCut k, t))
      (cobordismFixedBoundaryLower W.outgoingProfile L) U
  negative_raw_area : Tendsto (fun k ↦ ∫ z in unitSquare,
    planeAreaDensity (σ).val (stripChartCap ψminus (stripMap u.map) (negativeCut k)) z)
    atTop (𝓝 0)
  positive_raw_area : Tendsto (fun k ↦ ∫ z in unitSquare,
    planeAreaDensity (σ).val (stripChartCap ψplus (stripMap u.map) (positiveCut k)) z)
    atTop (𝓝 0)

private theorem endpoint_flattened_time (t : ℝ) :
    (chordParameter (Real.smoothTransition t) : ℝ) = Real.smoothTransition t := by
  change (projIcc (0 : ℝ) 1 zero_le_one (Real.smoothTransition t) : ℝ) = _
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)

/-- Push the constructed original caps through the exact published
straightening. Neither the full end paths nor either cut is replaced. -/
theorem fullProductEndpointCaps_of_radial
    (hMinus : ∀ t, output t = output chordStart)
    (hPlus : ∀ t, input t = input chordStart)
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower (movingProfile W forward c) L)
    (hUpper : ∀ c, upper c = U)
    (hCaps : u.EndpointCapsAtCharts ψminus ψplus 0 1) :
    Nonempty (FullProductEndpointCaps W forward u L U ψminus ψplus) := by
  obtain ⟨a, b, ha, hb, hcuts, hrawMinus, hrawPlus, hareaMinus, hareaPlus⟩ := hCaps
  refine ⟨⟨a, b, ha, hb, hcuts, hrawMinus, hrawPlus, ?_, ?_, hareaMinus, hareaPlus⟩⟩
  · intro k
    have hclock : movingBoundaryClock forward (stripParameter (a k)) =
        movingBoundaryClock forward chordStart := by
      rw [movingBoundaryClock_nonpos forward (hcuts k).1, movingBoundaryClock_chordStart]
    refine ⟨contMDiff_endpointShearedCap W _ (hrawMinus k).smooth, ?_, ?_, ?_, ?_⟩
    · intro t
      rw [endpointShearedCap_zero W _ (hrawMinus k).centre]
      simpa only [endpoint_flattened_time] using endpointShearedPath_eq_pullback_end W forward u.map chordStart
        (fun τ ↦ (u.atOutput τ).trans (hMinus τ)) (chordParameter (Real.smoothTransition t))
    · intro t
      exact endpointShearedCap_one_eq_pullback W forward u.map hclock
        (hrawMinus k).attaching t
    · intro r
      exact endpointShearedCap_lower W forward chordStart L
        (fun q ↦ hLower chordStart ▸ (hrawMinus k).lower q) r
    · intro r
      exact endpointShearedCap_upper_mem W _
        (fun q ↦ hUpper chordStart ▸ (hrawMinus k).upper q) r
  · intro k
    have hclock : movingBoundaryClock forward (stripParameter (b k)) =
        movingBoundaryClock forward chordFinish := by
      rw [movingBoundaryClock_one_le forward (hcuts k).2.1, movingBoundaryClock_chordFinish]
    refine ⟨contMDiff_endpointShearedCap W _ (hrawPlus k).smooth, ?_, ?_, ?_, ?_⟩
    · intro t
      rw [endpointShearedCap_zero W _ (hrawPlus k).centre]
      simpa only [endpoint_flattened_time] using endpointShearedPath_eq_pullback_end W forward u.map chordFinish
        (fun τ ↦ (u.atInput τ).trans (hPlus τ)) (chordParameter (Real.smoothTransition t))
    · intro t
      exact endpointShearedCap_one_eq_pullback W forward u.map hclock
        (hrawPlus k).attaching t
    · intro r
      exact endpointShearedCap_lower W forward chordFinish L
        (fun q ↦ hLower chordFinish ▸ (hrawPlus k).lower q) r
    · intro r
      exact endpointShearedCap_upper_mem W _
        (fun q ↦ hUpper chordFinish ▸ (hrawPlus k).upper q) r

end FullProduct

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

/-- Complete geometric endpoint caps for every actual selected comparison
solution, at the same retained member and packet weight. The two charts
precede the auxiliary parameter and all solutions. -/
theorem selectedContinuation_fullEndpointCaps_of_originalPacketWeight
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
      ∀ (c : HilbertParameters)
        (u : ContinuationStrip (K.family.data c)
          (movingLowerTrack G edge hRef Up hUp WB axes forward)
          (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
        Nonempty (FullProductEndpointCaps WB forward u LowerFibre
          (upperBrane edge hR s).support ψminus ψplus) := by
  obtain ⟨n, ψminus, ψplus, hCaps⟩ :=
    selectedContinuation_endpointCapCharts_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he K input output
  refine ⟨n, ψminus, ψplus, fun c u ↦ ?_⟩
  exact fullProductEndpointCaps_of_radial WB forward u LowerFibre
    (upperBrane edge hR s).support ψminus ψplus
    (Native.Gluing.chord_constant_of_zeroHamiltonian Datum
      (retainedData_hamiltonian_zero hQ W s p b) output)
    (Native.Gluing.chord_constant_of_zeroHamiltonian Datum
      (retainedData_hamiltonian_zero hQ W s p b) input)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (hCaps c u)

end Selected

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
