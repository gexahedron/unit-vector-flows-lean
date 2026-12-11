module

public import JainFirst.Unconditional.CylindricalContinuationEnergy.Bounds

/-!
# The common original cylindrical continuation energy bound

A single constant covers both selected comparison directions and both
relative round trips. It is chosen before complete endpoint chords,
solutions, allowed auxiliary parameters and all nonnegative neck lengths.
The degree is the original signed graph evaluation of the same physical
collared strip. No regularity or index attachment is used by this estimate.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Interval Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.CylindricalContinuationEnergy
open JainFirst.Unconditional.ContinuationCollaredAreaDegree
open JainFirst.Unconditional.ContinuationCollaredClass
open GraphTrace CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds
  NativeCylindricalReindex NativeCylindricalGraph NativeCylindricalCommonWeightPicker
  NativeCylindricalSelectedComparison NativeRelativeContinuationMoving
  NativeContinuationBoundaryCollar NativeCylindricalBroken.Characters
open JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "IA" => (ModelWithCorners.prod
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
local notation "P₀" => originalHeightData hRef Up hUp axes (∅, false)
local notation "LowerFibre" => compactSupport edge (originalMovedLower G hRef Up hUp axes)
local notation "Upper" => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "Labels" => stripLabels
  (cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre) Upper
local notation "FixedUpper" => NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "hW" => contDiff_cylindricalTestProfile
  (NativeCylindricalTestWindow.H WB) (NativeCylindricalTestWindow.C WB + 1)
local notation "σ" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hUpper" => upperBrane_support edge hR s

local instance paperEnergyTraceCharts :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance paperEnergyTraceManifold :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local notation "area" => (JainFirst.Unconditional.CrossBlock.pairArea RD
  (lowerEmbedding G φ edge P₀ (profile := NativeCylindricalTestWindow.outgoingProfile WB) hW)
  (upperEmbedding edge hR s)
  (L₀ := cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre)
  (L₁ := Upper)
  (lowerEmbedding_range G φ edge P₀ (profile := NativeCylindricalTestWindow.outgoingProfile WB) hW)
  (upperEmbedding_range edge hR s)
  (lowerEmbedding_isLagrangian G φ edge P₀
    (profile := NativeCylindricalTestWindow.outgoingProfile WB) hW)
  (upperEmbedding_isLagrangian edge hR s) :
  PolygonClass (TopCat.of Target) Labels →ₗ[ℤ] ℝ)

local notation "ev" => (movingEvaluation G φ edge (chordTimeOneHomeomorph P₀
  (sphereProductForm_isSymplectic (Dart E)))
  (chordTimeOneHomotopic P₀ (sphereProductForm_isSymplectic (Dart E)))
  hR (Fact.out (p := R < 1 / 8)) s (NativeCylindricalTestWindow.outgoingProfile WB) :
  PolygonClass (TopCat.of Target) Labels →ₗ[ℤ] (E → ℤ))

/-- **Uniform energy for the original cylindrical comparison problems.**
One nonnegative constant works for both one-way directions and their
original relative homotopies at every nonnegative round-trip neck.
The two prescribed balls need not be compact; their radii precede the
choice of the constant, and every full endpoint pair is included. -/
theorem exists_common_cylindrical_continuation_energy_bound
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s)
    (K : ∀ forward : Bool, Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (selectedParameter : Bool → HilbertParameters)
    {rOne rRelative : ℝ} (hrOne : 0 ≤ rOne) (hrRelative : 0 ≤ rRelative) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (forward : Bool)
        (input : HamiltonianChord Datum
          (movingLowerTrack G edge hRef Up hUp WB axes forward chordFinish) FixedUpper)
        (output : HamiltonianChord Datum
          (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper)
        (c : HilbertParameters), c ∈ closedBall 0 rOne →
        ∀ (u : ContinuationStrip ((K forward).family.data c)
          (movingLowerTrack G edge hRef Up hUp WB axes forward)
          (fun _ ↦ FixedUpper) input.val output.val),
          u.energy ≤ (2 * Real.pi) * ((∑ e : E,
            ev (actualCollaredClass WB (continuous_movingBoundaryClock forward) u
              LowerFibre Upper (fun _ ↦ rfl) (fun _ ↦ hUpper)) e : ℤ) : ℝ) + C) ∧
      (∀ (forward : Bool)
        (input output : HamiltonianChord Datum
          (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper)
        (T : ℝ) (hT : 0 ≤ T) (c : HilbertParameters × HilbertParameters),
        c ∈ closedBall 0 rRelative →
        ∀ (u : ContinuationStrip
          (translatedData (K forward).family (K (!forward)).family
            (selectedParameter forward) (selectedParameter (!forward)) T c)
          (lowerTrack G edge hRef Up hUp WB axes forward T)
          (fun _ ↦ FixedUpper) input.val output.val),
          u.energy ≤ (2 * Real.pi) * ((∑ e : E,
            ev (actualCollaredClass WB (continuous_relativeCompactClock forward hT) u
              LowerFibre Upper (fun _ ↦ rfl) (fun _ ↦ hUpper)) e : ℤ) : ℝ) + C) := by
  classical
  have hOne := fun forward : Bool ↦
    selectedContinuation_uniform_energy_le_originalDegree hQ W s p b
      ordinaryAxes F aL hWeight he (K forward) hrOne
  have hRelative := fun forward : Bool ↦
    selectedRelativeContinuation_uniform_energy_le_originalDegree hQ W s p b
      ordinaryAxes F aL hWeight he (K forward) (K (!forward))
      (selectedParameter forward) (selectedParameter (!forward)) hrRelative
  choose COne hCOne hOneBound using hOne
  choose CRelative hCRelative hRelativeBound using hRelative
  let C : ℝ := ∑ forward : Bool, (COne forward + CRelative forward)
  have hC : 0 ≤ C := Finset.sum_nonneg
    (fun forward _ ↦ add_nonneg (hCOne forward) (hCRelative forward))
  have hle (forward : Bool) : COne forward + CRelative forward ≤ C :=
    Finset.single_le_sum
      (fun f _ ↦ add_nonneg (hCOne f) (hCRelative f)) (Finset.mem_univ forward)
  refine ⟨C, hC, ?_, ?_⟩
  · intro forward input output c hc u
    have h := hOneBound forward input output c hc u
    have hPart : COne forward ≤ C :=
      (le_add_of_nonneg_right (hCRelative forward)).trans (hle forward)
    exact h.trans (add_le_add le_rfl hPart)
  · intro forward input output T hT c hc u
    have h := hRelativeBound forward input output T hT c hc u
    have hPart : CRelative forward ≤ C :=
      (le_add_of_nonneg_left (hCOne forward)).trans (hle forward)
    exact h.trans (add_le_add le_rfl hPart)

/-- The common bound applies to the two exact selected comparison
members and their original round trips. The one-way ball is chosen here
to contain both prescribed members; no ball-membership premise is added. -/
theorem exists_selected_cylindrical_continuation_energy_bound
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s)
    (K : ∀ forward : Bool, Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (selectedParameter : Bool → HilbertParameters)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (forward : Bool)
        (input : HamiltonianChord Datum
          (movingLowerTrack G edge hRef Up hUp WB axes forward chordFinish) FixedUpper)
        (output : HamiltonianChord Datum
          (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper)
        (u : ContinuationStrip ((K forward).family.data (selectedParameter forward))
          (movingLowerTrack G edge hRef Up hUp WB axes forward)
          (fun _ ↦ FixedUpper) input.val output.val),
          u.energy ≤ (2 * Real.pi) * ((∑ e : E,
            ev (actualCollaredClass WB (continuous_movingBoundaryClock forward) u
              LowerFibre Upper (fun _ ↦ rfl) (fun _ ↦ hUpper)) e : ℤ) : ℝ) + C) ∧
      (∀ (forward : Bool)
        (input output : HamiltonianChord Datum
          (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper)
        (T : ℝ) (hT : 0 ≤ T) (c : HilbertParameters × HilbertParameters),
        c ∈ closedBall 0 r →
        ∀ (u : ContinuationStrip
          (translatedData (K forward).family (K (!forward)).family
            (selectedParameter forward) (selectedParameter (!forward)) T c)
          (lowerTrack G edge hRef Up hUp WB axes forward T)
          (fun _ ↦ FixedUpper) input.val output.val),
          u.energy ≤ (2 * Real.pi) * ((∑ e : E,
            ev (actualCollaredClass WB (continuous_relativeCompactClock forward hT) u
              LowerFibre Upper (fun _ ↦ rfl) (fun _ ↦ hUpper)) e : ℤ) : ℝ) + C) := by
  let rOne := ‖selectedParameter false‖ + ‖selectedParameter true‖
  have hrOne : 0 ≤ rOne := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hSelected (forward : Bool) : selectedParameter forward ∈ closedBall 0 rOne := by
    rw [mem_closedBall_zero_iff]
    cases forward
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  obtain ⟨C, hC, hOne, hRelative⟩ :=
    exists_common_cylindrical_continuation_energy_bound hQ W s p b
      ordinaryAxes F aL hWeight he K selectedParameter hrOne hr
  exact ⟨C, hC, fun forward input output u ↦
    hOne forward input output (selectedParameter forward) (hSelected forward) u, hRelative⟩

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
