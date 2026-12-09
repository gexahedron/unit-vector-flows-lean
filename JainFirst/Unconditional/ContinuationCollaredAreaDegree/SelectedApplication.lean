module

public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.ActualClasses
public import JainFirst.Unconditional.ContinuationCollaredClass.RetainedCharts

/-!
# Original selected continuations have the area of their original graph degree

The original packet supplies one endpoint chart pair before every auxiliary
parameter and solution. The exact cap records are transported only along the
proved equality between the analytic upper support and its explicit geometric
description. Their maps, paths, and chart choices are unchanged. Independent
solutions and independent late cuts are allowed throughout.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Unconditional.ContinuationCollaredClass Unconditional.ContinuationCollaredAreaDegree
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
local notation "P₀" => originalHeightData hRef Up hUp axes (∅, false)
local notation "LowerFibre" => compactSupport edge (originalMovedLower G hRef Up hUp axes)
local notation "Upper" => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "Labels" => stripLabels
  (cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre) Upper
local notation "hω" => sphereProductForm_isSymplectic (Dart E)
local notation "hW" => contDiff_cylindricalTestProfile
  (NativeCylindricalTestWindow.H WB) (NativeCylindricalTestWindow.C WB + 1)

local instance selectedAreaTraceCharts : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance selectedAreaTraceManifold :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local notation "area" => (Unconditional.CrossBlock.pairArea RD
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
local notation "ev" => (NativeCylindricalBroken.Characters.movingEvaluation G φ edge
  (chordTimeOneHomeomorph P₀ hω) (chordTimeOneHomotopic P₀ hω)
  hR (Fact.out (p := R < 1 / 8)) s (NativeCylindricalTestWindow.outgoingProfile WB) :
  PolygonClass (TopCat.of Target) Labels →ₗ[ℤ] (E → ℤ))
local notation "hUpper" => (fun _ : ChordInterval ↦ upperBrane_support edge hR s)

/-- The literal original collared differences of two actual selected
solutions have physical area `2π` times their original full graph degree.
The auxiliary parameters and continuation data may be different. -/
theorem selectedContinuation_actualCollaredArea_eq_originalDegree
    {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (input : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordFinish)
      (upperBrane edge hR s).support)
    (output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart)
      (upperBrane edge hR s).support)
    (c c' : HilbertParameters)
    (u : ContinuationStrip (K.family.data c)
      (movingLowerTrack G edge hRef Up hUp WB axes forward)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
    (v : ContinuationStrip (K.family.data c')
      (movingLowerTrack G edge hRef Up hUp WB axes forward)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
    area (actualCollaredClass WB (continuous_movingBoundaryClock forward) u
        LowerFibre Upper (fun _ ↦ rfl) hUpper -
      actualCollaredClass WB (continuous_movingBoundaryClock forward) v
        LowerFibre Upper (fun _ ↦ rfl) hUpper) =
      (2 * Real.pi) * ((∑ e : E,
        ev (actualCollaredClass WB (continuous_movingBoundaryClock forward) u
            LowerFibre Upper (fun _ ↦ rfl) hUpper -
          actualCollaredClass WB (continuous_movingBoundaryClock forward) v
            LowerFibre Upper (fun _ ↦ rfl) hUpper) e : ℤ) : ℝ) :=
  actualCollaredClass_area_eq_originalDegree_of_endClocks G φ edge P₀ hR s WB
    (continuous_movingBoundaryClock forward) (continuous_movingBoundaryClock forward)
    u v (fun _ ↦ rfl) hUpper (fun _ ↦ rfl) hUpper rfl rfl

/-- One original chart pair and the original packet cap producer give the
area-degree identity for two exact retained cap records, at independent
auxiliary parameters and independent sufficiently late cut indices. -/
theorem selectedContinuation_cappedArea_eq_originalDegree_of_originalPacketWeight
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
      ∀ (c c' : HilbertParameters)
        (u : ContinuationStrip (K.family.data c)
          (movingLowerTrack G edge hRef Up hUp WB axes forward)
          (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
        (v : ContinuationStrip (K.family.data c')
          (movingLowerTrack G edge hRef Up hUp WB axes forward)
          (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
        ∃ capsU : FullProductEndpointCaps WB forward u LowerFibre Upper ψminus ψplus,
        ∃ capsV : FullProductEndpointCaps WB forward v LowerFibre Upper ψminus ψplus,
        ∃ hSewnU : capsU.SewnReadbacks WB,
        ∃ hSewnV : capsV.SewnReadbacks WB,
        ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
          area ((capsU.cappedWindow WB (fun _ ↦ rfl) hUpper hSewnU j).polygonClass -
            (capsV.cappedWindow WB (fun _ ↦ rfl) hUpper hSewnV k).polygonClass) =
            (2 * Real.pi) * ((∑ e : E,
              ev ((capsU.cappedWindow WB (fun _ ↦ rfl) hUpper hSewnU j).polygonClass -
                (capsV.cappedWindow WB (fun _ ↦ rfl) hUpper hSewnV k).polygonClass) e : ℤ) : ℝ) := by
  obtain ⟨n, ψminus, ψplus, ⟨Gminus⟩, ⟨Gplus⟩, hCaps⟩ :=
    selectedContinuation_fullEndpointCapsWithGeometry_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he K input output
  refine ⟨n, ψminus, ψplus, Gminus, Gplus, fun c c' u v ↦ ?_⟩
  obtain ⟨capsU₀⟩ := hCaps c u
  obtain ⟨capsV₀⟩ := hCaps c' v
  let capsU := Eq.mp (congrArg (fun U' : Set Target ↦
    FullProductEndpointCaps WB forward u LowerFibre U' ψminus ψplus)
      (upperBrane_support edge hR s)) capsU₀
  let capsV := Eq.mp (congrArg (fun U' : Set Target ↦
    FullProductEndpointCaps WB forward v LowerFibre U' ψminus ψplus)
      (upperBrane_support edge hR s)) capsV₀
  have hMinus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) output
  have hPlus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) input
  let hSewnU := capsU.sewn_readbacks WB hMinus hPlus (fun _ ↦ rfl) hUpper
  let hSewnV := capsV.sewn_readbacks WB hMinus hPlus (fun _ ↦ rfl) hUpper
  refine ⟨capsU, capsV, hSewnU, hSewnV, ?_⟩
  exact retainedCappedWindow_area_eq_originalDegree G φ edge P₀ hR s WB
    capsU capsV (fun _ ↦ rfl) hUpper hSewnU hSewnV Gminus Gplus hMinus hPlus

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
