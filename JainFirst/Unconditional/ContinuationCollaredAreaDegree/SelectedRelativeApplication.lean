module

public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.ActualClasses
public import JainFirst.Unconditional.ContinuationCollaredClass.SelectedRelativeClassApplication
import all JainFirst.Pairwise.ContinuationChartCaps

/-!
# Original-degree area for the literal translated relative producer

One invocation of the accepted original-packet construction supplies the
common charts before both independent necks, relative parameters, and
solutions. Each returned cap record is retained. Only its upper-support
type is transported along the proved range equality; the actual strip,
charts, cap maps, and physical cuts are fixed throughout that equality.
The literal compact clocks and exact endpoint chords discharge the general
same-end full-product calibration, including the zero-neck case.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationData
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
local notation "hω" => sphereProductForm_isSymplectic (Dart E)

local instance selectedRelativeAreaTraceCharts :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance selectedRelativeAreaTraceManifold :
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
local notation "ev" => (movingEvaluation G φ edge (chordTimeOneHomeomorph P₀ hω)
  (chordTimeOneHomotopic P₀ hω) hR (Fact.out (p := R < 1 / 8)) s
  (NativeCylindricalTestWindow.outgoingProfile WB) :
  PolygonClass (TopCat.of Target) Labels →ₗ[ℤ] (E → ℤ))
local notation "hUpper" => upperBrane_support edge hR s

/-- The actual unflattened collared difference of two literal translated
relative continuations has the area of its original graph degree. Both
nonnegative necks and both parameter pairs remain independent. -/
theorem selectedRelativeContinuation_actualCollaredArea_eq_originalDegree
    {forward : Bool}
    (Kfirst : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (Ksecond : Family G φ edge hRef Up hUp hR WB s axes Datum (!forward))
    (bfirst bsecond : HilbertParameters)
    (input output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper)
    {T T' : ℝ} (hT : 0 ≤ T) (hT' : 0 ≤ T')
    (c c' : HilbertParameters × HilbertParameters)
    (u : ContinuationStrip
      (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
      (lowerTrack G edge hRef Up hUp WB axes forward T)
      (fun _ ↦ FixedUpper) input.val output.val)
    (v : ContinuationStrip
      (translatedData Kfirst.family Ksecond.family bfirst bsecond T' c')
      (lowerTrack G edge hRef Up hUp WB axes forward T')
      (fun _ ↦ FixedUpper) input.val output.val) :
    area (actualCollaredClass WB (continuous_relativeCompactClock forward hT) u
        LowerFibre Upper (fun _ ↦ rfl) (fun _ ↦ hUpper) -
      actualCollaredClass WB (continuous_relativeCompactClock forward hT') v
        LowerFibre Upper (fun _ ↦ rfl) (fun _ ↦ hUpper)) =
      (2 * Real.pi) * ((∑ e : E,
        ev (actualCollaredClass WB (continuous_relativeCompactClock forward hT) u
            LowerFibre Upper (fun _ ↦ rfl) (fun _ ↦ hUpper) -
          actualCollaredClass WB (continuous_relativeCompactClock forward hT') v
            LowerFibre Upper (fun _ ↦ rfl) (fun _ ↦ hUpper)) e : ℤ) : ℝ) := by
  apply actualCollaredClass_area_eq_originalDegree_of_endClocks G φ edge P₀ hR s WB
    (continuous_relativeCompactClock forward hT) (continuous_relativeCompactClock forward hT')
    u v (fun _ ↦ rfl) (fun _ ↦ hUpper) (fun _ ↦ rfl) (fun _ ↦ hUpper)
  · rw [compactClock_chordStart, compactClock_chordStart]
  · rw [compactClock_chordFinish, compactClock_chordFinish]

/-- The selected original-packet translated relative continuations have
physical full-product area `2π` times their original graph degree on every
late retained capped difference. Both nonnegative necks and both pairs of
relative parameters are independent. The common full endpoint chords,
selected comparison families, their members, and cap charts are unchanged. -/
theorem selectedRelativeContinuation_area_eq_originalDegree_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (Kfirst : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (Ksecond : Family G φ edge hRef Up hUp hR WB s axes Datum (!forward))
    (bfirst bsecond : HilbertParameters)
    (input output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper) :
    ∃ (n : ℕ) (ψminus ψplus : PartialDiffeomorph IA 𝓘(ℝ, BoundaryCoordinates n)
      Target (BoundaryCoordinates n) ∞),
      ∃ (_Gminus : CenteredBoundaryGeometry ψminus (output.val chordStart)
          (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper)
        (_Gplus : CenteredBoundaryGeometry ψplus (input.val chordStart)
          (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper),
      ∀ (T : ℝ) (_hT : 0 ≤ T) (c : HilbertParameters × HilbertParameters)
        (u : ContinuationStrip
          (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
          (lowerTrack G edge hRef Up hUp WB axes forward T)
          (fun _ ↦ FixedUpper) input.val output.val)
        (T' : ℝ) (_hT' : 0 ≤ T') (c' : HilbertParameters × HilbertParameters)
        (v : ContinuationStrip
          (translatedData Kfirst.family Ksecond.family bfirst bsecond T' c')
          (lowerTrack G edge hRef Up hUp WB axes forward T')
          (fun _ ↦ FixedUpper) input.val output.val),
        ∃ capsU : SameEndFullProductEndpointCaps WB forward u LowerFibre Upper
          ψminus ψplus (fun r ↦ compactClock forward T (stripParameter r)) (-T) (T + 1),
        ∃ capsV : SameEndFullProductEndpointCaps WB forward v LowerFibre Upper
          ψminus ψplus (fun r ↦ compactClock forward T' (stripParameter r)) (-T') (T' + 1),
        ∃ hSewnU : capsU.SewnReadbacks WB, ∃ hSewnV : capsV.SewnReadbacks WB,
        let hPhysicalClock : ContDiff ℝ ∞
            (fun r : ℝ ↦ compactClock forward T (stripParameter r)) :=
          (contDiff_compactClock_stripParameter forward).comp (contDiff_const.prodMk contDiff_id)
        let hPhysicalClock' : ContDiff ℝ ∞
            (fun r : ℝ ↦ compactClock forward T' (stripParameter r)) :=
          (contDiff_compactClock_stripParameter forward).comp (contDiff_const.prodMk contDiff_id)
        ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
          area ((capsU.cappedWindow WB hPhysicalClock (fun _ ↦ rfl)
              (fun _ ↦ hUpper) hSewnU j).polygonClass -
            (capsV.cappedWindow WB hPhysicalClock' (fun _ ↦ rfl)
              (fun _ ↦ hUpper) hSewnV k).polygonClass) =
            (2 * Real.pi) * ((∑ e : E,
              ev ((capsU.cappedWindow WB hPhysicalClock (fun _ ↦ rfl)
                  (fun _ ↦ hUpper) hSewnU j).polygonClass -
                (capsV.cappedWindow WB hPhysicalClock' (fun _ ↦ rfl)
                  (fun _ ↦ hUpper) hSewnV k).polygonClass) e : ℤ) : ℝ) := by
  obtain ⟨n, ψminus, ψplus, Gminus, Gplus, hCaps⟩ :=
    selectedRelativeContinuation_collaredClassIdentification_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he Kfirst Ksecond bfirst bsecond input output
  refine ⟨n, ψminus, ψplus, Gminus, Gplus, ?_⟩
  intro T hT c u T' hT' c' v
  obtain ⟨caps0U, _, _⟩ := hCaps T hT c u
  obtain ⟨caps0V, _, _⟩ := hCaps T' hT' c' v
  let capsU : SameEndFullProductEndpointCaps WB forward u LowerFibre Upper
      ψminus ψplus (fun r ↦ compactClock forward T (stripParameter r)) (-T) (T + 1) :=
    Eq.mp (congrArg (fun U' : Set Target ↦ SameEndFullProductEndpointCaps WB forward u
      LowerFibre U' ψminus ψplus (fun r ↦ compactClock forward T (stripParameter r))
      (-T) (T + 1)) hUpper) caps0U
  let capsV : SameEndFullProductEndpointCaps WB forward v LowerFibre Upper
      ψminus ψplus (fun r ↦ compactClock forward T' (stripParameter r)) (-T') (T' + 1) :=
    Eq.mp (congrArg (fun U' : Set Target ↦ SameEndFullProductEndpointCaps WB forward v
      LowerFibre U' ψminus ψplus (fun r ↦ compactClock forward T' (stripParameter r))
      (-T') (T' + 1)) hUpper) caps0V
  have hMinus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) output
  have hPlus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) input
  let hSewnU := capsU.sewn_readbacks WB hMinus hPlus
    (lowerTrack_chordStart G edge hRef Up hUp WB axes forward T)
    (lowerTrack_chordFinish G edge hRef Up hUp WB axes forward T) hUpper hUpper
    (fun r hr ↦ compactClock_negative_tail forward hT hr)
    (fun r hr ↦ compactClock_positive_tail forward hT hr)
  let hSewnV := capsV.sewn_readbacks WB hMinus hPlus
    (lowerTrack_chordStart G edge hRef Up hUp WB axes forward T')
    (lowerTrack_chordFinish G edge hRef Up hUp WB axes forward T') hUpper hUpper
    (fun r hr ↦ compactClock_negative_tail forward hT' hr)
    (fun r hr ↦ compactClock_positive_tail forward hT' hr)
  have hStartU : compactClock forward T chordStart = movingBoundaryClock forward chordStart := by
    rw [compactClock_chordStart, movingBoundaryClock_chordStart]
  have hFinishU : compactClock forward T chordFinish = movingBoundaryClock forward chordStart := by
    rw [compactClock_chordFinish, movingBoundaryClock_chordStart]
  have hStart : compactClock forward T chordStart = compactClock forward T' chordStart := by
    rw [compactClock_chordStart, compactClock_chordStart]
  have hFinish : compactClock forward T chordFinish = compactClock forward T' chordFinish := by
    rw [compactClock_chordFinish, compactClock_chordFinish]
  have hPhysicalClock : ContDiff ℝ ∞
      (fun r : ℝ ↦ compactClock forward T (stripParameter r)) :=
    (contDiff_compactClock_stripParameter forward).comp (contDiff_const.prodMk contDiff_id)
  have hPhysicalClock' : ContDiff ℝ ∞
      (fun r : ℝ ↦ compactClock forward T' (stripParameter r)) :=
    (contDiff_compactClock_stripParameter forward).comp (contDiff_const.prodMk contDiff_id)
  let Gm := Gminus.relabel (lowerTrack_chordStart G edge hRef Up hUp WB axes forward T).symm rfl
  let Gp := Gplus.relabel (lowerTrack_chordFinish G edge hRef Up hUp WB axes forward T).symm rfl
  refine ⟨capsU, capsV, hSewnU, hSewnV, ?_⟩
  exact retainedRelativeCappedWindow_area_eq_originalDegree G φ edge P₀ hR s WB capsU capsV
    (continuous_relativeCompactClock forward hT) (continuous_relativeCompactClock forward hT')
    hPhysicalClock hPhysicalClock' hStartU hFinishU hStart hFinish
    (fun _ ↦ rfl) (fun _ ↦ hUpper) (fun _ ↦ rfl) (fun _ ↦ hUpper) hSewnU hSewnV
    (fun r hr ↦ compactClock_negative_tail forward hT hr)
    (fun r hr ↦ compactClock_positive_tail forward hT hr)
    (fun r hr ↦ compactClock_negative_tail forward hT' hr)
    (fun r hr ↦ compactClock_positive_tail forward hT' hr) Gm Gp hMinus hPlus

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
