module

public import JainFirst.Unconditional.FixedContinuationFiniteness.Band
public import JainFirst.Unconditional.CylindricalContinuationEnergy.PhysicalAreaSelected
import all JainFirst.Pairwise.ContinuationChartCaps

/-! Energy on the relative family at a fixed neck, applied below to the autonomous equation at neck zero. Both constant-clock endpoint evaluations remain present. -/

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
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 7800000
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

local instance fixedRelativeAreaTraceCharts :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance fixedRelativeAreaTraceManifold :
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
open JainFirst.Floer.FixedTransition JainFirst.Unconditional.FixedContinuationFiniteness
  JainFirst.Unconditional.MovingTransitionIntegral


theorem relative_energy_exact
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (Kfirst : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (Ksecond : Family G φ edge hRef Up hUp hR WB s axes Datum (!forward))
    (bfirst bsecond : HilbertParameters)
    (input output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper)
    (T : ℝ) (hT : 0 ≤ T) (c : HilbertParameters × HilbertParameters)
    (u : ContinuationStrip
      (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
      (lowerTrack G edge hRef Up hUp WB axes forward T)
      (fun _ ↦ FixedUpper) input.val output.val) :
    u.energy = area (actualSewnWholeClass WB
      (continuous_relativeCompactClock forward hT) u LowerFibre Upper
      (fun _ ↦ rfl) (fun _ ↦ hUpper)) +
        endPrimitive WB (side forward,fun t ↦ input.val t) -
        endPrimitive WB (side forward,fun t ↦ output.val t) +
        transition (tracePlane RD) (WB).outgoingProfile (WB).incomingProfile
          (roundClock forward T) u := by
  obtain ⟨n, ψminus, ψplus, Gminus, Gplus, hCaps⟩ :=
    selectedRelativeContinuation_collaredClassIdentification_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he Kfirst Ksecond bfirst bsecond input output
  obtain ⟨caps0, _, _⟩ := hCaps T hT c u
  let caps : SameEndFullProductEndpointCaps WB forward u LowerFibre Upper
      ψminus ψplus (fun q ↦ compactClock forward T (stripParameter q)) (-T) (T + 1) :=
    Eq.mp (congrArg (fun U' : Set Target ↦ SameEndFullProductEndpointCaps WB forward u
      LowerFibre U' ψminus ψplus (fun q ↦ compactClock forward T (stripParameter q))
      (-T) (T + 1)) hUpper) caps0
  have hMinus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) output
  have hPlus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) input
  let hSewn := caps.sewn_readbacks WB hMinus hPlus
    (lowerTrack_chordStart G edge hRef Up hUp WB axes forward T)
    (lowerTrack_chordFinish G edge hRef Up hUp WB axes forward T) hUpper hUpper
    (fun q hq ↦ compactClock_negative_tail forward hT hq)
    (fun q hq ↦ compactClock_positive_tail forward hT hq)
  have hStart : compactClock forward T chordStart = movingBoundaryClock forward chordStart := by
    rw [compactClock_chordStart, movingBoundaryClock_chordStart]
  have hFinish : compactClock forward T chordFinish = movingBoundaryClock forward chordStart := by
    rw [compactClock_chordFinish, movingBoundaryClock_chordStart]
  have hPhysicalClock : ContDiff ℝ ∞
      (fun q : ℝ ↦ compactClock forward T (stripParameter q)) :=
    (contDiff_compactClock_stripParameter forward).comp (contDiff_const.prodMk contDiff_id)
  let Gm := Gminus.relabel
    (lowerTrack_chordStart G edge hRef Up hUp WB axes forward T).symm rfl
  let Gp := Gplus.relabel
    (lowerTrack_chordFinish G edge hRef Up hUp WB axes forward T).symm rfl
  obtain ⟨N, hN⟩ := caps.eventually_cappedWindow_class_eq_whole WB
    (continuous_relativeCompactClock forward hT) hPhysicalClock hStart hFinish
    (fun _ ↦ rfl) (fun _ ↦ hUpper) hSewn
    (fun q hq ↦ compactClock_negative_tail forward hT hq)
    (fun q hq ↦ compactClock_positive_tail forward hT hq) Gm Gp hMinus hPlus
  let C := fun k ↦ caps.cappedWindow WB hPhysicalClock (fun _ ↦ rfl)
    (fun _ ↦ hUpper) hSewn k
  have hArea (k : ℕ) : area (C k).polygonClass =
      (integrationIntCochain (σ).val).hom (C k).ambientChain :=
    relativePhysicalArea_cappedWindow W s (C k)
  have hCapped : Tendsto (fun k ↦ area (C k).polygonClass) atTop
      (𝓝 (area (actualSewnWholeClass WB (continuous_relativeCompactClock forward hT)
        u LowerFibre Upper (fun _ ↦ rfl) (fun _ ↦ hUpper)))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with k hk
    exact congrArg area (hN k hk).symm
  have hCorrection := caps.chain_area_correction_tendsto WB hPhysicalClock
    (fun _ ↦ rfl) (fun _ ↦ hUpper) hSewn hMinus hPlus
  have hError : Tendsto (fun k ↦ area (C k).polygonClass -
      actualStripAndCollarArea WB (compactClock forward T) u
        (caps.negativeCut k) (caps.positiveCut k)) atTop (𝓝 0) := by
    simpa only [hArea] using hCorrection
  exact area_and_boundary WB u (t := compactClock forward T) hPhysicalClock
    (round_ends forward hT le_rfl)
    (translatedData_cylindricalEnds Kfirst.family Ksecond.family bfirst bsecond hT c)
    ((Datum).hamiltonian.contMDiff.continuous) (retainedData_hamiltonian_zero hQ W s p b)
    caps.negative_tendsto caps.positive_tendsto hCapped hError

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
