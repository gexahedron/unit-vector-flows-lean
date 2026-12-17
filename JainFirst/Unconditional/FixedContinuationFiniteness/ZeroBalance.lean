module

public import JainFirst.Unconditional.FixedContinuationFiniteness.SelectedBalance
public import JainFirst.Unconditional.CylindricalContinuationEnergy.PhysicalAreaSelected
import all JainFirst.Pairwise.ContinuationChartCaps
public import JainFirst.Unconditional.FixedContinuationFiniteness.Corrections
public import JainFirst.Unconditional.FixedContinuationFiniteness.RelativeArea
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.FixedTransitionLimit
import all JainFirst.Unconditional.FixedContinuationChain.ZeroStrip
import all JainFirst.Pairwise.NativeRelativeContinuationMovingRelative

/-! An autonomous level is read at the zero-neck relative datum. Its clock is constant, its curvature vanishes, and its original endpoint primitive is still included. -/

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

local instance fixedZeroBalanceTraceCharts :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance fixedZeroBalanceTraceManifold :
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


open JainFirst.Unconditional.FixedContinuationChain
open JainFirst.Unconditional.RelativeIdentityRegularity.Adoption

local notation "Low" => cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre
local notation "Labs" => stripLabels Low FixedUpper
local notation "Cl" => PolygonClass (TopCat.of Target) Labs
local notation "Key" => ℝ × (ChordInterval → Target)
local notation "physical" => (JainFirst.Unconditional.CrossBlock.pairArea RD
  (lowerEmbedding G φ edge P₀ (profile := NativeCylindricalTestWindow.outgoingProfile WB) hW)
  (upperEmbedding edge hR s)
  (L₀ := cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre)
  (L₁ := FixedUpper)
  (lowerEmbedding_range G φ edge P₀ (profile := NativeCylindricalTestWindow.outgoingProfile WB) hW)
  (Eq.trans (upperEmbedding_range edge hR s) (Eq.symm hUpper))
  (lowerEmbedding_isLagrangian G φ edge P₀
    (profile := NativeCylindricalTestWindow.outgoingProfile WB) hW)
  (upperEmbedding_isLagrangian edge hR s) :
  PolygonClass (TopCat.of Target) (stripLabels (cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre) FixedUpper) →ₗ[ℤ] ℝ)
set_option linter.unusedSectionVars false


open JainFirst.Pairwise.NativeRelativeContinuationSection
local notation "cost" cap:max => comparisonCost (G := G) (φ := φ) (edge := edge)
  (axes := axes) W s cap

theorem autonomous_energy_balance
    (cap : Key → Cl) (hcap : ∀ (w : Piece WB Labs) d, cap (w.face d) = w.transverse d)
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he' : edge ∉ s) {forward : Bool}
    (Kfirst : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (Ksecond : Family G φ edge hRef Up hUp hR WB s axes Datum (!forward))
    (bfirst bsecond : HilbertParameters)
    (input output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper)
    (v : Strip Datum (zeroNeckChord hQ W s p b input) (zeroNeckChord hQ W s p b output)) :
    v.energy = physical (actualCollaredClass WB (continuous_compactClock forward 0)
      (asZeroNeck hQ W s p b Kfirst Ksecond bfirst bsecond 0 v)
      LowerFibre FixedUpper (fun _ ↦ rfl) (fun _ ↦ rfl)) +
      (cost cap) (side forward,fun t ↦ input.val t) -
      (cost cap) (side forward,fun t ↦ output.val t) := by
  let z := asZeroNeck hQ W s p b Kfirst Ksecond bfirst bsecond 0 v
  let D := translatedData Kfirst.family Ksecond.family bfirst bsecond 0 0
  have he : z.energy = v.energy := by
    change (∫ q in openStrip, continuationDensity D v.map q) = _
    rw [show D = ContinuationData.ofStripData Datum from
      translatedData_zero Kfirst.family Ksecond.family bfirst bsecond 0]
    rfl
  have hK : ∀ q x, D.hamiltonian (q,x) = (Datum).hamiltonian (q.2,x) := by
    rw [show D = ContinuationData.ofStripData Datum from
      translatedData_zero Kfirst.family Ksecond.family bfirst bsecond 0]
    intro q x
    rfl
  have hρ : roundClock forward 0 = fun _ ↦ side forward :=
    funext fun _ ↦ compactClock_zero forward _
  have ht : transition (tracePlane RD) (WB).outgoingProfile (WB).incomingProfile
      (roundClock forward 0) z = 0 := by
    unfold transition
    have hc := ContinuationData.integral_curvature_eq_zero_of_fixed_hamiltonian
      (K := fun t x ↦ (Datum).hamiltonian (t,x)) hK (stripMap z.map)
    rw [hρ,hc]
    simp
  have ha := relative_energy_exact hQ W s p b ordinaryAxes F aL hWeight he'
    Kfirst Ksecond bfirst bsecond input output 0 le_rfl 0 z
  have hh := corrected_sewn_area (G := G) (φ := φ) (edge := edge) (axes := axes)
    W s (continuous_relativeCompactClock forward (le_refl 0)) z
    (fun _ ↦ rfl) (fun _ ↦ rfl) cap hcap
  have hq (t) : compactClock forward 0 t = side forward := compactClock_zero forward t
  rw [hh,hq chordFinish,hq chordStart,ht,add_zero,he] at ha
  rw [ha]
  unfold comparisonCost
  abel

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
