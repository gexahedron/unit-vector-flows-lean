module

public import JainFirst.Unconditional.FixedContinuationFiniteness.Band
public import JainFirst.Unconditional.CylindricalContinuationEnergy.PhysicalAreaSelected
import all JainFirst.Pairwise.ContinuationChartCaps
public import JainFirst.Unconditional.FixedContinuationChain.Sewn
public import JainFirst.Unconditional.FixedContinuationChain.MovingLevels

/-! An endpoint correction is shared by the input, output and every intermediate chord in the fixed comparison chain. Both choices of the upper support give the same physical area. -/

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

local instance fixedComparisonAreaTraceCharts :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance fixedComparisonAreaTraceManifold :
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

variable {D : ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {clock : ChordInterval → ℝ} (hc : Continuous clock)
  (u : ContinuationStrip D lower upper input output)

theorem support_area
    (hl : ∀ t, lower t = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height (WB).outgoingProfile (WB).incomingProfile (clock t)) LowerFibre) {T : Set Target} (ht : ∀ t, upper t = T) (hT : T = Upper) :
    (JainFirst.Unconditional.CrossBlock.pairArea RD
  (lowerEmbedding G φ edge P₀ (profile := NativeCylindricalTestWindow.outgoingProfile WB) hW)
  (upperEmbedding edge hR s)
  (L₀ := cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre)
  (L₁ := T)
  (lowerEmbedding_range G φ edge P₀ (profile := NativeCylindricalTestWindow.outgoingProfile WB) hW)
  ((upperEmbedding_range edge hR s).trans hT.symm)
  (lowerEmbedding_isLagrangian G φ edge P₀
    (profile := NativeCylindricalTestWindow.outgoingProfile WB) hW)
  (upperEmbedding_isLagrangian edge hR s) :
  PolygonClass (TopCat.of Target) (stripLabels (cobordismFixedBoundaryLower (WB).outgoingProfile LowerFibre) T) →ₗ[ℤ] ℝ) (actualSewnWholeClass WB hc u LowerFibre T hl ht) =
      area (actualSewnWholeClass WB hc u LowerFibre Upper hl (fun t ↦ (ht t).trans hT)) := by
  subst T
  rfl

theorem corrected_sewn_area
    (hl : ∀ t, lower t = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height (WB).outgoingProfile (WB).incomingProfile (clock t)) LowerFibre)
    (ht : ∀ t, upper t = FixedUpper) (cap : Key → Cl)
    (hcap : ∀ (w : Piece WB Labs) d, cap (w.face d) = w.transverse d) :
    area (actualSewnWholeClass WB hc u LowerFibre Upper hl (fun t ↦ (ht t).trans (hUpper))) =
      physical (actualCollaredClass WB hc u LowerFibre FixedUpper hl ht) +
        physical (cap (clock chordFinish,fun t ↦ input t)) -
        physical (cap (clock chordStart,fun t ↦ output t)) := by
  rw [← support_area W s hc u hl ht (hUpper),Piece.sewn_eq WB hc u LowerFibre FixedUpper hl ht cap hcap,
    map_sub,map_add]

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
