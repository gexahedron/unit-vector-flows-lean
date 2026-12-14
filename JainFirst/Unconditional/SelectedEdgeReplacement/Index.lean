module
public import JainFirst.Unconditional.MovingChainMaps.Paper
public import JainFirst.Unconditional.CobordismTransfer.Retract
public import JainFirst.Unconditional.CobordismTransfer.Paper
public import JainFirst.Unconditional.SelectedEdgeReplacement.Read
public import JainFirst.Unconditional.MovingTotalHomotopy.Orbit
public import JainFirst.Unconditional.MovingTotalHomotopy.Parity
public import JainFirst.Unconditional.MovingTotalHomotopy.Reads
public import JainFirst.Unconditional.FixedContinuationFiniteness.MovingFinite
public import JainFirst.Unconditional.MovingChainMaps.Coordinates
public import JainFirst.Unconditional.MovingTotalHomotopy.Paper

public import JainFirst.Unconditional.FixedContinuationChain.MovingChain
public import JainFirst.Unconditional.FixedContinuationEnergy.Cylinder
public import JainFirst.Unconditional.FixedContinuationFiniteness.ReadLevel
public import JainFirst.Unconditional.FixedContinuationFiniteness.ChainArea

/-! Match both index-one quotient counts to the physical end characters. -/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open JainFirst.Unconditional.FixedContinuationChain
open Floer Floer.V4 Analysis NativeInterface.V2 GraphTrace Native.StripAnalysis
open NativeCylindricalReindex NativeCylindricalOriginalEnds NativeCylindricalGraph
  CylindricalGraphBraneAttachment GraphCoefficients.NativeVertexSupport
  NativeCylindricalCommonWeightPicker
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.ContinuationActualIndexAttachment
open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationCollaredMaslov

open JainFirst.Unconditional.ContinuationCollaredClass

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15500000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 460000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion RD
local notation "FeatureBase" => CobordismFixedBoundaryFeatures Fibre Ambient
local notation "Feature" => Point × (ℝ × FeatureBase)
local notation "Jet" => Feature × (Point →L[ℝ] Feature)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "edgeCoord" d:max => ite (d = true) (1 : ℝ) 0
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance cylinderEndFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance cylinderEndRealRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance cylinderEndAnalyticSphere : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance cylinderEndSmoothSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance cylinderEndTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance cylinderEndSmoothTrace : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance cylinderEndFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance cylinderEndFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance cylinderEndFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance cylinderEndFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance cylinderEndFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance cylinderEndFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "LowerFibre" => compactSupport edge (originalMovedLower G hRef Up hUp axes)
local notation "Low" => cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre
local notation "High" => NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Labels" => stripLabels Low High
local notation "Native" => originalCollaredNativeSections G φ edge hRef Up hUp hR WB axes s
local notation "Track" v:max => movingLowerTrack G edge hRef Up hUp WB axes v


open JainFirst.Unconditional.RelativeIdentityRegularity.Adoption
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalRegularity.Aligned


open JainFirst.Unconditional.CylindricalEndBlocks
  JainFirst.Unconditional.SelectedEdgeReplacement
  JainFirst.Pairwise.GraphCoefficients

set_option quotPrecheck false
set_option linter.unusedSectionVars false

variable (δ : ℝ) (S : RetainedSelectionWindows hQ W p δ)
  (hStage : SelectedStageParameterRegular hQ W S s b)
  {k : Type} [Field k] (f : E → kˣ)

local notation "smallR" => Fact.out (p := R < 1 / 8)
local notation "idx" j:max => endIndex edge s j
local notation "Ch" j:max => HamiltonianChord (Q.data p (idx j)) G.vertexConstraint
  (nativeTraceEndUpperSupport hR smallR edge (idx j))
local notation "endProp" j:max => EndExact G φ hR smallR edge f (idx j) (Q.data p (idx j))

include hStage in
theorem outgoing_end_exact :
    (endProp 0) ↔
      ExactCount (fun x y : Ch 0 ↦ ↥(outgoingEndIndexOneQuotient hQ W p s x y))
        (fun q ↦ (stripWeight f (-outgoingPaperModuliEvaluation hQ W p s q.val) : k)) := by
  obtain ⟨g,hg⟩ := exists_outgoing_nativeTraceEnd_gauge hQ W p s
  refine end_iff G φ hR smallR edge f (idx 0) (Q.data p (idx 0))
    (fun {x y} q ↦ q ∈ outgoingEndIndexOneQuotient hQ W p s x y)
    (fun q ↦ stripWeight f (-outgoingPaperModuliEvaluation hQ W p s q))
    (fun z ↦ stripWeight f (g z))
    (fun q ↦ outgoingEnd_isolated_iff_endIndexOne hQ W p s b
      (S.outSelect s b) (S.outLimit_le s) hStage.1 q) ?_
  intro x y q
  rw [← outgoingFullModuli_paperEvaluation hQ W p s b q]
  exact stripWeight_neg_of_gauge f (hg b q)

include hStage in
theorem incoming_end_exact (he : edge ∉ s) (j : Fin 2) :
    (endProp j.succ) ↔
      ExactCount (fun x y : Ch j.succ ↦ ↥(incomingEndIndexOneQuotient hQ W p s he j x y))
        (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ W p s he j q.val) : k)) := by
  obtain ⟨g,hg⟩ := exists_incoming_nativeTraceEnd_gauge hQ W p s he j
  refine end_iff G φ hR smallR edge f (idx j.succ) (Q.data p (idx j.succ))
    (fun {x y} q ↦ q ∈ incomingEndIndexOneQuotient hQ W p s he j x y)
    (fun q ↦ stripWeight f (-incomingPaperModuliEvaluation hQ W p s he j q))
    (fun z ↦ stripWeight f (g z))
    (fun q ↦ incomingEnd_isolated_iff_endIndexOne hQ W p s he b j
      (S.inSelect s he b) (S.inLimit_le s he) (hStage.2 he) q) ?_
  intro x y q
  rw [← incomingFullModuli_paperEvaluation hQ W p s he b j q]
  exact stripWeight_neg_of_gauge f (hg b q)

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
