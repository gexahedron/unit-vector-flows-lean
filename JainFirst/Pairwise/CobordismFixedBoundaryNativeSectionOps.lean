module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionCoefficientOps

/-!
# The actual nonlinear weighted zero-H spatial section

With a bounded actual first spatial background, the genuine geometric
tube together with its true vertical readout produces the existing
weighted native nonlinear section and its computed derivative. The
centre residual vanishes by the actual zero-H equation, not by a
hypothetical replacement section.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Pairwise

open Floer
open Floer.V4 (fiberDerivative spatialAmbientStructure spatialAmbientStructure_apply_inclusion
  contDiffOn_spatialAmbientStructure)
open NativeInterface.V2
open JainFirst.Analysis (boundedCompositionDomain)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 16000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

local instance : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
local instance : FiniteDimensional ℝ (Point →L[ℝ] Features) := ContinuousLinearMap.finiteDimensional
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets

variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

namespace CobordismFixedBoundarySpatialSectionData

variable {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix} {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ E}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)

def sectionMap : StripW1p δ planes 4 → StripLp (E := E) 4 :=
  SpatialStripTube.spatialSection (Z := Jets) C.S C.background C.U C.U_open C.principal C.zerothResidual
    C.principal_smooth C.zerothResidual_smooth

def linearization : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4 :=
  SpatialStripTube.spatialLinearization (Z := Jets) C.S C.background C.U C.U_open C.principal C.zerothResidual
    C.principal_smooth C.zerothResidual_smooth

end CobordismFixedBoundarySpatialSectionData

end JainFirst.Pairwise
