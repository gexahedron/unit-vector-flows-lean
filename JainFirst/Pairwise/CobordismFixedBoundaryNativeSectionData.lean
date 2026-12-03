module

public import JainFirst.Pairwise.CobordismFixedBoundarySpatialCoefficients
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTube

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
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 100000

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

variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

/-- Actual data needed by the maintained completed nonlinear section.
The coefficient model is fixed rather than existentially substituted. -/
structure CobordismFixedBoundarySpatialSectionData
    (A : StripData form)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix)
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E) where
  S : SpatialStripTube I (M := M) δ planes
  compactTube_eq : S.compactTube = T.tube
  centre : S.map 0 = u₀
  centreFrame : ∀ w a (h0 : (0 : E) ∈ ball 0 S.radius),
    ((S.tube_frame w 0 h0).symm a : E) = (F.frame (stripParameter w.1, chordParameter w.2) a : E)
  O : Set W
  O_open : IsOpen O
  ambientInclusion : range i ⊆ O
  normalize : W → M
  normalize_smooth : ContMDiffOn 𝓘(ℝ, W) I ∞ normalize O
  normalize_left : LeftInverse normalize i
  background : Point →ᵇ Jets
  background_exact : ∀ z ∈ closedStrip, background z = cobordismFixedBoundary_spatialJetAt i u₀ F.matrix z
  U : Set Jets
  U_open : IsOpen U
  background_mem : background ∈ boundedCompositionDomain U
  coefficientDomain : U ×ˢ ball (0 : E) S.radius ⊆ cobordismFixedBoundary_coefficientDomain T.smoothReadout O
  principal : Jets × E → E →L[ℝ] E
  zerothResidual : Jets × E → E
  principal_eq : principal = cobordismFixedBoundary_principal T.smoothReadout
    (spatialAmbientStructure i normalize A.complexStructure)
  zerothResidual_eq : zerothResidual = cobordismFixedBoundary_zerothResidual T.smoothReadout
    (spatialAmbientStructure i normalize A.complexStructure)
  principal_smooth : ContDiffOn ℝ ∞ principal (U ×ˢ ball 0 S.radius)
  zerothResidual_smooth : ContDiffOn ℝ ∞ zerothResidual (U ×ˢ ball 0 S.radius)
  baseResidual_zero : ∀ z ∈ closedStrip,
    cobordismFixedBoundary_zerothResidual T.smoothReadout
      (spatialAmbientStructure i normalize A.complexStructure) (background z, 0) = 0

end JainFirst.Pairwise
