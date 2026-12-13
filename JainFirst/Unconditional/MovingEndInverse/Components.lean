module
public import JainFirst.Unconditional.MovingEndInverse.Location
public import JainFirst.Unconditional.MovingEndInverse.Slope
public import JainFirst.Unconditional.CompactCompositionInverse.Derivative
public import JainFirst.Unconditional.MovingEndInverse.Patch
public import JainFirst.Unconditional.MovingEndInverse.Distances
public import JainFirst.Unconditional.CompactCompositionInverse.Patches
public import JainFirst.Native.StripAnalysis.JetOperatorCore
import all JainFirst.Native.StripAnalysis.StripSourceTranslation

public import JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
public import JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianLocalIntertwining
import all JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
import all JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.Native.BlockF2ClosedCore

public import JainFirst.Unconditional.CompactCompositionInverse.Uniform
public import JainFirst.Unconditional.CompactCompositionInverse.Translation
public import JainFirst.Unconditional.CompactCompositionInverse.Frozen
import all JainFirst.Unconditional.CompactCompositionInverse.Frozen
public import JainFirst.Unconditional.CompactCompositionError.Exterior
import all JainFirst.Unconditional.CompactCompositionError.Exterior
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Weight choices on the two exterior patches. Only the autonomous member is in a directional weight. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)

open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.CompactCompositionError
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E Amb F X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

local instance endComponentsFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endComponentsJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endComponentsJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))


variable {P Q : Bool → ℝ → Submodule ℝ E}
  {S : SpatialStripTube I (M := M) δ P}
  {U : SpatialStripTube I (M := M) δ Q}
  {x : StripW1p δ P 4} {y : StripW1p δ Q 4}


open JainFirst.Native.StripAnalysis
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν
local notation "Endo" => (E →L[ℝ] E)
local notation "Δ" R:max i:max => ((![R,0,-R] : Fin 3 → ℝ) i)
variable {K D : ContinuationData form} {lo hi lower upper : ChordInterval → Set M}
  {l h lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output i₀ o₀ : C(ChordInterval, M)} {v : ContinuationStrip K lo hi i₀ o₀}


open JainFirst.Native.Slice.Block (stripOpen_ae)

namespace StripLocation

variable (C : StripLocation incl X δ v l h)
  {A : FixedCoefficients incl F} {Y : ℝ → C(ChordInterval × ChordInterval,M)}
  (U : ∀ R, FramedSectionAt D δ lower upper lowerBrane upperBrane input output A (Y R))
  (i : Fin 3) (b c : ℝ → ℝ)

theorem member_patch (hω : form.IsNondegenerate)
    (hc : ∀ R, c R = Δ R i)
    (hoff : ∀ R, c R + b R = Δ R i)
    (hm : ∀ᶠ R in atTop, ∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.closedStrip,
      stripMap v.map (z+(c R,0)+(b R,0)) = stripMap (Y R) (z+(c R,0)) ∧
        AgreesAt D K (z+(c R,0)) (z+(c R,0)+(b R,0)))
    (hlow : ∀ᶠ R in atTop, ∀ s, (s,0) ∈ spatialSpliceFramePatch R i →
      l (stripParameter (s + Δ R i)) = lowerBrane (stripParameter (s+c R)))
    (hhigh : ∀ᶠ R in atTop, ∀ s, (s,1) ∈ spatialSpliceFramePatch R i →
      h (stripParameter (s + Δ R i)) = upperBrane (stripParameter (s+c R))) :
    ∃ T : SplicePatch 0 (fun R ↦ shiftedStripPlanes (U R).planes (c R))
      (fun R ↦ centeredSymbol (U R).stateSymbol δ (c R)) C.planes (stripSmoothWeightSpliceSymbol C.coefficient δ) i,
      T.toWhole = (fun R z ↦ C.insert (U R) (b R) (z+(c R,0))) ∧
      T.fromWhole = (fun R z ↦ C.extract (U R) (b R) (z+(c R,0))) := by
  refine C.exterior U i b c hoff hm hlow hhigh _ ?_
  exact member_weight_comparison i c _ _ _ hc (C.exterior_jet U i b c hω hoff hm)

theorem orbit_patch (hω : form.IsNondegenerate)
    (hδ : 0 ≤ δ) (a : ℝ)
    (hoff : ∀ R, c R + b R = Δ R i)
    (hm : ∀ᶠ R in atTop, ∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.closedStrip,
      stripMap v.map (z+(c R,0)+(b R,0)) = stripMap (Y R) (z+(c R,0)) ∧
        AgreesAt D K (z+(c R,0)) (z+(c R,0)+(b R,0)))
    (hlow : ∀ᶠ R in atTop, ∀ s, (s,0) ∈ spatialSpliceFramePatch R i →
      l (stripParameter (s + Δ R i)) = lowerBrane (stripParameter (s+c R)))
    (hhigh : ∀ᶠ R in atTop, ∀ s, (s,1) ∈ spatialSpliceFramePatch R i →
      h (stripParameter (s + Δ R i)) = upperBrane (stripParameter (s+c R)))
    (hfar : ∀ᶠ R in atTop, ∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.openStrip,
      R/2 ≤ |(z+(c R,0)).1| ∧ a = (if 0 ≤ (z+(c R,0)).1 then δ else -δ)) :
    ∃ T : SplicePatch 0 (fun R ↦ shiftedStripPlanes (U R).planes (c R))
      (fun R ↦ centeredSymbol (U R).stateSymbol δ (c R)) C.planes (stripDirectionalSymbol C.coefficient a) i,
      T.toWhole = (fun R z ↦ C.insert (U R) (b R) (z+(c R,0))) ∧
      T.fromWhole = (fun R z ↦ C.extract (U R) (b R) (z+(c R,0))) := by
  obtain ⟨B,hB,h⟩ := C.uniform_frames A
  refine C.exterior U i b c hoff hm hlow hhigh _ ?_
  refine autonomous_weight_comparison hδ i c _ _ _ a hB ?_ (C.exterior_jet U i b c hω hoff hm)
  filter_upwards [hfar,eventually_gt_atTop 0] with R hr hR
  intro z hz
  obtain ⟨hl,ha⟩ := hr z hz
  exact ⟨by linarith,ha,((h (U R) (b R) (c R)).2.2 z hz.2).1⟩

end StripLocation

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
