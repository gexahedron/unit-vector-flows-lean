module
public import JainFirst.Unconditional.MovingEndInverse.Location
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

/-! Bounds for both translated frame maps, uniform over the restored ends and centres. -/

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

local instance endChangesFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endChangesJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endChangesJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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


namespace StripLocation

variable (C : StripLocation incl X δ v l h)
  {A : FixedCoefficients incl F} {centre : C(Square,M)}
  (W : FramedSectionAt D δ lower upper lowerBrane upperBrane input output A centre)

theorem uniform_frames (A : FixedCoefficients incl F) :
    ∃ B ≥ (0 : ℝ), ∀ {D : ContinuationData form} {lower upper : ChordInterval → Set M}
      {lowerBrane upperBrane : ChordInterval → BraneData I M}
      {input output : C(ChordInterval,M)} {centre : C(Square,M)}
      (U : FramedSectionAt D δ lower upper lowerBrane upperBrane input output A centre)
      (b c : ℝ),
      ContDiffOn ℝ ∞ (fun z ↦ C.insert U b (z+(c,0))) Floer.closedStrip ∧
      ContDiffOn ℝ ∞ (fun z ↦ C.extract U b (z+(c,0))) Floer.closedStrip ∧
      ∀ z ∈ Floer.openStrip,
        ‖C.insert U b (z+(c,0))‖ ≤ B ∧
        ‖fderiv ℝ (fun w ↦ C.insert U b (w+(c,0))) z‖ ≤ B ∧
        ‖C.extract U b (z+(c,0))‖ ≤ B ∧
        ‖fderiv ℝ (fun w ↦ C.extract U b (w+(c,0))) z‖ ≤ B := by
  obtain ⟨B,hB,hp⟩ := FrameImage.uniform_change (restoredImage A) C.image
  obtain ⟨L,hL,hq⟩ := FrameImage.uniform_change C.image (restoredImage A)
  refine ⟨max B L,hB.trans (le_max_left _ _),?_⟩
  intro _ _ _ _ _ _ _ _ U b c
  have hr := (restored_represents U).1.shift c
  have hi := (C.read.1.shift b).shift c
  obtain ⟨h₁,h₂⟩ := hp _ _ hr hi
  obtain ⟨h₃,h₄⟩ := hq _ _ hi hr
  refine ⟨h₁,h₃,fun z hz ↦ ?_⟩
  have hb := h₂ z (Ioo_subset_Icc_self hz)
  have hc := h₄ z (Ioo_subset_Icc_self hz)
  rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)] at hb hc
  exact ⟨hb.1.trans (le_max_left _ _),hb.2.trans (le_max_left _ _),
    hc.1.trans (le_max_right _ _),hc.2.trans (le_max_right _ _)⟩

end StripLocation

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
