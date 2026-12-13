module
public import JainFirst.Unconditional.MovingEndInverse.Location
public import JainFirst.Unconditional.MovingEndInverse.Slope
public import JainFirst.Unconditional.CompactCompositionInverse.Derivative
public import JainFirst.Unconditional.MovingEndInverse.Changes
public import JainFirst.Unconditional.MovingEndInverse.Traces
public import JainFirst.Unconditional.MovingEndInverse.Agreement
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

/-! Exterior splice comparisons on the actual trace planes, preserving both physical maps. -/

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

local instance endPatchFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endPatchJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endPatchJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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

theorem exterior
    (hoff : ∀ R, c R + b R = Δ R i)
    (hm : ∀ᶠ R in atTop, ∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.closedStrip,
      stripMap v.map (z+(c R,0)+(b R,0)) = stripMap (Y R) (z+(c R,0)) ∧
        AgreesAt D K (z+(c R,0)) (z+(c R,0)+(b R,0)))
    (hlow : ∀ᶠ R in atTop, ∀ s, (s,0) ∈ spatialSpliceFramePatch R i →
      l (stripParameter (s + Δ R i)) = lowerBrane (stripParameter (s+c R)))
    (hhigh : ∀ᶠ R in atTop, ∀ s, (s,1) ∈ spatialSpliceFramePatch R i →
      h (stripParameter (s + Δ R i)) = upperBrane (stripParameter (s+c R)))
    (N : Symbol) (hn : WeightComparison δ i c (fun R ↦ (U R).stateSymbol) N
      (fun R ↦ C.insert (U R) (b R))) :
    ∃ T : SplicePatch 0 (fun R ↦ shiftedStripPlanes (U R).planes (c R))
      (fun R ↦ centeredSymbol (U R).stateSymbol δ (c R)) C.planes N i,
      T.toWhole = (fun R z ↦ C.insert (U R) (b R) (z+(c R,0))) ∧
      T.fromWhole = (fun R z ↦ C.extract (U R) (b R) (z+(c R,0))) := by
  obtain ⟨B,hB,h⟩ := C.uniform_frames A
  refine ⟨⟨(fun R z ↦ C.insert (U R) (b R) (z+(c R,0))),
    (fun R z ↦ C.extract (U R) (b R) (z+(c R,0))),B,B,B,B,hB,hB,hB,hB,?_,hn⟩,rfl,rfl⟩
  filter_upwards [hm,hlow,hhigh] with R hp hl hu
  obtain ⟨hv,hw,hb⟩ := h (U R) (b R) (c R)
  have low (s : ℝ) (hs : (s,0) ∈ spatialSpliceFramePatch R i) :=
    C.lower_pair (U R) (b R) (c R) (Δ R i) s (hoff R)
      (hp (s,0) ⟨hs, show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩⟩).1 (hl s hs)
  have high (s : ℝ) (hs : (s,1) ∈ spatialSpliceFramePatch R i) :=
    C.upper_pair (U R) (b R) (c R) (Δ R i) s (hoff R)
      (hp (s,1) ⟨hs, show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩⟩).1 (hu s hs)
  refine ⟨hv.mono inter_subset_right,hw.mono inter_subset_right,
    fun s ↦ ⟨fun hs ↦ (low s hs).1,fun hs ↦ (high s hs).1⟩,
    fun s ↦ ⟨fun hs ↦ (low s hs).2,fun hs ↦ (high s hs).2⟩,?_,
    fun z hz ↦ hb z hz.2⟩
  intro z hz a
  exact C.undo (U R) (b R) (by
    change (z+(c R,0)).2 ∈ Icc (0:ℝ) 1
    rw [Prod.snd_add,add_zero]
    exact hz.2) (hp z hz).1 a

end StripLocation

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
