module
public import JainFirst.Unconditional.MovingEndInverse.Physical
public import JainFirst.Unconditional.MovingEndInverse.Transport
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

/-! A strip component with its physical coordinates, traces and full first jet at the retained state. -/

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

local instance endLocationFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endLocationJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endLocationJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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

structure StripLocation (incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb)
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (δ : ℝ)
    (v : ContinuationStrip K lo hi i₀ o₀) (l h : ChordInterval → BraneData I M) where
  planes : Bool → ℝ → Submodule ℝ E
  tube : SpatialStripTube I (M := M) δ planes
  state : StripW1p δ planes 4
  core : state ∈ tube.core
  physical : tube.map state = v.map
  lower : ∀ s a, tube.frame state (s,0) a ∈ planes false s ↔
    (l (stripParameter s)).TangentAt (stripMap (tube.map state) (s,0)) a
  upper : ∀ s a, tube.frame state (s,1) a ∈ planes true s ↔
    (h (stripParameter s)).TangentAt (stripMap (tube.map state) (s,1)) a
  image : FrameImage E Amb X
  feature : Point → X
  read : image.Represents incl tube state feature
  coefficient : Symbol
  jet : ∀ᵐ z ∂ν, ∀ j : E × E × E, coefficient z j =
    tube.shiftedPairFirstJet (memberPointModel K z) (tube.fullBoundedValue state) z j
  ds : ∀ᵐ z ∂ν, ∀ a : E, coefficient z (0,a,0) = a

namespace StripLocation

variable (C : StripLocation incl X δ v l h)
  {A : FixedCoefficients incl F} {centre : C(Square,M)}
  (W : FramedSectionAt D δ lower upper lowerBrane upperBrane input output A centre)

def insert (b : ℝ) : Point → Endo :=
  (restoredImage A).change C.image (stripMap W.features) (fun z ↦ C.feature (z+(b,0)))

def extract (b : ℝ) : Point → Endo :=
  C.image.change (restoredImage A) (fun z ↦ C.feature (z+(b,0))) (stripMap W.features)

theorem frame_pair (b : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hp : stripMap v.map (z+(b,0)) = stripMap centre z) :
    C.insert W b z = (W.tube.frame 0 z : E ≃L[ℝ] E).toContinuousLinearMap.comp
      (C.tube.frame C.state (z+(b,0)) : E ≃L[ℝ] E).symm.toContinuousLinearMap ∧
    C.extract W b z = (C.tube.frame C.state (z+(b,0)) : E ≃L[ℝ] E).toContinuousLinearMap.comp
      (W.tube.frame 0 z : E ≃L[ℝ] E).symm.toContinuousLinearMap := by
  have hw : z+(b,0) ∈ Floer.closedStrip := by
    change (z+(b,0)).2 ∈ Icc (0:ℝ) 1
    rwa [Prod.snd_add,add_zero]
  have he : stripMap (C.tube.map C.state) (z+(b,0)) = stripMap (W.tube.map 0) z := by
    rw [C.physical,W.centre_map]
    exact hp
  exact ⟨(restored_represents W).change_eq C.read hz hw he.symm,
    C.read.change_eq (restored_represents W) hw hz he⟩

theorem undo (b : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hp : stripMap v.map (z+(b,0)) = stripMap centre z) (a : E) :
    C.insert W b z (C.extract W b z a) = a := by
  obtain ⟨hf,hb⟩ := C.frame_pair W b hz hp
  rw [hf,hb]
  let e : E ≃L[ℝ] E := W.tube.frame 0 z
  let f : E ≃L[ℝ] E := C.tube.frame C.state (z+(b,0))
  change e (f.symm (f (e.symm a))) = a
  rw [f.symm_apply_apply,e.apply_symm_apply]

end StripLocation

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
