module
public import JainFirst.Unconditional.MovingEndInverse.Image
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalFrameIndex
public import JainFirst.Native.BlockF2FibreFieldBounds
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalStateIndex
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalStateJet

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

/-! A bounded change of the actual source and target frames at two arbitrary coordinates of one strip. -/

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

local instance endFibreFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endFibreJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endFibreJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))


variable {P Q : Bool → ℝ → Submodule ℝ E}
  {S : SpatialStripTube I (M := M) δ P}
  {U : SpatialStripTube I (M := M) δ Q}
  {x : StripW1p δ P 4} {y : StripW1p δ Q 4}


open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripOpen_ae memLp_top_stripFibreJetField_of_bound)
open JainFirst.Unconditional.ContinuationActualIndexAttachment

local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {g : FrameImage E Amb X} {h : FrameImage E Amb F}
  {q : Point → X} {r : Point → F}

theorem FrameImage.Admits.jet_bounds (hg : g.Admits q) (hh : h.Admits r) :
    ContDiffOn ℝ ∞ (g.change h q r) Floer.closedStrip ∧ MemLp (g.change h q r) ∞ ν ∧
      MemLp (stripFibreJetField (g.change h q r)) ∞ ν := by
  obtain ⟨B,_,H⟩ := FrameImage.uniform_change g h
  obtain ⟨hs,hb⟩ := H q r hg hh
  have ho : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hc : Floer.openStrip ⊆ Floer.closedStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have h₁ : ContDiffOn ℝ 1 (g.change h q r) Floer.openStrip := (hs.of_le (by simp)).mono hc
  refine ⟨hs, ?_, memLp_top_stripFibreJetField_of_bound _ h₁ (B+B) ?_⟩
  · apply memLp_top_of_bound (h₁.continuousOn.aestronglyMeasurable ho.measurableSet) B
    filter_upwards [stripOpen_ae] with z hz
    exact (hb z (hc hz)).1
  · intro z hz
    have H := hb z (hc hz)
    rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)] at H
    exact add_le_add H.1 H.2

theorem FrameImage.Represents.change_apply
    (hg : g.Represents incl S x q) (hh : h.Represents incl U y r)
    (he : S.map x = U.map y) {z : Point} (hz : z ∈ Floer.closedStrip) (a : E) :
    h.change g r q z a = U.frame y z ((S.frame x z).symm a) := by
  exact DFunLike.congr_fun (hh.change_eq hg hz hz (by rw [he])) a

def matchingTraces (S : SpatialStripTube I (M := M) δ P) (x : StripW1p δ P 4)
    (U : SpatialStripTube I (M := M) δ Q) (y : StripW1p δ Q 4) : Prop :=
  ∀ s : ℝ, (∀ a, S.frame x (s,0) a ∈ P false s ↔ U.frame y (s,0) a ∈ Q false s) ∧
    (∀ a, S.frame x (s,1) a ∈ P true s ↔ U.frame y (s,1) a ∈ Q true s)

def FrameImage.Represents.fibre
    (hg : g.Represents incl S x q) (hh : h.Represents incl U y r)
    (he : S.map x = U.map y) (ht : matchingTraces S x U y) : StripFibreMap P Q where
  toFun := h.change g r q
  smooth := (hh.1.jet_bounds hg.1).1
  valueBound := (hh.1.jet_bounds hg.1).2.1
  jetBound := (hh.1.jet_bounds hg.1).2.2
  mapsPlanes := by
    intro s
    constructor
    · intro a ha
      rw [hg.change_apply hh he (show (s,(0:ℝ)) ∈ Floer.closedStrip from left_mem_Icc.mpr zero_le_one)]
      exact ((ht s).1 _).mp (by rwa [ContinuousLinearEquiv.apply_symm_apply])
    · intro a ha
      rw [hg.change_apply hh he (show (s,(1:ℝ)) ∈ Floer.closedStrip from right_mem_Icc.mpr zero_le_one)]
      exact ((ht s).2 _).mp (by rwa [ContinuousLinearEquiv.apply_symm_apply])

theorem FrameImage.Represents.change_inverse
    (hg : g.Represents incl S x q) (hh : h.Represents incl U y r)
    (he : S.map x = U.map y) :
    ∀ᵐ z ∂ν, ∀ a, g.change h q r z (h.change g r q z a) = a := by
  filter_upwards [stripOpen_ae] with z hz a
  have hc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  rw [hh.change_apply hg he.symm hc,hg.change_apply hh he hc,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.apply_symm_apply]

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
