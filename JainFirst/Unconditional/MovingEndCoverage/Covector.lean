module

public import JainFirst.Unconditional.MovingEndCoverage.Return
public import JainFirst.Unconditional.MovingEndInverse.FrameTest
public import JainFirst.Unconditional.MovingEndInverse.OrbitUnit
public import JainFirst.Unconditional.ContinuationBreakingTraces.Fixed
public import JainFirst.Unconditional.MovingEndInverse.Location
public import JainFirst.Unconditional.MovingEndInverse.Test
public import JainFirst.Unconditional.MovingEndInverse.Fibre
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

/-! Write the prescribed autonomous phase in the fixed comparison chart. -/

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

local instance endCovectorFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endCovectorJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endCovectorJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))


open JainFirst.Native.StripAnalysis
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν
local notation "Endo" => (E →L[ℝ] E)
local notation "Δ" R:max i:max => ((![R,0,-R] : Fin 3 → ℝ) i)
variable {K D : ContinuationData form} {lo hi lower upper : ChordInterval → Set M}
  {l h lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output i₀ o₀ : C(ChordInterval, M)} {v : ContinuationStrip K lo hi i₀ o₀}


namespace StripLocation

open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
  JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData

variable {B : StripData form} {L₀ L₁ : Set M} {x y : HamiltonianChord B L₀ L₁}
  {u : Strip B x y} (C : StripLocation incl X δ u.toContinuation l h)
  {A : FixedCoefficients incl F} {centre : C(Square,M)}
  (W : FramedSectionAt D δ lower upper lowerBrane upperBrane input output A centre)
  (J : InteriorPhaseTest E) (b : ℝ)


def testField (z : Point) : E →L[ℝ] ℝ :=
  J.covector.comp (C.extract W b (z-(b,0)))

theorem testField_smooth : ContDiffOn ℝ ∞ (C.testField W J b) (tsupport J.cutoff) := by
  have hc : ContDiffOn ℝ ∞ (C.extract W b) Floer.closedStrip :=
    ((C.read.1.shift b).jet_bounds (restored_represents W).1).1
  have hs : MapsTo (fun z : Point ↦ z-(b,0)) (tsupport J.cutoff) Floer.closedStrip := by
    intro z hz
    change (z-(b,0)).2 ∈ Icc (0:ℝ) 1
    rw [Prod.snd_sub,sub_zero]
    exact Ioo_subset_Icc_self (J.interior hz)
  exact contDiffOn_const.clm_comp (hc.comp (contDiff_id.sub contDiff_const).contDiffOn hs)

theorem testField_apply {z : Point} (hz : z ∈ tsupport J.cutoff)
    (hp : stripMap u.map z = stripMap centre (z-(b,0))) (a : E) :
    C.testField W J b z a =
      J.covector (C.tube.frame C.state z ((W.tube.frame 0 (z-(b,0))).symm a)) := by
  have hc : z-(b,0) ∈ Floer.closedStrip := by
    change (z-(b,0)).2 ∈ Icc (0:ℝ) 1
    rw [Prod.snd_sub,sub_zero]
    exact Ioo_subset_Icc_self (J.interior hz)
  have he : stripMap u.toContinuation.map (z-(b,0)+(b,0)) = stripMap centre (z-(b,0)) := by
    rw [sub_add_cancel]
    exact hp
  have h := C.phase_frame_apply W b hc he a
  rw [sub_add_cancel] at h
  exact congrArg J.covector h

theorem testField_normalized
    (hc : ∀ z ∈ tsupport J.cutoff, stripMap u.map z = stripMap centre (z-(b,0)))
    (hn : unit_response u (C.tube.frame C.state) J) :
    (∫ z, J.cutoff z * C.testField W J b z
      (W.tube.frame 0 (z-(b,0)) (mfderiv 𝓘(ℝ,Point) I (stripMap u.map) z (1,0)))) = 1 := by
  have h := hn.2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
    rw [image_eq_zero_of_notMem_tsupport (mt (@J.interior z) hz), zero_mul])] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport J.cutoff
  · rw [C.testField_apply W J b hz (hc z hz),
      mfderivWithin_of_mem_nhds (stripClosed_mem_nhds (J.interior hz))]
    exact congrArg (fun a ↦ J.cutoff z * J.covector (C.tube.frame C.state z a))
      ((W.tube.frame 0 (z-(b,0))).symm_apply_apply _)
  · rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,zero_mul]

end StripLocation

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
