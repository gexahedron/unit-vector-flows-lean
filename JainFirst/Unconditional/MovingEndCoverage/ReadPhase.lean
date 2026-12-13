module

public import JainFirst.Unconditional.MovingEndCoverage.Covector
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseAttachment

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

/-! Identify the weighted phase with the fixed physical readout on the same support. -/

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

local instance endReadPhaseFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endReadPhaseJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endReadPhaseJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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


open JainFirst.Unconditional.ContinuationPhaseNormalization
  JainFirst.Unconditional.ContinuationLimitUniqueness
  JainFirst.Unconditional.ContinuationBreakingTraces
  JainFirst.Unconditional.MovingEndCoverage

local notation "IP" => 𝓘(ℝ,Point)
local notation "PhaseChart" => PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, E))
  (ModelWithCorners.prod IP I) (Point × E) (Point × M) ∞


variable {planes : Bool → ℝ → Submodule ℝ E} (T : SpatialStripTube I (M := M) δ planes)

theorem shifted_pairing
    (a : ℝ) (s : StripW1p δ planes 4) (V : Point → E ≃L[ℝ] E) :
    (∫ z, J.cutoff (z+(a,0)) * (Real.exp (-δ * |z.1|) *
      J.covector (V (z+(a,0)) ((T.frame 0 z).symm (s.val z).1))) ∂ν) =
    ∫ w in tsupport J.cutoff,
      J.cutoff w * J.covector (V w ((T.frame 0 (w-(a,0))).symm
        (T.fullBoundedValue s (w-(a,0))))) ∂ν := by
  let f : Point → E ≃L[ℝ] E := fun z ↦ T.frame 0 z
  let g : Point → ℝ := fun w ↦ J.cutoff w * J.covector
    (V w ((f (w-(a,0))).symm (T.fullBoundedValue s (w-(a,0)))))
  have hm : MeasurableEmbedding (fun z : Point ↦ z+(a,0)) :=
    (Homeomorph.addRight ((a,0) : Point)).measurableEmbedding
  have h : (∫ z, g (z+(a,0)) ∂ν) = ∫ w in tsupport J.cutoff, g w ∂ν := by
    rw [(measurePreserving_nativeStripShift a).integral_comp hm g]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw ↦ by
      simp only [g,image_eq_zero_of_notMem_tsupport hw,zero_mul])).symm
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards [T.fullBoundedValue_ae s] with z hz
  simp only [g,add_sub_cancel_right,hz,map_smul,smul_eq_mul]
  rfl

end StripLocation

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
