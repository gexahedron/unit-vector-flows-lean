module
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

public import JainFirst.Unconditional.MovingEndCoverage.Covector
public import JainFirst.Unconditional.ContinuationPreglueResidual.Norm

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

/-! Bound the change of fibre coordinates at any two copies of the same physical centre. -/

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

local instance endCoverageTransferFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endCoverageTransferJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endCoverageTransferJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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


open JainFirst.Unconditional.ContinuationPreglueResidual

theorem transfer_radius (A : FixedCoefficients incl F) :
    ∃ r > (0:ℝ), r ≤ A.radius ∧
    ∀ {P Q : C(Square,M)}
      (S : FramedSectionAt D δ lower upper lowerBrane upperBrane input output A P)
      (T : FramedSectionAt D δ lower upper lowerBrane upperBrane input output A Q),
      ∀ p ∈ Floer.closedStrip, ∀ q ∈ Floer.closedStrip,
        stripMap P p = stripMap Q q → ∀ v ∈ ball (0:E) r,
        let w := S.tube.frame 0 p ((T.tube.frame 0 q).symm v)
        w ∈ ball (0:E) A.radius ∧
        fiberDerivative A.readout (stripMap S.features p,0) w =
          fiberDerivative A.readout (stripMap T.features q,0) v := by
  obtain ⟨t,ht,B,hB,h⟩ := exists_compact_fiberDerivative_radius A.readout
    A.featureSet_compact A.readout_smooth A.readout_injective
  have hp := A.radius_pos
  refine ⟨min A.radius (A.radius/(B*B)),by positivity,min_le_left _ _,?_⟩
  intro P Q S T p hp' q hq he v hv
  let e : E ≃L[ℝ] E := S.tube.frame 0 p
  let f : E ≃L[ℝ] E := T.tube.frame 0 q
  let w := e (f.symm v)
  have heq : fiberDerivative A.readout (stripMap S.features p,0) w =
      fiberDerivative A.readout (stripMap T.features q,0) v := by
    calc
      _ = (show Amb from mfderiv I 𝓘(ℝ,Amb) incl (stripMap P p) (f.symm v)) :=
        readout_vertical_centre_frame S hp' (f.symm v)
      _ = (show Amb from mfderiv I 𝓘(ℝ,Amb) incl (stripMap Q q) (f.symm v)) :=
        congrArg (fun m ↦ (show Amb from mfderiv I 𝓘(ℝ,Amb) incl m (f.symm v))) he
      _ = fiberDerivative A.readout (stripMap T.features q,0) (f (f.symm v)) :=
        (readout_vertical_centre_frame T hq (f.symm v)).symm
      _ = _ := congrArg _ (f.apply_symm_apply v)
  refine ⟨mem_ball_zero_iff.mpr ?_,heq⟩
  have hw := ((h _ (S.features_mem (stripParameter p.1,chordParameter p.2))).2
    0 (mem_ball_self ht) w).2
  have hx := ((h _ (T.features_mem (stripParameter q.1,chordParameter q.2))).2
    0 (mem_ball_self ht) v).1
  change ‖w‖ ≤ B * ‖fiberDerivative A.readout (stripMap S.features p,0) w‖ at hw
  rw [heq] at hw
  refine (hw.trans (mul_le_mul_of_nonneg_left hx hB.le)).trans_lt ?_
  rw [← mul_assoc]
  exact (lt_div_iff₀' (mul_pos hB hB)).mp (lt_min_iff.mp (mem_ball_zero_iff.mp hv)).2

end StripLocation

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
