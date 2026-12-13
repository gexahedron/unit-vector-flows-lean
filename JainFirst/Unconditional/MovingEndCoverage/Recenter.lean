module

public import JainFirst.Unconditional.MovingEndCoverage.Covector
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesGraph
public import JainFirst.Unconditional.MovingEndInverse.Response
public import JainFirst.Unconditional.ContinuationPhaseNormalization.Native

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

/-! Normalize the original approaching sequence by its physical autonomous phase. -/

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

local instance endRecenterFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endRecenterJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endRecenterJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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


/-- The two signs are fixed by the end on which the autonomous strip occurs. -/
theorem normalize_end
    (hc : ∀ z ∈ tsupport J.cutoff, stripMap u.map z = stripMap centre (z-(b,0)))
    (hn : unit_response u (C.tube.frame C.state) J)
    (side : Bool) (w : ℕ → C(Square,M)) (a : ℕ → ℝ)
    (ha : Tendsto a atTop (if side then atTop else atBot))
    (hReading : CompactReading w a u.map) :
    ∃ (G : PhaseChart) (R : ℕ → ℝ),
      G.source = Floer.openStrip ×ˢ ball (0 : E) W.tube.radius ∧
      (G : Point × E → Point × M) = (fun p ↦ (p.1, W.tube.tube p)) ∧
      Tendsto R atTop atTop ∧ Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,
        variablePhase (I := I) J.cutoff (C.testField W J b) G b
          (physicalTranslate (breakingShift side (R n)) (physicalReadback (w n))) = 0) ∧
      Tendsto (fun n ↦ physicalTranslate (breakingShift side (R n)) (physicalReadback (w n)))
        atTop (𝓝 (physicalReadback u.map)) := by
  obtain ⟨G,hG,hg⟩ := exists_augmentedTubeChart W.tube
  have hm := physicalProfile_tendsto_of_compact_windows w u.map a hReading
  have hcentre : ∀ z ∈ tsupport J.cutoff, W.tube.tube (z-(b,0),0) = stripMap u.map z :=
    fun z hz ↦ (tube_zero W _).trans (hc z hz).symm
  obtain ⟨q,hq,hRoot⟩ := exists_variable_returns W.tube J.cutoff J.smooth J.compact J.interior
    _ (C.testField_smooth W J b) G hG hg u b hcentre (C.testField_normalized W J b hc hn) _ hm
  cases side
  · obtain ⟨R,hR,he,hr,ht⟩ := exists_negative_normalized_necks_of_small_returns
      (fun n ↦ physicalReadback (w n)) (physicalReadback u.map) a q hq hRoot ha hm
    exact ⟨G,R,hG,hg,hR,he,hr.mono (fun _ h ↦ h.2.2),ht⟩
  · obtain ⟨R,hR,he,hr,ht⟩ := exists_positive_normalized_necks_of_small_returns
      (fun n ↦ physicalReadback (w n)) (physicalReadback u.map) a q hq hRoot ha hm
    exact ⟨G,R,hG,hg,hR,he,hr.mono (fun _ h ↦ h.2.2),ht⟩

end StripLocation

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
