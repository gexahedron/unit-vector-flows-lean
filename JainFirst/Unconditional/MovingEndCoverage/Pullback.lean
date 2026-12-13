module

public import JainFirst.Unconditional.MovingEndCoverage.ReadPhase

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

/-! The same linear functional is read off from the actual solution for every sufficiently long neck. -/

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

local instance endPullbackFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endPullbackJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endPullbackJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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

theorem read_phase
    (hc : ∀ z ∈ tsupport J.cutoff, stripMap u.map z = stripMap centre (z-(b,0)))
    (G : PhaseChart)
    (hG : G.source = Floer.openStrip ×ˢ ball (0 : E) W.tube.radius)
    (hg : (G : Point × E → Point × M) = fun p ↦ (p.1, W.tube.tube p))
    (a : ℝ) (s : StripW1p δ planes 4) (hs : s ∈ T.region)
    (htr : ∀ z ∈ tsupport J.cutoff,
      let v := T.fullBoundedValue s (z-(a,0))
      let w := W.tube.frame 0 (z-(b,0)) ((T.frame 0 (z-(a,0))).symm v)
      w ∈ ball (0 : E) W.tube.radius ∧ W.tube.tube (z-(b,0),w) = T.tube (z-(a,0),v))
    (m : C(Point,M)) (hm : ∀ z ∈ tsupport J.cutoff, m z = stripMap (T.map s) (z-(a,0))) :
    (∫ z, J.cutoff (z+(a,0)) * (Real.exp (-δ * |z.1|) *
      J.covector (C.tube.frame C.state (z+(a,0)) ((T.frame 0 z).symm (s.val z).1))) ∂ν) =
    variablePhase (I := I) J.cutoff (C.testField W J b) G b m := by
  refine (shifted_pairing J T a s (C.tube.frame C.state)).trans ?_
  unfold variablePhase
  apply setIntegral_congr_fun (isClosed_tsupport _).measurableSet
  intro z hz
  have hw (r : ℝ) : z-(r,0) ∈ Floer.openStrip := by
    change (z-(r,0)).2 ∈ Ioo (0:ℝ) 1
    rw [Prod.snd_sub,sub_zero]
    exact J.interior hz
  have hc' : z-(a,0) ∈ Floer.closedStrip := Ioo_subset_Icc_self (hw a)
  let v := T.fullBoundedValue s (z-(a,0))
  let w := (W.tube.frame 0 (z-(b,0)) : E ≃L[ℝ] E) ((T.frame 0 (z-(a,0))).symm v)
  have hsrc : (z-(b,0),w) ∈ G.source := by
    rw [hG]
    exact ⟨hw b,(htr z hz).1⟩
  have hf : G (z-(b,0),w) = (z-(b,0),m z) := by
    rw [hg,hm _ hz,T.stripMap_eq_tube_fullBoundedValue hs hc']
    exact Prod.ext rfl (htr z hz).2
  have he : (G.symm (z-(b,0),m z)).2 = w :=
    congrArg Prod.snd ((congrArg (fun q ↦ G.symm q) hf).symm.trans (G.left_inv hsrc))
  have hi : (W.tube.frame 0 (z-(b,0))).symm w = (T.frame 0 (z-(a,0))).symm v :=
    (W.tube.frame 0 (z-(b,0)) : E ≃L[ℝ] E).symm_apply_apply _
  exact (congrArg (fun x ↦ J.cutoff z * J.covector (C.tube.frame C.state z x)) hi.symm).trans
    ((congrArg (fun a ↦ J.cutoff z * a) (C.testField_apply W J b hz (hc z hz) w)).symm.trans
      (congrArg (fun x ↦ J.cutoff z * C.testField W J b z x) he.symm))

end StripLocation

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
