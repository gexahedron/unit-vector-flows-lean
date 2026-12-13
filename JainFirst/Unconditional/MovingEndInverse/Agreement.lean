module
public import JainFirst.Unconditional.MovingEndInverse.Location
public import JainFirst.Unconditional.MovingEndInverse.Slope
public import JainFirst.Unconditional.CompactCompositionInverse.Derivative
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

/-! The centred jet on an exterior patch is the original component jet at its actual translated argument. -/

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

local instance endAgreementFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endAgreementJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endAgreementJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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

theorem exterior_jet (hω : form.IsNondegenerate)
    (hoff : ∀ R, c R + b R = Δ R i)
    (hm : ∀ᶠ R in atTop, ∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.closedStrip,
      stripMap v.map (z+(c R,0)+(b R,0)) = stripMap (Y R) (z+(c R,0)) ∧
        AgreesAt D K (z+(c R,0)) (z+(c R,0)+(b R,0))) :
    MatchesJet i c (fun R ↦ (U R).stateSymbol) C.coefficient
      (fun R ↦ C.insert (U R) (b R)) := by
  filter_upwards [hm] with R hR
  let d := Δ R i
  have he (z : Point) : z+(c R,0)+(b R,0) = z+(d,0) := by
    rw [add_assoc,show ((c R,0) : Point) + (b R,0) = (d,0) from
      Prod.ext (hoff R) (zero_add _)]
  have hn := (measurePreserving_nativeStripShift d).quasiMeasurePreserving.tendsto_ae.eventually C.jet
  have hw := (measurePreserving_nativeStripShift (c R)).quasiMeasurePreserving.tendsto_ae.eventually
    (U R).physicalSymbol
  filter_upwards [hn,hw,stripOpen_ae] with z hcomp hwhole hz hpatch j
  have hz' : z+(c R,0) ∈ Floer.openStrip := by
    change (z+(c R,0)).2 ∈ Ioo (0:ℝ) 1
    rwa [Prod.snd_add,add_zero]
  have hc := hR z ⟨hpatch,Ioo_subset_Icc_self hz⟩
  have hg : (fun w ↦ stripMap (C.tube.map C.state) (w+(b R,0))) =ᶠ[𝓝 (z+(c R,0))]
      stripMap ((U R).tube.map 0) := by
    have ht : Tendsto (fun w : Point ↦ w-(c R,0)) (𝓝 (z+(c R,0))) (𝓝 z) := by
      have hd : ContinuousAt (fun w : Point ↦ w-(c R,0)) (z+(c R,0)) :=
        continuousAt_id.sub continuousAt_const
      simpa only [add_sub_cancel_right] using hd.tendsto
    filter_upwards [ht.eventually ((isOpen_spatialSpliceFramePatch R i).mem_nhds hpatch),
      ht.eventually (stripClosed_mem_nhds hz)] with w hw hw'
    rw [C.physical,(U R).centre_map]
    simpa only [sub_add_cancel] using (hR _ ⟨hw,hw'⟩).1
  have H := C.read.jet (restored_represents (U R)) hω C.core v C.physical D (b R) hz' hg hc.2 j
  have hN : C.coefficient (z+(d,0)) j = _ := hcomp j
  dsimp only at H
  rw [he] at H
  change (U R).stateSymbol (z+(c R,0))
    (stripFibreJetField (C.insert (U R) (b R)) (z+(c R,0)) j) =
    C.insert (U R) (b R) (z+(c R,0)) (C.coefficient (z+(d,0)) j)
  rw [hN]
  refine Eq.trans ?_ H
  exact hwhole _

end StripLocation

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
