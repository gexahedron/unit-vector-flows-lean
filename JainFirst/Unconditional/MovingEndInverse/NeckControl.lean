module
public import JainFirst.Unconditional.MovingEndInverse.Location
public import JainFirst.Unconditional.MovingEndInverse.Slope
public import JainFirst.Unconditional.CompactCompositionInverse.Derivative
public import JainFirst.Unconditional.MovingEndInverse.Distances
public import JainFirst.Unconditional.MovingCompositionInverse.Bound
import all JainFirst.Native.BlockF2ClosedCore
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

/-! Control the changes of frame on the growing region centred at the actual breaking point. -/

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

local instance endNeckControlFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endNeckControlJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endNeckControlJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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


open JainFirst.Unconditional.MovingCompositionInverse
open JainFirst.Unconditional.CompactCompositionInverse
open JainFirst.Native.Slice.Block

namespace BreakingNeck

local notation "S₀" => Floer.closedStrip
local notation "Triple" => (E × E × E)

variable [BoundarylessManifold I M] {P₀ : StripData form} {L₀ L₁ : Set M}
  {g : HamiltonianChord P₀ L₀ L₁}
  {A : FixedCoefficients incl F} {Y : ℝ → C(ChordInterval × ChordInterval,M)}
  (U : ∀ R, FramedSectionAt D δ lower upper lowerBrane upperBrane input output A (Y R))
  (side : Bool) (N : NeckChart P₀ g)

def domain (d : Bool) (R : ℝ) : Set Point :=
  (fun z : Point ↦ z-(breakingCenter d R,0)) ⁻¹' spatialSpliceFramePatch R 1

theorem domain_open (d : Bool) (R : ℝ) : IsOpen (domain d R) :=
  (isOpen_spatialSpliceFramePatch R 1).preimage (continuous_id.sub continuous_const)

theorem shift_mem {d : Bool} {R : ℝ} {z : Point} (hz : z ∈ spatialSpliceFramePatch R 1) :
    z+(breakingCenter d R,0) ∈ domain d R := by
  change z+(_,_)-(_ ,_) ∈ spatialSpliceFramePatch R 1
  rwa [add_sub_cancel_right]

local notation "Ω" T:max => domain side T

def small : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ T in atTop, ∀ z ∈ (Ω T) ∩ S₀,
    (U T).tube.tube (z,0) ∈ N.chart.source ∧
      ‖N.coordinates (U T).tube (z,0)‖ ≤ ε ∧
        (z ∈ Floer.openStrip → ‖chartBaseFDeriv (N.coordinates (U T).tube) z 0‖ ≤ ε)

def vertical (A : FixedCoefficients incl F) : Prop :=
  ∀ f ∈ A.featureSet, ∃ x : M, A.readout (f,0) = incl x ∧
    ∃ e : E ≃L[ℝ] TangentSpace I x,
      ∀ v, chartFibreFDeriv A.readout f 0 v = mfderiv I 𝓘(ℝ,Amb) incl x (e v)

theorem control (hs : small U side N) (hv : vertical A) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ T in atTop, Controlled (N.coordinates (U T).tube) (Ω T) B := by
  let _ : Nonempty M := ⟨g.val chordStart⟩
  let q := A.readout
  obtain ⟨Oa,hOa,hiO,_,ρ,hρ,hleft⟩ :=
    (incl).exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let Y₁ (b : F × E) := ρ (q b)
  let C := N.chart ∘ Y₁
  obtain ⟨r,hr,L,hL,hNear,hC⟩ := N.compact_readout q A.readout_smooth
    hOa hρ (fun y _ ↦ hiO (mem_range_self y)) hleft A.featureSet_compact hv
  obtain ⟨B,hB,h⟩ := control_from_compact hL C hC A.jetBound
  refine ⟨B,hB,?_⟩
  filter_upwards [hs r hr] with T ht
  let χ := stripMap (U T).features
  have he (z) (hz : z ∈ S₀) (x : E) (hx : x ∈ ball 0 A.radius) :
      Y₁ (χ z,x) = (U T).tube.tube (z,x) := by
    change ρ (A.readout (χ z,x)) = _
    rw [(U T).readout_tube z hz x hx,hleft _]
  have hc (z) (hz : z ∈ S₀) (x : E) (hx : x ∈ ball 0 A.radius) :
      N.coordinates (U T).tube (z,x) = C (χ z,x) := by
    change N.chart ((U T).tube.tube (z,x)) = N.chart (Y₁ (χ z,x))
    rw [he z hz x hx]
  refine h _ (domain_open side T) χ (U T).features_smooth ?_ ?_ _ ?_
  · intro z hz
    rw [← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz.2)]
    exact (U T).features_deriv_le (Ioo_subset_Icc_self hz.2)
  · intro z hz
    apply hNear _ ((U T).features_mem _)
    · change Y₁ (χ z,0) ∈ N.chart.source
      rw [he z hz.2 _ (mem_ball_self A.radius_pos)]
      exact (ht z hz).1
    · change ‖C (χ z,0)‖ ≤ r
      rw [← hc z hz.2 _ (mem_ball_self A.radius_pos)]
      exact (ht z hz).2.1
  · intro z hz
    filter_upwards [ball_mem_nhds (0 : E) A.radius_pos] with x hx
    exact hc z hz.2 x hx

end BreakingNeck

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
