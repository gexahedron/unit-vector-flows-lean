module
public import JainFirst.Unconditional.MovingEndInverse.Location
public import JainFirst.Unconditional.MovingEndInverse.Slope
public import JainFirst.Unconditional.CompactCompositionInverse.Derivative
public import JainFirst.Unconditional.MovingEndInverse.Distances
public import JainFirst.Unconditional.MovingCompositionInverse.Bound
public import JainFirst.Unconditional.MovingEndInverse.NeckDefect
public import JainFirst.Unconditional.MovingEndFrames.Shifts
public import JainFirst.Unconditional.MovingCompositionInverse.Growing
public import JainFirst.Unconditional.MovingEndInverse.Align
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

/-! Uniform smallness on the entire shifted central region of the original preglue. -/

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

local instance endGrowFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endGrowJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endGrowJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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

local notation "Ω" T:max => domain side T

open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {γ : C(ChordInterval,M)} {Z : ChordFlowCoordinates P₀ L₀ L₁ γ V}
  {a b : C(ChordInterval × ChordInterval,M)}


theorem small_of_spliced [FiniteDimensional ℝ V]
    {D₀ D₁ : ContinuationData form} {i o : C(ChordInterval,M)}
    {A₀ A₁ B₀ B₁ : ChordInterval → Set M}
    (u : ContinuationStrip D₀ A₀ A₁ g.val o)
    (v : ContinuationStrip D₁ B₀ B₁ i g.val)
    (huv : ContinuationStripFullEndJets u δ) (hvv : ContinuationStripFullEndJets v δ)
    (C : ChordFlowCoordinates P₀ L₀ L₁ g.val V)
    (hH : ∀ t y, P₀.hamiltonian (t,y) = 0)
    (h : spliced side C u.map v.map Y) :
    ∃ N : NeckChart P₀ g, small U side N := by
  have hh : C.chart.toOpenPartialHomeomorph.IsImage L₁ C.upperPlane := by
    have hf : C.flow 1 = id := funext (zeroCoordinates_flow_eq C hH ⟨zero_le_one,le_rfl⟩)
    have h' := C.upper_image
    rw [hf,preimage_id] at h'
    exact h'
  let N := reframe (g := g) C.chart C.lowerPlane C.upperPlane C.center_mem C.center_zero C.lower_image hh
  let m (R : ℝ) (z : Point) := stripMap (Y R) (z+(breakingCenter side R,0))
  have hm : ∀ᶠ R in atTop, EqOn (m R) (JainFirst.StripGluing.chartPreglue
      C.chart.toOpenPartialHomeomorph (stripMap u.map) (stripMap v.map) R) S₀ := by
    filter_upwards [h] with R hR z hz
    exact hR z hz
  have hsmall := growing_small incl (x := g) u v huv hvv hH C.chart C.lowerPlane C.upperPlane
    C.center_mem C.center_zero C.lower_image hh m hm
  refine ⟨N,?_⟩
  intro ε hε
  filter_upwards [hsmall ε hε] with R hR
  intro z hz
  let c := (breakingCenter side R,(0:ℝ))
  have hz' : z-c ∈ S₀ := by
    change (z-(breakingCenter side R,0)).2 ∈ Icc (0:ℝ) 1
    rw [Prod.snd_sub,sub_zero]
    exact hz.2
  have hs := hR (z-c) hz' hz.1
  have he (w : Point) : (U R).tube.tube (w,0) = m R (w-c) := by
    rw [← NeckChart.centre_value,(U R).centre_map]
    change _ = stripMap (Y R) (w-c+c)
    rw [sub_add_cancel]
  refine ⟨(he z).symm ▸ hs.1,?_,?_⟩
  · change ‖N.chart ((U R).tube.tube (z,0))‖ ≤ ε
    rw [he]
    exact hs.2.1
  · intro ho
    have hzo : z-c ∈ Floer.openStrip := by
      change (z-(breakingCenter side R,0)).2 ∈ Ioo (0:ℝ) 1
      rwa [Prod.snd_sub,sub_zero]
    have he' : (fun w : Point ↦ N.coordinates (U R).tube (w,0)) =
        fun w ↦ (N.chart ∘ m R) (w+ -c) := by
      funext w
      change N.chart ((U R).tube.tube (w,0)) = _
      rw [he,sub_eq_add_neg]
      rfl
    rw [chartBaseFDeriv,he',fderiv_comp_add_right,← sub_eq_add_neg]
    exact hs.2.2 hzo

end BreakingNeck

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
