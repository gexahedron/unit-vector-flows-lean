module
public import JainFirst.Unconditional.MovingEndInverse.Location
public import JainFirst.Unconditional.MovingEndInverse.Slope
public import JainFirst.Unconditional.CompactCompositionInverse.Derivative
public import JainFirst.Unconditional.MovingEndInverse.Distances
public import JainFirst.Unconditional.MovingCompositionInverse.Bound
public import JainFirst.Unconditional.MovingEndInverse.NeckDefect
public import JainFirst.Unconditional.MovingEndFrames.Shifts
public import JainFirst.Unconditional.MovingCompositionInverse.Growing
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

/-! Read the exact compactified preglue at the moving centre and identify its two exterior regions. -/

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

local instance endAlignFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endAlignJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endAlignJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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

def spliced (d : Bool) (C : ChordFlowCoordinates P₀ L₀ L₁ γ V)
    (a b : C(Square,M)) (Y : ℝ → C(Square,M)) : Prop :=
  ∀ᶠ R in atTop, ∀ z ∈ S₀,
    stripMap (Y R) (z+(breakingCenter d R,0)) =
      JainFirst.StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph
        (stripMap a) (stripMap b) R z

theorem spliced_of_held (h : HeldCut Z a b
    (fun R ↦ compactStripShift (breakingCenter side R) (Y R))) :
    spliced side Z a b Y := by
  filter_upwards [held_exterior h] with R ht z hz
  have he := ht.1 z hz
  unfold stripMap at he ⊢
  rw [compactStripShift_finite] at he
  rw [Prod.snd_add,add_zero]
  exact he

def aligned (d : Bool) (w u : C(Square,M)) (Y : ℝ → C(Square,M)) : Prop :=
  (∀ᶠ R in atTop, ∀ z ∈ spatialSpliceFramePatch R (outerIndex (!d)) ∩ S₀,
    stripMap w (z+(breakingCenter d R,0)) = stripMap (Y R) (z+(breakingCenter d R,0))) ∧
  (∀ᶠ R in atTop, ∀ z ∈ spatialSpliceFramePatch R (outerIndex d) ∩ S₀,
    let y := z+(breakingCenter d R,0)
    stripMap u (y+(breakingShift d (2*R),0)) = stripMap (Y R) y)

theorem aligned_of_spliced {w u : C(Square,M)}
    (h : spliced side Z (if side then w else u) (if side then u else w) Y) :
    aligned side w u Y := by
  constructor
  · filter_upwards [h,eventually_ge_atTop (16:ℝ)] with R hR hr z hz
    rw [hR z hz.2]
    cases side
    · have h₀ : R/16 < z.1 := hz.1
      rw [JainFirst.StripGluing.chartPreglue_right _ _ _ (by linarith : 1 ≤ z.1)]
      simp [breakingCenter,breakingShift,sub_eq_add_neg]
    · have h₀ : z.1 < -R/16 := hz.1
      rw [JainFirst.StripGluing.chartPreglue_left _ _ _ (by linarith : z.1 ≤ -1)]
      simp [breakingCenter,breakingShift]
  · filter_upwards [h,eventually_ge_atTop (16:ℝ)] with R hR hr z hz
    intro y
    unfold y
    rw [hR z hz.2]
    cases side
    · have h₀ : z.1 < -R/16 := hz.1
      rw [JainFirst.StripGluing.chartPreglue_left _ _ _ (by linarith : z.1 ≤ -1)]
      have he : z+(-R,0)+(2*R,0) = z+(R,0) := by ext <;> simp; ring
      simp only [breakingCenter,breakingShift,Bool.false_eq_true,ite_false,he]
    · have h₀ : R/16 < z.1 := hz.1
      rw [JainFirst.StripGluing.chartPreglue_right _ _ _ (by linarith : 1 ≤ z.1)]
      have he : z+(R,0)+(-(2*R),0) = z-(R,0) := by ext <;> simp; ring
      simp only [breakingCenter,breakingShift,ite_true,neg_neg,he]

end BreakingNeck

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
