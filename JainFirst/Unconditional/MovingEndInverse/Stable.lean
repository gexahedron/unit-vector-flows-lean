module
public import JainFirst.Unconditional.MovingEndInverse.Location
public import JainFirst.Unconditional.MovingEndInverse.Slope
public import JainFirst.Unconditional.CompactCompositionInverse.Derivative
public import JainFirst.Unconditional.MovingEndInverse.Distances
public import JainFirst.Unconditional.MovingCompositionInverse.Bound
public import JainFirst.Unconditional.MovingEndInverse.NeckPatch
public import JainFirst.Unconditional.MovingEndInverse.Grow
public import JainFirst.Unconditional.MovingEndInverse.MemberPart
public import JainFirst.Unconditional.MovingEndInverse.OrbitPart
public import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative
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

/-! Tail agreement with the autonomous equation on both patches. -/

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

local instance endStableFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endStableJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endStableJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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

open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

variable {L' H' : BraneData I M}

def stable (D : ContinuationData form) (P : StripData form)
    (lo hi : ChordInterval → Set M) (l h : ChordInterval → BraneData I M)
    (L H : BraneData I M) : Prop :=
  ∃ r : ℝ, ∀ s, r < |s| →
    lo (stripParameter s) = L.support ∧ hi (stripParameter s) = H.support ∧
    l (stripParameter s) = L ∧ h (stripParameter s) = H ∧
    ∀ t y, D.complexStructure.tangentEndomorphism ((s,t),y) =
      P.complexStructure.tangentEndomorphism (t,y) ∧ D.hamiltonian ((s,t),y) = 0

theorem far {r : ℝ} :
    ∀ᶠ R in atTop, ∀ z : Point,
      z ∈ spatialSpliceFramePatch R (outerIndex side) ∨ z ∈ spatialSpliceFramePatch R 1 →
      r < |(z+(breakingCenter side R,0)).1| := by
  filter_upwards [eventually_gt_atTop (max 0 (2*r))] with R hR z hz
  obtain ⟨hp,hr⟩ := max_lt_iff.mp hR
  exact lt_of_lt_of_le (by linarith : r < R/2) (shifted_patch_far 0 hp side hz).1

theorem stable.neck
    (h : stable D P₀ lower upper lowerBrane upperBrane L' H') :
    stationaryData D P₀ side ∧
    (∀ᶠ R in atTop, ∀ s, (s,0) ∈ domain side R →
      lower (stripParameter s) = L'.support ∧ upper (stripParameter s) = H'.support ∧
      lowerBrane (stripParameter s) = L' ∧ upperBrane (stripParameter s) = H') := by
  obtain ⟨r,hr⟩ := h
  have ht : ∀ᶠ R in atTop, ∀ z ∈ domain side R, r < |z.1| := by
    filter_upwards [far (r := r) side] with R hR z hz
    simpa only [sub_add_cancel] using hR (z-(breakingCenter side R,0)) (Or.inr hz)
  constructor
  · filter_upwards [ht] with R hR z hz
    have e := (hr _ (hR z hz)).2.2.2.2 z.2
    exact ⟨fun y ↦ (e y).1,fun y ↦ (e y).2⟩
  · filter_upwards [ht] with R hR s hs
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hr _ (hR (s,0) hs)
    exact ⟨h₁,h₂,h₃,h₄⟩

theorem stable.exterior
    (h : stable D P₀ lower upper lowerBrane upperBrane L' H')
    (h₀ : ∀ t y, P₀.hamiltonian (t,y) = 0) :
    ∀ᶠ R in atTop, ∀ z ∈ spatialSpliceFramePatch R (outerIndex side),
      let y := z+(breakingCenter side R,0)
      AgreesAt D (ContinuationData.ofStripData P₀) y (y+(breakingShift side (2*R),0)) ∧
      lowerBrane (stripParameter y.1) = L' ∧ upperBrane (stripParameter y.1) = H' := by
  obtain ⟨r,hr⟩ := h
  filter_upwards [far (r := r) side] with R hR z hz
  intro y
  obtain ⟨_,_,a,b,e⟩ := hr y.1 (hR z (Or.inl hz))
  refine ⟨⟨?_,?_⟩,a,b⟩
  · intro x
    exact (e y.2 x).2.trans (h₀ _ x).symm
  · intro x
    rw [JainFirst.Unconditional.RelativeIdentityRegularity.identity_complexStructure,
      Prod.snd_add, add_zero]
    exact (e y.2 x).1

end BreakingNeck

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
