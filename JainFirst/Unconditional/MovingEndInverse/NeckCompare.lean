module
public import JainFirst.Unconditional.MovingEndInverse.Location
public import JainFirst.Unconditional.MovingEndInverse.Slope
public import JainFirst.Unconditional.CompactCompositionInverse.Derivative
public import JainFirst.Unconditional.MovingEndInverse.Distances
public import JainFirst.Unconditional.MovingCompositionInverse.Bound
public import JainFirst.Unconditional.MovingEndInverse.NeckDefect
public import JainFirst.Unconditional.MovingEndInverse.NeckSlope
import all JainFirst.Native.BlockF2WeightGauge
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

/-! Translate the neck comparison and account for the difference between smooth and signed weights. -/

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

local instance endNeckCompareFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endNeckCompareJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endNeckCompareJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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

theorem compare (hδ : 0 ≤ δ)
    (hv : vertical A) (hs : small U side N) (he : stationaryData D P₀ side)
    (M₀ : Symbol) (hn : ∀ᵐ z ∂ν, ∀ j : Triple,
      M₀ z j = j.2.1 + N.field (z.2,0) j.2.2) :
    WeightComparison δ 1 (breakingCenter side) (fun R ↦ (U R).stateSymbol)
      (stripDirectionalSymbol M₀ (breakingSlope side δ)) (fun R ↦ N.fromModel (U R).tube) := by
  obtain ⟨L,hL,hb⟩ := control U side N hs hv
  intro ε hε
  let η := (ε/2)/(L+1)
  have hη : 0 < η := by unfold η; positivity
  have hLη : η * L ≤ ε / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le) ?_
    exact (div_mul_cancel₀ _ (by positivity : L+1 ≠ 0)).le
  filter_upwards [hb,physical_defect U side N hv hs he M₀ hn (ε/2) (half_pos hε),
    eventually_ge_atTop (16 * (δ / η + 1)),eventually_gt_atTop 0] with R hB hR hr hpos
  let c := breakingCenter side R
  let B := N.fromModel (U R).tube
  have ht := (measurePreserving_nativeStripShift c).quasiMeasurePreserving.tendsto_ae
  filter_upwards [nativeStripTranslateLp_ae ∞ c (stripSmoothWeightSpliceSymbol (U R).stateSymbol δ),
    ht.eventually hR, ht.eventually (stripSmoothWeightSpliceSymbol_ae M₀ δ),ht.eventually hn,
    stripDirectionalSymbol_ae M₀ (breakingSlope side δ),hn,Floer.openStrip_ae]
    with z hshift hraw hs' hn' hd hnz hz hp
  have hm : z+(c,0) ∈ domain side R := shift_mem hp
  have ho : z+(c,0) ∈ Floer.openStrip := by
    change (z+(c,0)).2 ∈ Ioo (0:ℝ) 1
    rwa [Prod.snd_add,add_zero]
  have h₁ := hraw hm
  obtain ⟨hfar,hside⟩ := shifted_patch_far δ hpos side (Or.inr hp)
  have h₀ : ‖B (z+(c,0))‖ ≤ L := (hB.2.2 _ ⟨hm,ho⟩).2.2.1
  have h₂ := neck_weight hδ hη hL hr hfar _ h₀
    (stripSmoothWeightSpliceSymbol M₀ δ (z+(c,0)))
    (stripDirectionalSymbol M₀ (breakingSlope side δ) z) (by
      intro j
      rw [hs',hd,hn',hnz,← hside,Prod.snd_add,add_zero,sub_smul]
      abel)
  rw [smoothSplice_zero,centeredSymbol,hshift,shift_fibre_jet]
  change ‖_ - (B (z+(c,0))).comp (stripDirectionalSymbol M₀ (breakingSlope side δ)
    (z+((0 : ℝ),0)))‖ ≤ ε
  rw [show ((0:ℝ),(0:ℝ)) = (0 : Point) from rfl,add_zero]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ (h₂.trans hLη)).trans (add_halves ε).le)

end BreakingNeck

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
