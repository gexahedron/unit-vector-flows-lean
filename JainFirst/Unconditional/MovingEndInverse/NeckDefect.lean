module
public import JainFirst.Unconditional.MovingEndInverse.Location
public import JainFirst.Unconditional.MovingEndInverse.Slope
public import JainFirst.Unconditional.CompactCompositionInverse.Derivative
public import JainFirst.Unconditional.MovingEndInverse.Distances
public import JainFirst.Unconditional.MovingCompositionInverse.Bound
public import JainFirst.Unconditional.MovingEndInverse.NeckControl
public import JainFirst.Unconditional.MovingCompositionInverse.Pointwise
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

/-! Uniform first-order comparison on the displaced middle region before changing the slope. -/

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

local instance endNeckDefectFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endNeckDefectJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endNeckDefectJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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

def stationaryData (D : ContinuationData form) (P : StripData form) (d : Bool) : Prop :=
  ∀ᶠ T in atTop, ∀ z ∈ domain d T, (∀ y, D.complexStructure.tangentEndomorphism (z,y) =
    P.complexStructure.tangentEndomorphism (z.2,y)) ∧ ∀ y, D.hamiltonian (z,y) = 0

theorem physical_defect
    (hv : vertical A) (hs : small U side N) (he : stationaryData D P₀ side)
    (M₀ : Symbol) (hn : ∀ᵐ z ∂ν, ∀ j : Triple,
      M₀ z j = j.2.1 + N.field (z.2,0) j.2.2) :
    ∀ ε > (0 : ℝ), ∀ᶠ T in atTop, ∀ᵐ z ∂ν, z ∈ (Ω T) →
      let B := N.fromModel (U T).tube
      ‖(stripSmoothWeightSpliceSymbol (U T).stateSymbol δ z).comp
        (stripFibreJetField B z) - (B z).comp (stripSmoothWeightSpliceSymbol M₀ δ z)‖ ≤ ε := by
  obtain ⟨L,hL,hc⟩ := control U side N hs hv
  obtain ⟨C,hC,hf⟩ := N.field_control
  let D₁ := max L C
  have hl : L ≤ D₁ := le_max_left _ _
  have hj : C ≤ D₁ := le_max_right _ _
  have hk : 0 ≤ D₁ := hL.trans hl
  let A₁ := D₁ * (1 + D₁) + D₁ * D₁ * (1 + D₁) + D₁
  intro ε hε
  let η := ε/(A₁+1)
  have hA : 0 ≤ A₁ := by unfold A₁; positivity
  have hη : 0 < η := by unfold η; positivity
  have hε' : A₁ * η ≤ ε := by
    refine le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le) ?_
    unfold η
    rw [mul_div_cancel₀ _ (by positivity)]
  obtain ⟨r,hr,hf⟩ := hf η hη
  filter_upwards [hc,hs (min η r) (lt_min hη hr),
    he] with T hb hsmall het
  let S := U T
  filter_upwards [stripSmoothWeightSpliceSymbol_ae S.stateSymbol δ,
    stripSmoothWeightSpliceSymbol_ae M₀ δ,hn,S.physicalSymbol,Floer.openStrip_ae]
    with z hu hm hn' hp hz
  intro hz'
  have hu' (j : Triple) : stripSmoothWeightSpliceSymbol S.stateSymbol δ z j =
      j.2.1 + S.tube.continuationPrincipalInFrame D z 0 j.2.2 +
      fderiv ℝ (S.tube.continuationZerothResidualInFrame D z) 0 j.1 -
      stripWeightLogDerivative δ z.1 • j.1 := by rw [hu,hp]
  have hm' (j : Triple) : stripSmoothWeightSpliceSymbol M₀ δ z j =
      j.2.1 + N.field (z.2,0) j.2.2 - stripWeightLogDerivative δ z.1 • j.1 := by
    rw [hm,hn']
  have hx : ∀ᶠ w in 𝓝 z, S.tube.tube (w,0) ∈
      N.chart.source := by
    filter_upwards [(domain_open side T).mem_nhds hz',stripClosed_mem_nhds hz]
      with w hw hw'
    exact (hsmall w ⟨hw,hw'⟩).1
  have H := (hsmall z ⟨hz',Ioo_subset_Icc_self hz⟩).2
  have HF := hf z.2 (Ioo_subset_Icc_self hz) _ (H.1.trans (min_le_right _ _))
  have HB := (hb.2.2 z ⟨hz',hz⟩).2.2
  obtain ⟨hJ,hH⟩ := het z hz'
  refine (N.pointwise S.tube hz D hJ hH _ _ hu' hm' hx hk hη.le
    (HB.1.trans hl) (HB.2.2.trans hl) ((H.2 hz).trans (min_le_left _ _))
    ⟨HF.1,HF.2.1.trans hj,HF.2.2.1.trans hj,HF.2.2.2⟩).trans hε'

end BreakingNeck

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
