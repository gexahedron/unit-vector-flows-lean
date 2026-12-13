module
public import JainFirst.Unconditional.FixedContinuationInverse.FlowControl
public import JainFirst.Unconditional.CompactCompositionInverse.Defect
import all JainFirst.Native.BlockF2ClosedCore

/-! Use exact agreement with the Hamiltonian on the selected half of the strip. -/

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

local instance fixFlowDefectFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance fixFlowDefectJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance fixFlowDefectJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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





open JainFirst.Unconditional.ContinuationPhysicalPhase
  JainFirst.Unconditional.ContinuationCoherentCorrections
  JainFirst.Unconditional.FixedContinuationInverse

namespace BreakingNeck

variable {Y : ℝ → C(ChordInterval × ChordInterval,M)}
  {T : BreakingFrameFamily incl F D δ lower upper lowerBrane upperBrane input output Y}
  {P₀ : StripData form} {L₀ L₁ : Set M} {x₀ y₀ : HamiltonianChord P₀ L₀ L₁}
  {u : Strip P₀ x₀ y₀} {hδ : 0 ≤ δ} {side : Bool}

set_option quotPrecheck false
local notation "SliceAt" u:max T:max d:max hδ:max => OriginalPhysicalPhaseSlice u
  (fun R : Ici (BreakingFrameFamily.start T) ↦
    (BreakingFrameFamily.frames T R R.property).tube) (breakingShift d) hδ

open JainFirst.Unconditional.MovingCompositionInverse
  JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Native.Slice.Block
  JainFirst.Unconditional.ContinuationBreakingSlicedInverse

open JainFirst.Unconditional.CompactCompositionFrames
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Floer.V4

variable [BoundarylessManifold I M] [CompactSpace M] {g : HamiltonianChord P₀ L₀ L₁}
  (W : BreakingFrameFamily incl F D δ lower upper lowerBrane upperBrane input output Y)
  (d : Bool) (Z : MiddleChart P₀ g) (hω : form.IsSymplectic)

local notation "S₀" => Floer.closedStrip
local notation "Ω" T:max => domain d T
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate hω
local notation "Triple" => (E × E × E)

theorem flow_defect
    (hsmall : flowSmall W d Z hω) (hv : vertical W.coefficients)
    {L' H' : BraneData I M}
    (he : fixedEnd D P₀ lower upper lowerBrane upperBrane L' H' d)
    (N : Symbol) (hn : ∀ᵐ z ∂ν, ∀ j : Triple,
      N z j = j.2.1 + Z.field hND (z.2,0) j.2.2) :
    ∀ ε > (0 : ℝ), ∀ᶠ T in atTop, ∀ᵐ z ∂ν, z ∈ (Ω T) →
      let B := Z.fromModel hND (atDouble W T).tube
      ‖(stripSmoothWeightSpliceSymbol (atDouble W T).stateSymbol δ z).comp
        (stripFibreJetField B z) - (B z).comp (stripSmoothWeightSpliceSymbol N δ z)‖ ≤ ε := by
  obtain ⟨L,hL,hc⟩ := flow_control W d Z hω hsmall hv
  obtain ⟨C,hC,hf⟩ := Z.field_control hND
  let K := max L C
  have hl : L ≤ K := le_max_left _ _
  have hj : C ≤ K := le_max_right _ _
  have hk : 0 ≤ K := hL.trans hl
  let A := K * (1 + K) + K * K * (1 + K) + K
  intro ε hε
  let η := ε/(A+1)
  have hA : 0 ≤ A := by unfold A; positivity
  have hη : 0 < η := by unfold η; positivity
  have hε' : A * η ≤ ε := by
    refine le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le) ?_
    unfold η
    rw [mul_div_cancel₀ _ (by positivity)]
  obtain ⟨r,hr,hf⟩ := hf η hη
  filter_upwards [hc,hsmall (min η r) (lt_min hη hr),he.inner d] with T hb hs hfar
  let S := atDouble W T
  filter_upwards [stripSmoothWeightSpliceSymbol_ae S.stateSymbol δ,
    stripSmoothWeightSpliceSymbol_ae N δ,hn,S.physicalSymbol,Floer.openStrip_ae]
    with z hu hm hn' hp hz
  intro hz'
  have hu' (j : Triple) : stripSmoothWeightSpliceSymbol S.stateSymbol δ z j =
      j.2.1 + S.tube.continuationPrincipalInFrame D z 0 j.2.2 +
      fderiv ℝ (S.tube.continuationZerothResidualInFrame D z) 0 j.1 -
      stripWeightLogDerivative δ z.1 • j.1 := by rw [hu,hp]
  have hm' (j : Triple) : stripSmoothWeightSpliceSymbol N δ z j =
      j.2.1 + Z.field hND (z.2,0) j.2.2 - stripWeightLogDerivative δ z.1 • j.1 := by
    rw [hm,hn']
  have hx : ∀ᶠ w in 𝓝 z, chordFlow P₀ w.2 0 (S.tube.tube (w,0)) ∈
      Z.chart.source := by
    filter_upwards [(domain_open _ T).mem_nhds hz',stripClosed_mem_nhds hz]
      with w hw hw'
    exact (hs w ⟨hw,hw'⟩).1
  have H := (hs z ⟨hz',Ioo_subset_Icc_self hz⟩).2
  have HF := hf z.2 (Ioo_subset_Icc_self hz) _ (H.1.trans (min_le_right _ _))
  have HB := (hb.2.2 z ⟨hz',hz⟩).2.2
  have hi := (hfar z hz').2.2.2.2 z.2
  have hJ : ∀ y, D.complexStructure.tangentEndomorphism (z,y) =
      P₀.complexStructure.tangentEndomorphism (z.2,y) := fun y ↦ (hi y).1
  have hH : ∀ y, D.hamiltonian (z,y) = P₀.hamiltonian (z.2,y) := fun y ↦ (hi y).2
  refine (Z.pointwise hND S.tube hz D D
    hJ hJ hH _ _ hu' hm' hx hk hη.le
    (HB.1.trans hl) (HB.2.2.trans hl) ((H.2 hz).trans (min_le_left _ _))
    ⟨HF.1,HF.2.1.trans hj,HF.2.2.1.trans hj,HF.2.2.2⟩ (by rw [sub_self,norm_zero]; exact hη.le)).trans hε'


end BreakingNeck

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
