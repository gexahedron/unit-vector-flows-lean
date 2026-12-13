module
public import JainFirst.Unconditional.FixedContinuationInverse.MovingStationary
public import JainFirst.Unconditional.CompactCompositionInverse.Reader
public import JainFirst.Unconditional.CompactCompositionInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Chosen
public import JainFirst.Unconditional.CompactEndInverse.Centre
import all JainFirst.Native.BlockF2ClosedCore

/-! Keep the physical time coordinate in addition to the feature of the fixed comparison. The chord flow depends on that time. -/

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

local instance fixFlowControlFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance fixFlowControlJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance fixFlowControlJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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

def flowSmall : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ T in atTop, ∀ z ∈ (Ω T) ∩ S₀,
    chordFlow P₀ z.2 0 ((atDouble W T).tube.tube (z,0)) ∈ Z.chart.source ∧
      ‖Z.coordinates hND (atDouble W T).tube (z,0)‖ ≤ ε ∧
      (z ∈ Floer.openStrip →
        ‖chartBaseFDeriv (Z.coordinates hND (atDouble W T).tube) z 0‖ ≤ ε)

theorem flow_control (hs : flowSmall W d Z hω) (hv : vertical W.coefficients) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ T in atTop, Controlled (Z.coordinates hND (atDouble W T).tube) (Ω T) B := by
  let _ : Nonempty M := ⟨g.val chordStart⟩
  let A := W.coefficients
  let q (x : (ℝ × F) × E) := A.readout (x.1.2,x.2)
  have hq : ContDiff ℝ ∞ q :=
    A.readout_smooth.comp (contDiff_fst.snd.prodMk contDiff_snd)
  obtain ⟨Oa,hOa,hiO,_,ρ,hρ,hleft⟩ :=
    (incl).exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let Y₁ (b : (ℝ × F) × E) := chordFlow P₀ b.1.1 0 (ρ (q b))
  let C := Z.chart ∘ Y₁
  let L₀ := (Icc (0:ℝ) 1) ×ˢ A.featureSet
  have ha (f : ℝ × F) (hf : f ∈ L₀) :
      ∃ x : M, q (f,0) = incl x ∧ ∃ e : E ≃L[ℝ] TangentSpace I x,
        ∀ v, chartFibreFDeriv q f 0 v = mfderiv I 𝓘(ℝ,Amb) incl x (e v) :=
    hv f.2 hf.2
  obtain ⟨r,hr,L,hL,hNear,hC⟩ := Z.compact_readout hND q hq Prod.fst
    contDiff_fst hOa hρ (fun y _ ↦ hiO (mem_range_self y)) hleft
    (isCompact_Icc.prod A.featureSet_compact) ha
  obtain ⟨B,hB,h⟩ := control_from_compact hL C hC
    (max ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ A.jetBound)
  refine ⟨B,hB,?_⟩
  filter_upwards [hs r hr] with T ht
  let S := atDouble W T
  let χ (z : Point) := (z.2,stripMap S.features z)
  have he (z) (hz : z ∈ S₀) (x : E) (hx : x ∈ ball 0 A.radius) :
      Y₁ (χ z,x) = chordFlow P₀ z.2 0 (S.tube.tube (z,x)) := by
    change chordFlow P₀ z.2 0 (ρ (A.readout (stripMap S.features z,x))) = _
    rw [S.readout_tube z hz x hx,hleft _]
  have hc (z) (hz : z ∈ S₀) (x : E) (hx : x ∈ ball 0 A.radius) :
      Z.coordinates hND S.tube (z,x) = C (χ z,x) := by
    change Z.coordinates hND S.tube (z,x) = Z.chart (Y₁ (χ z,x))
    rw [he z hz x hx,MiddleChart.undone _ _ _ hz]
  refine h _ (domain_open d T) χ (contDiff_snd.contDiffOn.prodMk S.features_smooth) ?_ ?_ _ ?_
  · intro z hz
    have hu := (S.features_smooth.differentiableOn (by simp) z (Ioo_subset_Icc_self hz.2)).differentiableAt
      (stripClosed_mem_nhds hz.2)
    have hχ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.prodMk hu.hasFDerivAt).fderiv
    change fderiv ℝ χ z = _ at hχ
    rw [hχ,ContinuousLinearMap.opNorm_prod]
    refine max_le_max le_rfl ?_
    rw [← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz.2)]
    exact S.features_deriv_le (Ioo_subset_Icc_self hz.2)
  · intro z hz
    apply hNear _ ⟨hz.2,S.features_mem _⟩
    · change Y₁ (χ z,0) ∈ Z.chart.source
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
