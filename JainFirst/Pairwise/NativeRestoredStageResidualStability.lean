module

public import JainFirst.Imports.PaperLib.NewtonResidual
public import JainFirst.Pairwise.NativeRestoredStageDisplacement

/-!
# Residual distance for the same retained correction

The error of an arbitrary trial point in the retained inverse slice is
equivalent to its right-inverse residual.  The quadratic estimate and the
Newton smallness condition are explicit hypotheses on the same restored
equation and radius: they are not fields of `RestoredStageCorrectionData`.

The native application permits the completed spaces to vary with the
neck length.  Vanishing trial residuals in the same slices give weighted
source-norm convergence to the supplied corrections, and hence uniform
physical displacement from the same preglues.  No assertion about collar
coverage, quotient reparametrization, higher jets or FullConverge is made.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open OrdinaryStagePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.StageGluing.Frames
open JainFirst.Unconditional.StageGluing.Nonlinear

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  {R δ : ℝ}

/-- An a posteriori estimate for the actual supplied correction, using its
own inverse, source, weight and restored residual.  The estimate is valid
only at a radius where the SAME equation has the stated Newton bounds. -/
theorem RestoredStageCorrectionData.residual_stability
    {B : RestoredPreglue G φ P u v R δ} {M r rate amplitude ρ K : ℝ}
    (C : RestoredStageCorrectionData B M r rate amplitude)
    (hEstimate : RemainderEstimateAt G φ B ρ K) (hK : 0 ≤ K) (hrρ : r ≤ ρ)
    (hsmall : 4 * M * K * r ≤ 1)
    (y : StripW1p δ B.nativeChart.planes 4)
    (hy : y ∈ closedBall 0 r) (hyQ : y ∈ C.inverse.range) :
    (2 / 3 : ℝ) * ‖C.inverse (B.nativeChart.sectionMap y)‖ ≤ ‖C.correction - y‖ ∧
      ‖C.correction - y‖ ≤ 2 * M * ‖B.nativeChart.sectionMap y‖ := by
  have hM : 0 ≤ M := (norm_nonneg C.inverse).trans C.inverse_norm
  have hBall : closedBall (0 : StripW1p δ B.nativeChart.planes 4) r ⊆
      closedBall (0 : StripW1p δ B.nativeChart.planes 4) ρ := closedBall_subset_closedBall hrρ
  obtain ⟨hlower, hupper⟩ := JainFirst.PaperLib.norm_sub_slice_zero_bounds hM hK
    C.inverse_eq C.inverse_norm
    (fun a ha b hb ↦ hEstimate.2 a (hBall ha) b (hBall hb)) hsmall
    C.correction_ball C.correction_range C.equation_zero hy hyQ
  refine ⟨hlower, hupper.trans ?_⟩
  have hQ : ‖C.inverse (B.nativeChart.sectionMap y)‖ ≤ M * ‖B.nativeChart.sectionMap y‖ :=
    (C.inverse.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right C.inverse_norm (norm_nonneg _))
  nlinarith

variable {hw : StageWeight G φ P δ}

/-- Vanishing residuals force trial points to approach the same supplied
corrections in their original, possibly neck-dependent, source norms.
No topology or continuity of the inverse family is assumed. -/
theorem tendsto_retainedTrial_sub_correction_of_residual
    (W : RetainedFrames G φ hw u v) {M r rate amplitude ρ K : ℝ}
    (hK : 0 ≤ K) (hrρ : r ≤ ρ) (hsmall : 4 * M * K * r ≤ 1)
    {ι : Type*} {p : Filter ι} (length : ι → ℝ)
    (hNeck : ∀ i, W.frames.start ≤ length i)
    (C : ∀ i, RestoredStageCorrectionData (W.restored (length i) (hNeck i)) M r rate amplitude)
    (hEstimate : ∀ i, RemainderEstimateAt G φ (W.restored (length i) (hNeck i)) ρ K)
    (y : ∀ i, StripW1p δ (W.restored (length i) (hNeck i)).nativeChart.planes 4)
    (hy : ∀ i, y i ∈ closedBall 0 r) (hyQ : ∀ i, y i ∈ (C i).inverse.range)
    (hres : Tendsto (fun i ↦ ‖(W.restored (length i) (hNeck i)).nativeChart.sectionMap (y i)‖)
      p (𝓝 0)) :
    Tendsto (fun i ↦ ‖(C i).correction - y i‖) p (𝓝 0) := by
  have hlim : Tendsto
      (fun i ↦ 2 * M * ‖(W.restored (length i) (hNeck i)).nativeChart.sectionMap (y i)‖)
      p (𝓝 0) := by simpa only [mul_zero] using hres.const_mul (2 * M)
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun i ↦ ((C i).residual_stability (hEstimate i) hK hrρ hsmall (y i) (hy i) (hyQ i)).2) hlim

/-- Concrete recovery consequence: trial points with vanishing restored
residual in the same retained slices have uniformly vanishing physical
displacement from the same original preglues on the whole closed strip.
This supplies a comparison estimate; finding such trial coordinates for
arbitrary nearby native solutions remains a geometric coverage problem. -/
theorem eventually_retainedTrial_physical_displacement_of_residual
    (W : RetainedFrames G φ hw u v) {M r rate amplitude ρ K : ℝ}
    (hK : 0 ≤ K) (hrρ : r ≤ ρ) (hsmall : 4 * M * K * r ≤ 1) (hRate : 0 < rate)
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (hNeck : ∀ i, W.frames.start ≤ length i)
    (C : ∀ i, RestoredStageCorrectionData (W.restored (length i) (hNeck i)) M r rate amplitude)
    (hEstimate : ∀ i, RemainderEstimateAt G φ (W.restored (length i) (hNeck i)) ρ K)
    (y : ∀ i, StripW1p δ (W.restored (length i) (hNeck i)).nativeChart.planes 4)
    (hy : ∀ i, y i ∈ closedBall 0 r) (hyQ : ∀ i, y i ∈ (C i).inverse.range)
    (hres : Tendsto (fun i ↦ ‖(W.restored (length i) (hNeck i)).nativeChart.sectionMap (y i)‖)
      p (𝓝 0)) {ε' : ℝ} (hε' : 0 < ε') :
    ∀ᶠ i in p, ∀ z ∈ Floer.closedStrip,
      dist (stripMap ((W.restored (length i) (hNeck i)).nativeChart.map (y i)) z)
        (stripMap (W.restored (length i) (hNeck i)).map z) < ε' := by
  have hdiff := tendsto_retainedTrial_sub_correction_of_residual W hK hrρ hsmall
    length hNeck C hEstimate y hy hyQ hres
  have hcorr := tendsto_retainedStageCorrection_norm G φ W hRate length hLength hNeck C
  have hnorm : Tendsto (fun i ↦ ‖y i‖) p (𝓝 0) := by
    have hsum : Tendsto (fun i ↦ ‖(C i).correction - y i‖ + ‖(C i).correction‖)
        p (𝓝 0) := by simpa only [zero_add] using hdiff.add hcorr
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hsum
    simpa only [norm_sub_rev (y i) (C i).correction] using
      (norm_le_norm_sub_add (y i) (C i).correction)
  obtain ⟨η, hη, hPhysical⟩ := retainedFrames_uniform_physical_displacement G φ W hε'
  filter_upwards [hnorm.eventually (gt_mem_nhds hη)] with i hi
  exact hPhysical (length i) (hNeck i) (y i)
    ((hEstimate i).1 ((closedBall_subset_closedBall hrρ) (hy i))) hi

end JainFirst.Pairwise.NativeRestoredStage
