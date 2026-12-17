module

public import JainFirst.Pairwise.NativeRestoredStageErrorTransfer
public import JainFirst.Pairwise.NativeRestoredStageEnergyAdd
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Main
public import JainFirst.Unconditional.StageGluing.Nonlinear.ConsumerFit
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Unconditional.StageGluing.RightInverse.Interfaces

/-!
# Actual Newton corrections on the retained proper-stage family

The original exponential physical error, the retained uniform right
inverse and the retained nonlinear estimate now apply to one and the same
restored preglue. They construct completed zeros on exactly
`retainedFrames G φ hw u v`, at the original weight, with the original
frame, tube, offset, moving trace planes and full chord ends unchanged.
The inverse, correction and quantitative estimates are retained together.
Uniqueness is asserted only in the inverse range and the fixed Newton ball.

The literal corrected maps are genuine smooth finite-energy native strips;
their original integral classes and physical energies add at long necks.
There is no base-stage, neck-smoothness, quotient-collar or global uniqueness
claim. A common threshold on the full finite broken carrier is assembled
separately without replacing these corrections.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open OrdinaryStagePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Frames
open JainFirst.Unconditional.StageGluing.Nonlinear
open JainFirst.Unconditional.StageGluing.RightInverse
open JainFirst.Unconditional.StageGluing.RightInverse.Retained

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

/-- A correction of the exact restored equation, retaining its original
inverse and actual completed state. Every estimate refers to this state;
the uniqueness ball is explicitly separated from the full tube region. -/
structure RestoredStageCorrectionData
    (B : RestoredPreglue G φ P u v R δ) (M r rate amplitude : ℝ) where
  inverse : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
    StripW1p δ B.nativeChart.planes 4
  inverse_eq : (fderiv ℝ B.nativeChart.sectionMap 0).comp inverse =
    ContinuousLinearMap.id ℝ _
  inverse_norm : ‖inverse‖ ≤ M
  correction : StripW1p δ B.nativeChart.planes 4
  correction_ball : correction ∈ closedBall 0 r
  correction_region : correction ∈ B.nativeChart.region
  correction_range : correction ∈ inverse.range
  equation_zero : B.nativeChart.sectionMap correction = 0
  norm_by_offset : ‖correction‖ ≤ 2 * M * ‖B.nativeChart.sectionMap 0‖
  correction_norm : ‖correction‖ ≤ amplitude * Real.exp (-(rate * R))
  unique_in_range : ∀ y ∈ closedBall (0 : StripW1p δ B.nativeChart.planes 4) r,
    y ∈ inverse.range → B.nativeChart.sectionMap y = 0 → y = correction

/-- The original physical error and the actual retained inverse/estimate
construct exponentially small zeros on the same retained framed family.
The rate is chosen before the component strips; all numerical bounds and
the Newton ball are chosen before the neck length and the corrections. -/
theorem exists_retainedStage_corrections
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hRegular : AllStripsRegular G φ P hw)
    (stage : Finset E) (hs : stage ≠ ∅)
    (input middle output : mixedStageChord G (P.data stage) stage) :
    ∃ rate > (0 : ℝ),
      ∀ (u : Strip (P.data stage) middle output) (v : Strip (P.data stage) input middle),
        ∃ M > (0 : ℝ), ∃ r > (0 : ℝ), ∃ amplitude > (0 : ℝ),
          ∀ᶠ R : ℝ in atTop,
            ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
              Nonempty (RestoredStageCorrectionData
                ((retainedFrames G φ hw u v).restored R hR) M r rate amplitude) := by
  obtain ⟨rate, hRate, hError⟩ :=
    restoredErrorForEvery G φ P hw stage hs input middle output
  refine ⟨rate, hRate, ?_⟩
  intro u v
  obtain ⟨C₀, hC₀, hOffset⟩ := hError u v
  obtain ⟨M, hM, ρ, hρ, K, hK, hAnalytic⟩ :=
    retainedInverse_and_estimate G φ P hw hRegular stage hs input middle output u v
  have hDen : 0 < 4 * M * K + 1 := by positivity
  let r := min ρ ((4 * M * K + 1)⁻¹)
  have hr : 0 < r := lt_min hρ (inv_pos.mpr hDen)
  have hrρ : r ≤ ρ := min_le_left _ _
  have hSmall : 4 * M * K * r ≤ 1 := calc
    4 * M * K * r ≤ (4 * M * K + 1) * r :=
      mul_le_mul_of_nonneg_right (by linarith) hr.le
    _ ≤ (4 * M * K + 1) * (4 * M * K + 1)⁻¹ :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hDen.le
    _ = 1 := mul_inv_cancel₀ hDen.ne'
  have hExp : Tendsto (fun R : ℝ ↦ Real.exp (-(rate * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hRate)
  have hDefect : ∀ᶠ R : ℝ in atTop,
      (M * C₀) * Real.exp (-(rate * R)) < r / 2 := by
    have hLimit : Tendsto (fun R : ℝ ↦ (M * C₀) * Real.exp (-(rate * R)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hExp.const_mul (M * C₀)
    exact hLimit.eventually (gt_mem_nhds (half_pos hr))
  refine ⟨M, hM, r, hr, 2 * M * C₀, by positivity, ?_⟩
  filter_upwards [hAnalytic, hOffset, hDefect] with R hA hO hD hR
  let B := (retainedFrames G φ hw u v).restored R hR
  obtain ⟨⟨Q, hQ, hQM⟩, hEstimate⟩ := hA hR
  have hDerivative : fderiv ℝ B.nativeChart.sectionMap 0 = spliceDerivative B :=
    (show HasFDerivAt B.nativeChart.sectionMap (spliceDerivative B) 0 from
      spliceDerivative_hasFDerivAt B).fderiv
  have hDQ : (fderiv ℝ B.nativeChart.sectionMap 0).comp Q =
      ContinuousLinearMap.id ℝ _ := by
    rw [hDerivative]
    exact hQ
  have hDefectB : M * ‖B.nativeChart.sectionMap 0‖ ≤ r / 2 := calc
    M * ‖B.nativeChart.sectionMap 0‖ ≤ M * (C₀ * Real.exp (-(rate * R))) :=
      mul_le_mul_of_nonneg_left (hO B) hM.le
    _ = (M * C₀) * Real.exp (-(rate * R)) := by ring
    _ ≤ r / 2 := hD.le
  obtain ⟨x, hxBall, hxRegion, hxRange, hxZero, hxNorm, hxUnique⟩ :=
    exists_zero_of_remainderEstimateAt G φ B hEstimate hK hM.le hr.le hrρ Q hDQ hQM
      hSmall hDefectB
  refine ⟨{
    inverse := Q
    inverse_eq := hDQ
    inverse_norm := hQM
    correction := x
    correction_ball := hxBall
    correction_region := hxRegion
    correction_range := hxRange
    equation_zero := hxZero
    norm_by_offset := hxNorm
    correction_norm := ?_
    unique_in_range := hxUnique }⟩
  calc
    ‖x‖ ≤ 2 * M * ‖B.nativeChart.sectionMap 0‖ := hxNorm
    _ ≤ 2 * M * (C₀ * Real.exp (-(rate * R))) :=
      mul_le_mul_of_nonneg_left (hO B) (by positivity)
    _ = (2 * M * C₀) * Real.exp (-(rate * R)) := by ring

/-- Every retained correction gives its literal smooth finite-energy
native strip, with the same full chord paths and the same physical map. -/
def retainedStageCorrection_nativeStrip
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {P : OrdinaryStageFamily G φ axes F aL} {stage : Finset E}
    {input middle output : mixedStageChord G (P.data stage) stage}
    {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
    {δ : ℝ}
    {hw : StageWeight G φ P δ}
    (W : RetainedFrames G φ hw u v) (R : ℝ) (hR : W.frames.start ≤ R)
    {M r rate amplitude : ℝ}
    (C : RestoredStageCorrectionData (W.restored R hR) M r rate amplitude) :
    Strip (P.data stage) input output :=
  retainedFrames_nativeStrip G φ W R hR C.correction C.correction_region C.equation_zero

@[simp] theorem retainedStageCorrection_nativeStrip_map
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {P : OrdinaryStageFamily G φ axes F aL} {stage : Finset E}
    {input middle output : mixedStageChord G (P.data stage) stage}
    {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
    {δ : ℝ}
    {hw : StageWeight G φ P δ}
    (W : RetainedFrames G φ hw u v) (R : ℝ) (hR : W.frames.start ≤ R)
    {M r rate amplitude : ℝ}
    (C : RestoredStageCorrectionData (W.restored R hR) M r rate amplitude) :
    (retainedStageCorrection_nativeStrip G φ W R hR C).map =
      (W.restored R hR).nativeChart.map C.correction := rfl

/-- All choices of the original correction packets tend to zero in
their actual weighted source norms along every cofinal indexing filter.
The source spaces may vary with the original neck and moving planes. -/
theorem tendsto_retainedStageCorrection_norm
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {P : OrdinaryStageFamily G φ axes F aL} {stage : Finset E}
    {input middle output : mixedStageChord G (P.data stage) stage}
    {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
    {δ : ℝ}
    {hw : StageWeight G φ P δ}
    (W : RetainedFrames G φ hw u v)
    {M r rate amplitude : ℝ} (hRate : 0 < rate)
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (hNeck : ∀ i, W.frames.start ≤ length i)
    (C : ∀ i, RestoredStageCorrectionData (W.restored (length i) (hNeck i))
      M r rate amplitude) :
    Tendsto (fun i ↦ ‖(C i).correction‖) p (𝓝 0) := by
  have hExp : Tendsto (fun R : ℝ ↦ Real.exp (-(rate * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hRate)
  have hLimit : Tendsto (fun i ↦ amplitude * Real.exp (-(rate * length i))) p (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (hExp.const_mul amplitude).comp hLength
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ (C i).correction_norm) hLimit

/-- The actual native strips of all original proper-stage correction
packets have the sum of the original integral classes and physical energies. -/
theorem eventually_retainedStageCorrection_nativeStrip_invariants
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (P : OrdinaryStageFamily G φ axes F aL)
    {stage : Finset E}
    {input middle output : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) middle output) (v : Strip (P.data stage) input middle)
    (hs : stage ≠ ∅) {δ : ℝ} {hw : StageWeight G φ P δ}
    (W : RetainedFrames G φ hw u v) :
    ∀ᶠ R : ℝ in atTop, ∀ (hR : W.frames.start ≤ R) {M r rate amplitude : ℝ}
      (C : RestoredStageCorrectionData (W.restored R hR) M r rate amplitude),
      (retainedStageCorrection_nativeStrip G φ W R hR C).polygonClass =
        u.polygonClass + v.polygonClass ∧
      (retainedStageCorrection_nativeStrip G φ W R hR C).energy = u.energy + v.energy := by
  filter_upwards [eventually_retainedFrames_nativeStrip_class_add G φ P u v hs W,
    eventually_retainedFrames_nativeStrip_energy_add G φ P u v hs W]
      with R hClass hEnergy hR M r rate amplitude C
  exact ⟨hClass hR C.correction C.correction_region C.equation_zero,
    hEnergy hR C.correction C.correction_region C.equation_zero⟩

/-- If either original component moves, every sufficiently long-neck
actual correction is nonstationary and defines an original quotient point. -/
theorem eventually_retainedStageCorrection_nativeStrip_nonstationary
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (P : OrdinaryStageFamily G φ axes F aL)
    {stage : Finset E}
    {input middle output : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) middle output) (v : Strip (P.data stage) input middle)
    (hs : stage ≠ ∅) {δ : ℝ} {hw : StageWeight G φ P δ}
    (W : RetainedFrames G φ hw u v) (hMoving : u.Nonstationary ∨ v.Nonstationary) :
    ∀ᶠ R : ℝ in atTop, ∀ (hR : W.frames.start ≤ R) {M r rate amplitude : ℝ}
      (C : RestoredStageCorrectionData (W.restored R hR) M r rate amplitude),
      (retainedStageCorrection_nativeStrip G φ W R hR C).Nonstationary := by
  filter_upwards [eventually_retainedFrames_nativeStrip_nonstationary G φ P u v hs W hMoving]
    with R hMovingR hR M r rate amplitude C
  exact hMovingR hR C.correction C.correction_region C.equation_zero

/-- Actual exponentially small native gluing on every original proper
stage. Both the zero and its native class/energy conclusions are constructed;
no supplied zero, native recovery or class/energy equality is a premise. -/
theorem exists_retainedStage_native_corrections
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hRegular : AllStripsRegular G φ P hw)
    (stage : Finset E) (hs : stage ≠ ∅)
    (input middle output : mixedStageChord G (P.data stage) stage) :
    ∃ rate > (0 : ℝ),
      ∀ (u : Strip (P.data stage) middle output) (v : Strip (P.data stage) input middle),
        ∃ M > (0 : ℝ), ∃ r > (0 : ℝ), ∃ amplitude > (0 : ℝ),
          ∀ᶠ R : ℝ in atTop,
            ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
              ∃ C : RestoredStageCorrectionData
                  ((retainedFrames G φ hw u v).restored R hR) M r rate amplitude,
                (retainedStageCorrection_nativeStrip G φ (retainedFrames G φ hw u v)
                    R hR C).polygonClass = u.polygonClass + v.polygonClass ∧
                (retainedStageCorrection_nativeStrip G φ (retainedFrames G φ hw u v)
                    R hR C).energy = u.energy + v.energy := by
  obtain ⟨rate, hRate, hEach⟩ :=
    exists_retainedStage_corrections G φ P hw hRegular stage hs input middle output
  refine ⟨rate, hRate, ?_⟩
  intro u v
  obtain ⟨M, hM, r, hr, amplitude, hAmplitude, hCorrections⟩ := hEach u v
  refine ⟨M, hM, r, hr, amplitude, hAmplitude, ?_⟩
  filter_upwards [hCorrections,
    eventually_retainedStageCorrection_nativeStrip_invariants G φ P u v hs
      (retainedFrames G φ hw u v)] with R hC hInvariant hR
  obtain ⟨C⟩ := hC hR
  exact ⟨C, hInvariant hR C⟩

end JainFirst.Pairwise.NativeRestoredStage
