module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.ErrorTransfer
public import JainFirst.Unconditional.StageGluing.Correction.Interfaces
public import JainFirst.Unconditional.StageGluing.RightInverse.Assembly
public import JainFirst.Unconditional.StageGluing.Nonlinear.ConsumerFit
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection

/-!
# The correction of one base broken pair, from the base uniform right inverse (C2 skeleton)

Copy at the literal base stage `∅` of `Correction.exists_correction_threshold`
(`Correction/Main.lean`). The two inputs that restrict the original to stages `s ≠ ∅` are replaced:

* the error bound: `baseErrorForEvery` (`BaseCorrection/ErrorTransfer.lean`, C1) in place of
  `Correction.restoredErrorForEvery`, through the rate `baseCorrectionRate`;
* the uniform right inverse on the retained family: an explicit hypothesis of the exact shape of the
  conclusion of `NativeBaseStageRetained.exists_baseRetainedRightInverse_of_exteriorOnto` at
  `W = retainedFrames G φ hw u v`,
  `∃ M > 0, ∀ᶠ R in atTop, ∀ hR, HasRightInverseLE ((retainedFrames G φ hw u v).restored R hR) M`
  (to be supplied by package O5 once both exterior linearizations are onto). It is an input of the
  Newton step, not a restatement of its conclusion.

The other ingredients are stage-generic and used unchanged: the nonlinear remainder estimate on the
retained family `Frames.retainedFrames_remainderEstimate`, the Newton step
`Nonlinear.exists_zero_of_remainderEstimateAt` and the identification
`RightInverse.spliceDerivative_hasFDerivAt`.

* `baseCorrectionRate`, `baseCorrectionRate_spec`, `baseCorrectionRate_pos`: the rate of the base
  stage and chord triple, chosen once from `baseErrorForEvery`, before the pair.
* `baseCorrection_threshold_of_rightInverse`: the copy of `exists_correction_threshold`.
* `basePairCorrection_of_rightInverse`: the copy of `Correction.pairCorrection` at `∅` (order of
  choices `κ` → pair → `M, C, r` → large `R`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.BaseCorrection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames
  retainedFrames_remainderEstimate)
open JainFirst.Unconditional.StageGluing.Correction (CorrectedAt IsCorrection)
open JainFirst.Unconditional.StageGluing.RightInverse (spliceDerivative HasRightInverseLE
  spliceDerivative_hasFDerivAt)
open JainFirst.Unconditional.StageGluing.Nonlinear (RemainderEstimateAt
  exists_zero_of_remainderEstimateAt)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance bc1PairCorrectionFactOneLeFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## The rate, chosen before the pair -/

/-- **The rate of the base correction** at a chord triple of the base stage `∅`, chosen once from
`baseErrorForEvery`, before the broken pair. -/
def baseCorrectionRate {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) (input middle output : mixedStageChord G (P.data ∅) ∅) : ℝ :=
  Classical.choose (baseErrorForEvery G φ P hw input middle output)

/-- The base rate is positive and the error bound holds at this rate for every restored preglue of
every base pair (constant per pair, chosen before the neck length). -/
theorem baseCorrectionRate_spec {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) (input middle output : mixedStageChord G (P.data ∅) ∅) :
    0 < baseCorrectionRate hw input middle output ∧
      ∀ (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle),
        ∃ K > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ B : RestoredPreglue G φ P u v R δ,
          ‖B.nativeChart.sectionMap 0‖ ≤
            K * Real.exp (-(baseCorrectionRate hw input middle output * R)) :=
  Classical.choose_spec (baseErrorForEvery G φ P hw input middle output)

/-- The base rate is positive. -/
theorem baseCorrectionRate_pos {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) (input middle output : mixedStageChord G (P.data ∅) ∅) :
    0 < baseCorrectionRate hw input middle output :=
  (baseCorrectionRate_spec hw input middle output).1

/-! ## The Newton step with an explicit threshold -/

/-- **The correction of one base pair with an explicit threshold, from the base uniform right
inverse.** For a base chord triple and a matching broken pair whose retained family has, for all large
neck lengths, right inverses of norm at most some `M > 0` (hypothesis `hInv`, the conclusion of
`exists_baseRetainedRightInverse_of_exteriorOnto` at `W = retainedFrames G φ hw u v`): `M > 0`,
`C ≥ 0`, `r > 0` and a threshold `R₀` such that for every `R ≥ R₀` the retained restored preglue at `R`
is corrected with right-inverse bound `M`, uniqueness radius `r` and bound `C e^{-κR}`,
`κ = baseCorrectionRate hw input middle output`. -/
theorem baseCorrection_threshold_of_rightInverse {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (input middle output : mixedStageChord G (P.data ∅) ∅)
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle)
    (hInv : ∃ M > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
        HasRightInverseLE ((retainedFrames G φ hw u v).restored R hR) M) :
    ∃ M > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r > (0 : ℝ), ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
        CorrectedAt ((retainedFrames G φ hw u v).restored R hR) M r
          (C * Real.exp (-(baseCorrectionRate hw input middle output * R))) := by
  obtain ⟨hκ, hErr⟩ := baseCorrectionRate_spec hw input middle output
  obtain ⟨Ke, hKe, hEvErr⟩ := hErr u v
  obtain ⟨M, hM, hEvInv⟩ := hInv
  obtain ⟨ρ, hρ, K, hK, hEst⟩ := retainedFrames_remainderEstimate G φ hw u v
  have hden : 0 < 4 * M * K + 1 := by positivity
  have hr : 0 < min ρ (1 / (4 * M * K + 1)) := lt_min hρ (by positivity)
  have hrρ : min ρ (1 / (4 * M * K + 1)) ≤ ρ := min_le_left _ _
  have hsmall : 4 * M * K * min ρ (1 / (4 * M * K + 1)) ≤ 1 := by
    have h1 : min ρ (1 / (4 * M * K + 1)) ≤ 1 / (4 * M * K + 1) := min_le_right _ _
    have h2 : 0 ≤ 4 * M * K := by positivity
    calc 4 * M * K * min ρ (1 / (4 * M * K + 1)) ≤ 4 * M * K * (1 / (4 * M * K + 1)) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ ≤ 1 := by
          rw [mul_one_div]
          exact (div_le_one hden).2 (by linarith)
  have hTend : Tendsto (fun R : ℝ ↦
      M * (Ke * Real.exp (-(baseCorrectionRate hw input middle output * R)))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul Ke).const_mul M
    simpa [Function.comp_def] using h
  have hEvSmall : ∀ᶠ R : ℝ in atTop,
      M * (Ke * Real.exp (-(baseCorrectionRate hw input middle output * R))) <
        min ρ (1 / (4 * M * K + 1)) / 2 :=
    hTend.eventually (gt_mem_nhds (half_pos hr))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hEvErr.and (hEvInv.and hEvSmall))
  refine ⟨M, hM, 2 * M * Ke, by positivity, min ρ (1 / (4 * M * K + 1)), hr, R₀,
    fun R hR hRs ↦ ?_⟩
  obtain ⟨hErrR, hInvR, hSmallR⟩ := hR₀ R hR
  obtain ⟨Q, hDQ, hQ⟩ := hInvR hRs
  have hD : HasFDerivAt ((retainedFrames G φ hw u v).restored R hRs).nativeChart.sectionMap
      (spliceDerivative ((retainedFrames G φ hw u v).restored R hRs)) 0 :=
    spliceDerivative_hasFDerivAt _
  have hDQ' : (fderiv ℝ ((retainedFrames G φ hw u v).restored R hRs).nativeChart.sectionMap
      0).comp Q = ContinuousLinearMap.id ℝ _ := by
    rw [hD.fderiv]
    exact hDQ
  have hF0 : ‖((retainedFrames G φ hw u v).restored R hRs).nativeChart.sectionMap 0‖ ≤
      Ke * Real.exp (-(baseCorrectionRate hw input middle output * R)) := hErrR _
  have hdefect : M * ‖((retainedFrames G φ hw u v).restored R hRs).nativeChart.sectionMap 0‖ ≤
      min ρ (1 / (4 * M * K + 1)) / 2 :=
    (mul_le_mul_of_nonneg_left hF0 hM.le).trans hSmallR.le
  obtain ⟨x, hx, hxR, hxQ, hx0, hxn, hxu⟩ :=
    exists_zero_of_remainderEstimateAt G φ _ (hEst R hRs) hK hM.le hr.le hrρ Q hDQ' hQ hsmall
      hdefect
  refine ⟨Q, x, (closedBall_subset_closedBall hrρ).trans (hEst R hRs).1, hDQ', hQ, hx, hxR, hxQ,
    hx0, ?_, hxu⟩
  calc ‖x‖ ≤ 2 * M * ‖((retainedFrames G φ hw u v).restored R hRs).nativeChart.sectionMap 0‖ :=
        hxn
    _ ≤ 2 * M * (Ke * Real.exp (-(baseCorrectionRate hw input middle output * R))) :=
        mul_le_mul_of_nonneg_left hF0 (by positivity)
    _ = 2 * M * Ke * Real.exp (-(baseCorrectionRate hw input middle output * R)) := by ring

/-! ## The per-pair statement at the base stage -/

/-- **The base pair correction from the base uniform right inverse** (the copy at `∅` of
`Correction.pairCorrection`, conclusion of the shape `BasePairCorrection` of the survey). For a base
chord triple, if every matching broken pair has right inverses of norm at most some `M > 0` on its
retained family for all large neck lengths (`hInv`, to be supplied by O5), there is a rate `κ > 0`,
chosen before the pair, and for every pair constants `M > 0`, `C ≥ 0`, `r > 0`, chosen before the
neck length, such that for all large `R` the retained restored preglue at `R` is corrected with bound
`C e^{-κR}`. -/
theorem basePairCorrection_of_rightInverse {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (input middle output : mixedStageChord G (P.data ∅) ∅)
    (hInv : ∀ (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle),
      ∃ M > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
        ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
          HasRightInverseLE ((retainedFrames G φ hw u v).restored R hR) M) :
    ∃ κ > (0 : ℝ), ∀ (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle),
      ∃ M > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
        ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
          CorrectedAt ((retainedFrames G φ hw u v).restored R hR) M r
            (C * Real.exp (-(κ * R))) := by
  refine ⟨baseCorrectionRate hw input middle output, baseCorrectionRate_pos hw input middle output,
    fun u v ↦ ?_⟩
  obtain ⟨M, hM, C, hC, r, hr, R₀, hR₀⟩ :=
    baseCorrection_threshold_of_rightInverse G φ P hw input middle output u v (hInv u v)
  exact ⟨M, hM, C, hC, r, hr, eventually_atTop.2 ⟨R₀, hR₀⟩⟩

end JainFirst.Unconditional.StageGluing.BaseCorrection
