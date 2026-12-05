module

public import JainFirst.Unconditional.StageGluing.Correction.Interfaces
public import JainFirst.Unconditional.StageGluing.Correction.ErrorTransfer
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Main
public import JainFirst.Unconditional.StageGluing.RightInverse.Assembly
public import JainFirst.Unconditional.StageGluing.Nonlinear.ConsumerFit
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection

/-!
# The correction of one broken pair (`PairCorrection`)

`pairCorrection : PairCorrection G φ`: for a member with regular retained sections, every stage
`s ≠ ∅`, chord triple and matching broken pair, the literal restored equation of the retained restored
preglue `(retainedFrames G φ hw u v).restored R hR` has, for all large neck lengths, a zero in its
coordinate region, exponentially close to the centre and unique in a ball of the slice of a bounded
right inverse; the rate is chosen before the pair, all other constants before the neck length.

The proof is the Newton step `Nonlinear.exists_zero_of_remainderEstimateAt` on the retained restored
preglue, with

* the error bound: `restoredErrorForEvery` (`Correction/ErrorTransfer.lean`), applied to the retained
  restored preglue (`retainedFrames_error`);
* the right inverse and the nonlinear estimate on the same restored preglue:
  `RightInverse.Retained.retainedInverse_and_estimate` (stages `s ≠ ∅`, regular member);
* the identification of the splice derivative with `fderiv ℝ B.nativeChart.sectionMap 0`
  (`RightInverse.spliceDerivative_hasFDerivAt`).

The retained objects: `correctionRate hw hs input middle output` (the rate, chosen from
`restoredErrorForEvery` before the pair) and `retainedCorrection hw hreg hs u v :
RetainedCorrection hw hs u v` (the bound of the right inverse, the constant, the radius, a threshold
past the start of the retained family, and for every neck length past it the chosen right inverse
and the chosen correction), with the property lemmas `RetainedCorrection.*`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Correction

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)
open JainFirst.Unconditional.StageGluing.RightInverse (spliceDerivative HasRightInverseLE
  spliceDerivative_hasFDerivAt RestoredErrorForEvery)
open JainFirst.Unconditional.StageGluing.RightInverse.Retained (retainedInverse_and_estimate)
open JainFirst.Unconditional.StageGluing.Nonlinear (RemainderEstimateAt
  exists_zero_of_remainderEstimateAt)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## The error bound on the retained family -/

/-- **The error bound on the retained family** (special case of `restoredErrorForEvery`): at a stage
`s ≠ ∅` the rate `κ` is chosen before the pair, the constant `K` before the neck length, and the bound
holds for the retained restored preglue at every large neck length. -/
theorem retainedFrames_error {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    (input middle output : mixedStageChord G (P.data s) s) :
    ∃ κ > (0 : ℝ), ∀ (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
      ∃ K > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
        ‖((retainedFrames G φ hw u v).restored R hR).nativeChart.sectionMap 0‖ ≤
          K * Real.exp (-(κ * R)) := by
  obtain ⟨κ, hκ, hErr⟩ := restoredErrorForEvery G φ P hw s hs input middle output
  refine ⟨κ, hκ, fun u v ↦ ?_⟩
  obtain ⟨K, hK, hEv⟩ := hErr u v
  exact ⟨K, hK, hEv.mono fun R hR hRs ↦ hR _⟩

/-! ## The rate, chosen before the pair -/

/-- **The rate of the correction** at a stage `s ≠ ∅` and a chord triple, chosen once from
`restoredErrorForEvery`, before the broken pair. -/
def correctionRate {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    (input middle output : mixedStageChord G (P.data s) s) : ℝ :=
  Classical.choose (restoredErrorForEvery G φ P hw s hs input middle output)

/-- The rate is positive and the error bound holds at this rate for every restored preglue of every
pair (constant per pair, chosen before the neck length). -/
theorem correctionRate_spec {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    (input middle output : mixedStageChord G (P.data s) s) :
    0 < correctionRate hw hs input middle output ∧
      ∀ (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
        ∃ K > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ B : RestoredPreglue G φ P u v R δ,
          ‖B.nativeChart.sectionMap 0‖ ≤
            K * Real.exp (-(correctionRate hw hs input middle output * R)) :=
  Classical.choose_spec (restoredErrorForEvery G φ P hw s hs input middle output)

/-- The rate is positive. -/
theorem correctionRate_pos {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    (input middle output : mixedStageChord G (P.data s) s) :
    0 < correctionRate hw hs input middle output :=
  (correctionRate_spec hw hs input middle output).1

/-! ## The Newton step with an explicit threshold -/

/-- **The correction of one pair with an explicit threshold.** For a regular member, a stage
`s ≠ ∅`, a chord triple and a matching broken pair: `M > 0`, `C ≥ 0`, `r > 0` and a threshold `R₀`
such that for every `R ≥ R₀` the retained restored preglue at `R` is corrected with right-inverse
bound `M`, uniqueness radius `r` and bound `C e^{-κR}`, `κ = correctionRate hw hs input middle output`.
Here `r = min ρ (1 / (4 M K + 1))` (`ρ`, `K` of the nonlinear estimate) and `C = 2 M Ke` (`Ke` the
error constant). -/
theorem exists_correction_threshold {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw)
    (s : Finset E) (hs : s ≠ ∅) (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) :
    ∃ M > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r > (0 : ℝ), ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
        CorrectedAt ((retainedFrames G φ hw u v).restored R hR) M r
          (C * Real.exp (-(correctionRate hw hs input middle output * R))) := by
  obtain ⟨hκ, hErr⟩ := correctionRate_spec hw hs input middle output
  obtain ⟨Ke, hKe, hEvErr⟩ := hErr u v
  obtain ⟨M, hM, ρ, hρ, K, hK, hEvInv⟩ :=
    retainedInverse_and_estimate G φ P hw hreg s hs input middle output u v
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
      M * (Ke * Real.exp (-(correctionRate hw hs input middle output * R)))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul Ke).const_mul M
    simpa [Function.comp_def] using h
  have hEvSmall : ∀ᶠ R : ℝ in atTop,
      M * (Ke * Real.exp (-(correctionRate hw hs input middle output * R))) <
        min ρ (1 / (4 * M * K + 1)) / 2 :=
    hTend.eventually (gt_mem_nhds (half_pos hr))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hEvErr.and (hEvInv.and hEvSmall))
  refine ⟨M, hM, 2 * M * Ke, by positivity, min ρ (1 / (4 * M * K + 1)), hr, R₀,
    fun R hR hRs ↦ ?_⟩
  obtain ⟨hErrR, hInvR, hSmallR⟩ := hR₀ R hR
  obtain ⟨⟨Q, hDQ, hQ⟩, hEst⟩ := hInvR hRs
  have hD : HasFDerivAt ((retainedFrames G φ hw u v).restored R hRs).nativeChart.sectionMap
      (spliceDerivative ((retainedFrames G φ hw u v).restored R hRs)) 0 :=
    spliceDerivative_hasFDerivAt _
  have hDQ' : (fderiv ℝ ((retainedFrames G φ hw u v).restored R hRs).nativeChart.sectionMap
      0).comp Q = ContinuousLinearMap.id ℝ _ := by
    rw [hD.fderiv]
    exact hDQ
  have hF0 : ‖((retainedFrames G φ hw u v).restored R hRs).nativeChart.sectionMap 0‖ ≤
      Ke * Real.exp (-(correctionRate hw hs input middle output * R)) := hErrR _
  have hdefect : M * ‖((retainedFrames G φ hw u v).restored R hRs).nativeChart.sectionMap 0‖ ≤
      min ρ (1 / (4 * M * K + 1)) / 2 :=
    (mul_le_mul_of_nonneg_left hF0 hM.le).trans hSmallR.le
  obtain ⟨x, hx, hxR, hxQ, hx0, hxn, hxu⟩ :=
    exists_zero_of_remainderEstimateAt G φ _ hEst hK hM.le hr.le hrρ Q hDQ' hQ hsmall hdefect
  refine ⟨Q, x, (closedBall_subset_closedBall hrρ).trans hEst.1, hDQ', hQ, hx, hxR, hxQ, hx0,
    ?_, hxu⟩
  calc ‖x‖ ≤ 2 * M * ‖((retainedFrames G φ hw u v).restored R hRs).nativeChart.sectionMap 0‖ :=
        hxn
    _ ≤ 2 * M * (Ke * Real.exp (-(correctionRate hw hs input middle output * R))) :=
        mul_le_mul_of_nonneg_left hF0 (by positivity)
    _ = 2 * M * Ke * Real.exp (-(correctionRate hw hs input middle output * R)) := by ring

/-! ## The statement -/

/-- **`PairCorrection`**: the correction of every matching broken pair of every stage `s ≠ ∅` of a
regular member, on the retained restored preglue, for all large neck lengths. Order of choices:
`κ` (stage and chords) → pair → `M, C, r` → threshold → `R`. -/
theorem pairCorrection {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : PairCorrection G φ := by
  intro a εL F aL P δ hw hreg s hs input middle output
  refine ⟨correctionRate hw hs input middle output, correctionRate_pos hw hs input middle output,
    fun u v ↦ ?_⟩
  obtain ⟨M, hM, C, hC, r, hr, R₀, hR₀⟩ :=
    exists_correction_threshold G φ P hw hreg s hs input middle output u v
  exact ⟨M, hM, C, hC, r, hr, eventually_atTop.2 ⟨R₀, hR₀⟩⟩

/-! ## The retained corrections -/

/-- **The retained corrections of one broken pair** at a stage `s ≠ ∅`: a bound of the right inverse,
a constant, a uniqueness radius and a threshold `start` past the start of the retained family, all
fixed before the neck length, and for every neck length `R ≥ start` a right inverse `inverse R hR`
and a correction `correction R hR` of the retained restored preglue at `R`, with
`IsCorrection … inverseBound radius (constant * e^{-κR})`, `κ = correctionRate hw hs input middle output`. -/
structure RetainedCorrection {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) where
  /-- The bound of the right inverses. -/
  inverseBound : ℝ
  /-- It is positive. -/
  inverseBound_pos : 0 < inverseBound
  /-- The constant of the size bound `constant * e^{-κR}`. -/
  constant : ℝ
  /-- It is nonnegative. -/
  constant_nonneg : 0 ≤ constant
  /-- The radius of the uniqueness ball. -/
  radius : ℝ
  /-- It is positive. -/
  radius_pos : 0 < radius
  /-- The neck threshold. -/
  start : ℝ
  /-- It lies past the start of the retained family. -/
  frames_start_le : (retainedFrames G φ hw u v).frames.start ≤ start
  /-- The chosen right inverse at the neck length `R`. -/
  inverse : ∀ (R : ℝ) (hR : start ≤ R),
    StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
      StripW1p δ ((retainedFrames G φ hw u v).restored R (frames_start_le.trans hR)).nativeChart.planes 4
  /-- The chosen correction at the neck length `R`. -/
  correction : ∀ (R : ℝ) (hR : start ≤ R),
    StripW1p δ ((retainedFrames G φ hw u v).restored R (frames_start_le.trans hR)).nativeChart.planes 4
  /-- They satisfy the Newton conclusion. -/
  isCorrection : ∀ (R : ℝ) (hR : start ≤ R),
    IsCorrection ((retainedFrames G φ hw u v).restored R (frames_start_le.trans hR)) inverseBound
      radius (constant * Real.exp (-(correctionRate hw hs input middle output * R)))
      (inverse R hR) (correction R hR)

/-- Retained corrections exist for every pair of every stage `s ≠ ∅` of a regular member. -/
theorem nonempty_retainedCorrection {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw) {s : Finset E} (hs : s ≠ ∅)
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) :
    Nonempty (RetainedCorrection hw hs u v) := by
  obtain ⟨M, hM, C, hC, r, hr, R₀, hR₀⟩ :=
    exists_correction_threshold G φ P hw hreg s hs input middle output u v
  have hle : (retainedFrames G φ hw u v).frames.start ≤
      max R₀ (retainedFrames G φ hw u v).frames.start := le_max_right _ _
  have hEx : ∀ (R : ℝ) (hR : max R₀ (retainedFrames G φ hw u v).frames.start ≤ R),
      ∃ (Q : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
          StripW1p δ ((retainedFrames G φ hw u v).restored R (hle.trans hR)).nativeChart.planes 4)
        (x : StripW1p δ ((retainedFrames G φ hw u v).restored R (hle.trans hR)).nativeChart.planes 4),
        IsCorrection ((retainedFrames G φ hw u v).restored R (hle.trans hR)) M r
          (C * Real.exp (-(correctionRate hw hs input middle output * R))) Q x :=
    fun R hR ↦ hR₀ R ((le_max_left _ _).trans hR) (hle.trans hR)
  choose Q x hQx using hEx
  exact ⟨⟨M, hM, C, hC, r, hr, max R₀ (retainedFrames G φ hw u v).frames.start, hle, Q, x, hQx⟩⟩

/-- **The retained corrections** of the broken pair `(u, v)` of a stage `s ≠ ∅` of a regular member:
one choice, kept by the later actions. -/
def retainedCorrection {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw) {s : Finset E} (hs : s ≠ ∅)
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) :
    RetainedCorrection hw hs u v :=
  Classical.choice (nonempty_retainedCorrection hw hreg hs u v)

namespace RetainedCorrection

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {s : Finset E} {hs : s ≠ ∅}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}

/-- The closed ball of radius `radius` lies in the coordinate region. -/
theorem closedBall_subset_region (W : RetainedCorrection hw hs u v) (R : ℝ) (hR : W.start ≤ R) :
    closedBall (0 : StripW1p δ ((retainedFrames G φ hw u v).restored R
        (W.frames_start_le.trans hR)).nativeChart.planes 4) W.radius ⊆
      ((retainedFrames G φ hw u v).restored R (W.frames_start_le.trans hR)).nativeChart.region :=
  (W.isCorrection R hR).1

/-- The chosen inverse is a right inverse of the derivative at the centre of the restored equation. -/
theorem inverse_right (W : RetainedCorrection hw hs u v) (R : ℝ) (hR : W.start ≤ R) :
    (fderiv ℝ ((retainedFrames G φ hw u v).restored R
        (W.frames_start_le.trans hR)).nativeChart.sectionMap 0).comp (W.inverse R hR) =
      ContinuousLinearMap.id ℝ _ :=
  (W.isCorrection R hR).2.1

/-- The chosen inverse has norm at most `inverseBound`. -/
theorem inverse_norm_le (W : RetainedCorrection hw hs u v) (R : ℝ) (hR : W.start ≤ R) :
    ‖W.inverse R hR‖ ≤ W.inverseBound :=
  (W.isCorrection R hR).2.2.1

/-- The correction lies in the closed ball of radius `radius`. -/
theorem correction_mem_closedBall (W : RetainedCorrection hw hs u v) (R : ℝ) (hR : W.start ≤ R) :
    W.correction R hR ∈ closedBall (0 : StripW1p δ ((retainedFrames G φ hw u v).restored R
        (W.frames_start_le.trans hR)).nativeChart.planes 4) W.radius :=
  (W.isCorrection R hR).2.2.2.1

/-- The correction lies in the coordinate region of the tube. -/
theorem correction_mem_region (W : RetainedCorrection hw hs u v) (R : ℝ) (hR : W.start ≤ R) :
    W.correction R hR ∈
      ((retainedFrames G φ hw u v).restored R (W.frames_start_le.trans hR)).nativeChart.region :=
  (W.isCorrection R hR).2.2.2.2.1

/-- The correction lies in the range of the chosen right inverse. -/
theorem correction_mem_range (W : RetainedCorrection hw hs u v) (R : ℝ) (hR : W.start ≤ R) :
    W.correction R hR ∈ (W.inverse R hR).range :=
  (W.isCorrection R hR).2.2.2.2.2.1

/-- **The correction solves the literal restored equation** of the retained restored preglue. -/
theorem sectionMap_correction (W : RetainedCorrection hw hs u v) (R : ℝ) (hR : W.start ≤ R) :
    ((retainedFrames G φ hw u v).restored R (W.frames_start_le.trans hR)).nativeChart.sectionMap
      (W.correction R hR) = 0 :=
  (W.isCorrection R hR).2.2.2.2.2.2.1

/-- **The correction is exponentially small**: `‖x_R‖ ≤ constant * e^{-κR}`. -/
theorem correction_norm_le (W : RetainedCorrection hw hs u v) (R : ℝ) (hR : W.start ≤ R) :
    ‖W.correction R hR‖ ≤
      W.constant * Real.exp (-(correctionRate hw hs input middle output * R)) :=
  (W.isCorrection R hR).2.2.2.2.2.2.2.1

/-- **Uniqueness**: the correction is the only zero of the restored equation in the closed ball of
radius `radius` that lies in the range of the chosen right inverse. -/
theorem correction_unique (W : RetainedCorrection hw hs u v) (R : ℝ) (hR : W.start ≤ R)
    (y : StripW1p δ ((retainedFrames G φ hw u v).restored R
      (W.frames_start_le.trans hR)).nativeChart.planes 4)
    (hy : y ∈ closedBall (0 : StripW1p δ ((retainedFrames G φ hw u v).restored R
      (W.frames_start_le.trans hR)).nativeChart.planes 4) W.radius)
    (hyQ : y ∈ (W.inverse R hR).range)
    (hy0 : ((retainedFrames G φ hw u v).restored R
      (W.frames_start_le.trans hR)).nativeChart.sectionMap y = 0) :
    y = W.correction R hR :=
  (W.isCorrection R hR).2.2.2.2.2.2.2.2 y hy hyQ hy0

/-- The retained corrections give `CorrectedAt` at every neck length past the threshold. -/
theorem correctedAt (W : RetainedCorrection hw hs u v) (R : ℝ) (hR : W.start ≤ R) :
    CorrectedAt ((retainedFrames G φ hw u v).restored R (W.frames_start_le.trans hR))
      W.inverseBound W.radius
      (W.constant * Real.exp (-(correctionRate hw hs input middle output * R))) :=
  ⟨W.inverse R hR, W.correction R hR, W.isCorrection R hR⟩

/-- The retained corrections give the conclusion of `PairCorrection` for the pair, with the constants
of `W`. -/
theorem eventually_correctedAt (W : RetainedCorrection hw hs u v) :
    ∀ᶠ R : ℝ in atTop, ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
      CorrectedAt ((retainedFrames G φ hw u v).restored R hR) W.inverseBound W.radius
        (W.constant * Real.exp (-(correctionRate hw hs input middle output * R))) := by
  filter_upwards [eventually_ge_atTop W.start] with R hR hRs
  exact W.correctedAt R hR

end RetainedCorrection

end JainFirst.Unconditional.StageGluing.Correction
