module

public import JainFirst.Unconditional.StageGluing.Frames.Main
public import JainFirst.Unconditional.StageRegularity.Main.AllStrips

/-!
# The correction of one broken pair: statements (no proofs)

Action `strip-gluing--stage-completed-correction` ("Construct a zero of the original restored-offset
completed equation for each required selected-stage preglue"), for one matching broken pair of a
stage `s ≠ ∅`.

The restored preglue is the retained one, `(retainedFrames G φ hw u v).restored R hR`
(`StageGluing/Frames/Main.lean`, action `strip-gluing--stage-uniform-frames`): the literal preglue of
the pair at neck length `R` with its restored native completed equation `B.nativeChart.sectionMap`
(the literal equation `B.coefficientSection.equation B.offset`, centre offset the weighted physical
residual), source the weight-`δ` completion `StripW1p δ B.nativeChart.planes 4`, target `L⁴`.

* `IsCorrection B M r bound Q x`: `Q` is a right inverse of norm at most `M` of the derivative at the
  centre of the restored equation of `B`, the closed ball of radius `r` of the source lies in the
  coordinate region of the tube, and `x` is a zero of the restored equation in that ball, in the
  slice `Q.range`, of norm at most `bound`, and the only zero of the equation in the ball and slice
  (exactly the conclusion of the Newton step `Nonlinear.exists_zero_of_remainderEstimateAt`).
* `CorrectedAt B M r bound`: some `Q` and `x` with `IsCorrection B M r bound Q x`.
* `PairCorrection G φ`: for a member with regular retained sections (`AllStripsRegular`, node
  `mixed-regularity`), every stage `s ≠ ∅` and chord triple there is a rate `κ > 0`, chosen before
  the pair; for every matching broken pair there are `M > 0`, `C ≥ 0` and `r > 0`, chosen before the
  neck length, such that for all sufficiently large `R` the retained restored preglue at `R` is
  corrected with bound `C e^{-κR}`.

Uniformity is per broken pair (`M`, `C`, `r` and the threshold depend on the pair); a common threshold
over the finite carrier of pairs is not part of these statements. The base stage `∅` is not covered:
the uniform right inverse is proved only at the stages `s ≠ ∅` (`uniform-right-inverse--proper-stage`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Correction

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **The Newton conclusion on one restored preglue `B`.** `Q` is a right inverse of norm at most `M`
of the derivative at the centre of the restored equation `B.nativeChart.sectionMap`; the closed ball
of radius `r` of the source lies in the coordinate region of the tube; `x` lies in that ball, in the
coordinate region and in the slice `Q.range`, solves the restored equation, has norm at most `bound`,
and is the only solution of the restored equation in the ball that lies in the slice. -/
def IsCorrection {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}
    (B : RestoredPreglue G φ P u v R δ) (M r bound : ℝ)
    (Q : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
      StripW1p δ B.nativeChart.planes 4)
    (x : StripW1p δ B.nativeChart.planes 4) : Prop :=
  closedBall (0 : StripW1p δ B.nativeChart.planes 4) r ⊆ B.nativeChart.region ∧
    (fderiv ℝ B.nativeChart.sectionMap 0).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ M ∧
    x ∈ closedBall (0 : StripW1p δ B.nativeChart.planes 4) r ∧ x ∈ B.nativeChart.region ∧
    x ∈ Q.range ∧ B.nativeChart.sectionMap x = 0 ∧ ‖x‖ ≤ bound ∧
    ∀ y ∈ closedBall (0 : StripW1p δ B.nativeChart.planes 4) r, y ∈ Q.range →
      B.nativeChart.sectionMap y = 0 → y = x

/-- `B` is corrected with right-inverse bound `M`, uniqueness radius `r` and size bound `bound`:
some right inverse `Q` and some zero `x` with `IsCorrection B M r bound Q x`. -/
def CorrectedAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}
    (B : RestoredPreglue G φ P u v R δ) (M r bound : ℝ) : Prop :=
  ∃ (Q : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
      StripW1p δ B.nativeChart.planes 4) (x : StripW1p δ B.nativeChart.planes 4),
    IsCorrection B M r bound Q x

/-- **The correction of one broken pair** (action `strip-gluing--stage-completed-correction` at the
stages `s ≠ ∅`, per pair). For every member `P` of the class, every weight `hw` of `P` at which the
retained sections are regular, every stage `s ≠ ∅` and every chord triple there is a rate `κ > 0`
(chosen before the pair); for every matching broken pair `(u, v)` there are a bound `M > 0` of the
right inverse, a constant `C ≥ 0` and a radius `r > 0` (chosen before the neck length) such that for
all sufficiently large `R` and every `hR`, the literal restored equation of the retained restored
preglue `(retainedFrames G φ hw u v).restored R hR` has a zero in its coordinate region, of norm at
most `C e^{-κR}`, unique in the closed ball of radius `r` within the range of a right inverse of norm
at most `M` of its derivative at the centre. -/
def PairCorrection {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ), AllStripsRegular G φ P hw →
    ∀ (s : Finset E), s ≠ ∅ → ∀ (input middle output : mixedStageChord G (P.data s) s),
      ∃ κ > (0 : ℝ), ∀ (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
        ∃ M > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
          ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
            CorrectedAt ((retainedFrames G φ hw u v).restored R hR) M r
              (C * Real.exp (-(κ * R)))

end JainFirst.Unconditional.StageGluing.Correction
