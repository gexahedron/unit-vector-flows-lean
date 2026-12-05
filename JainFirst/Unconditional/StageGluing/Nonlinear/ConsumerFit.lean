module

public import JainFirst.Unconditional.StageGluing.Nonlinear.Interfaces

/-!
# Consumer fit of the nonlinear remainder estimate

The consumer `strip-gluing--stage-completed-correction` corrects a preglue by the Newton step
`JainFirst.StripGluing.exists_unique_zero_in_slice`. This module checks that `RemainderEstimateAt`
is exactly what that step takes: for one restored preglue `B` with the estimate on the ball of
radius `ρ`, a bounded right inverse of the derivative at the centre of the *same* restored equation
and a small centre residual give a zero of the literal restored equation in the coordinate region.

The right inverse and the smallness of the centre residual are hypotheses here: they are the
actions `uniform-right-inverse--proper-stage` and `preglue-error--proper-stage` (the latter proved
for some restored preglue of each pair and neck; its norm does not depend on the frame). Nothing in
this module is part of the proof of the estimate.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Nonlinear

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Newton step on one restored preglue.** If the literal restored equation of `B` satisfies the
remainder estimate on the ball of radius `ρ` with constant `K`, its derivative at the centre has a
right inverse `Q` of norm at most `M`, and for some radius `r ≤ ρ` the size conditions
`4 M K r ≤ 1` and `M ‖F(0)‖ ≤ r / 2` hold, then the equation has a zero in the closed ball of
radius `r`, inside the coordinate region of the retained tube, in the range of `Q`, of norm at most
`2 M ‖F(0)‖`, and unique in that ball and slice. -/
theorem exists_zero_of_remainderEstimateAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}
    (B : RestoredPreglue G φ P u v R δ) {ρ K M r : ℝ}
    (hEstimate : RemainderEstimateAt G φ B ρ K) (hK : 0 ≤ K) (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hrρ : r ≤ ρ)
    (Q : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
      StripW1p δ B.nativeChart.planes 4)
    (hDQ : (fderiv ℝ B.nativeChart.sectionMap 0).comp Q = ContinuousLinearMap.id ℝ _)
    (hQ : ‖Q‖ ≤ M) (hsmall : 4 * M * K * r ≤ 1)
    (hdefect : M * ‖B.nativeChart.sectionMap 0‖ ≤ r / 2) :
    ∃ x ∈ closedBall (0 : StripW1p δ B.nativeChart.planes 4) r,
      x ∈ B.nativeChart.region ∧ x ∈ Q.range ∧ B.nativeChart.sectionMap x = 0 ∧
        ‖x‖ ≤ 2 * M * ‖B.nativeChart.sectionMap 0‖ ∧
        ∀ y ∈ closedBall (0 : StripW1p δ B.nativeChart.planes 4) r, y ∈ Q.range →
          B.nativeChart.sectionMap y = 0 → y = x := by
  have : CompleteSpace (StripW1p δ B.nativeChart.planes 4) :=
    Submodule.topologicalClosure.completeSpace _
  have hBall : closedBall (0 : StripW1p δ B.nativeChart.planes 4) r ⊆
      closedBall (0 : StripW1p δ B.nativeChart.planes 4) ρ := closedBall_subset_closedBall hrρ
  obtain ⟨x, hx, hxQ, hzero, hnorm, hunique, _⟩ :=
    JainFirst.StripGluing.exists_unique_zero_in_slice B.nativeChart.sectionMap
      (fderiv ℝ B.nativeChart.sectionMap 0) Q hM hK hr hDQ hQ
      (fun x hx y hy ↦ hEstimate.2 x (hBall hx) y (hBall hy)) hsmall hdefect
  exact ⟨x, hx, hEstimate.1 (hBall hx), hxQ, hzero, hnorm, hunique⟩

end JainFirst.Unconditional.StageGluing.Nonlinear
