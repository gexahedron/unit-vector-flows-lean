module

import all JainFirst.Pairwise.NativeRelativeContinuationCompactCorrectionBound
import all JainFirst.Pairwise.NativeRelativeContinuationMovingCorrectionBound

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology
open JainFirst JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationCurvature

set_option autoImplicit false

/- A sequence of different full strips, endpoints, relative parameters and
arbitrarily varying nonnegative necks receives ONE constant. No boundedness
of the neck sequence or identity between its endpoint paths is supplied. -/
example {E : Type} [Fintype E]
    {A B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br : HilbertParameters) {radius : ℝ} (hradius : 0 ≤ radius)
    (neck : ℕ → ℝ) (hnecks : ∀ n, 0 ≤ neck n)
    (relative : ℕ → HilbertParameters)
    (hrelative : ∀ n, ‖relative n‖ ≤ radius)
    (lower upper : ℕ → ChordInterval → Set (Dart E → UnitSphere))
    (input output : ℕ → C(ChordInterval, Dart E → UnitSphere))
    (u : ∀ n, ContinuationStrip
      (selectedCompactRelativeData Qf Qr bf br (neck n) (relative n))
      (lower n) (upper n) (input n) (output n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      continuationEndIntegral (fun t x ↦ A.hamiltonian (t, x)) (input n) -
        continuationEndIntegral (fun t x ↦ A.hamiltonian (t, x)) (output n) -
        (∫ z in openStrip,
          (selectedCompactRelativeData Qf Qr bf br (neck n) (relative n)).curvature
            z (stripMap (u n).map z)) ≤ C := by
  obtain ⟨C, hC, hbound⟩ :=
    selectedCompactRelativeData_exists_uniform_correction_bound Qf Qr bf br hradius
  refine ⟨C, hC, fun n ↦ ?_⟩
  apply hbound (neck n) (hnecks n) (relative n) _ (u n)
  simpa only [mem_closedBall_zero_iff] using hrelative n

#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.exists_selected_translatedData_analytic_correction_bound_on_ball
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.exists_selected_family_analytic_correction_bound_on_ball

#print axioms JainFirst.Pairwise.NativeRelativeContinuationCurvature.selectedCompactRelativeData_exists_uniform_correction_bound
#print axioms JainFirst.Pairwise.NativeRelativeContinuationMoving.exists_selected_translatedData_analytic_correction_bound_on_ball
#print axioms JainFirst.Pairwise.NativeRelativeContinuationMoving.exists_selected_family_analytic_correction_bound_on_ball
