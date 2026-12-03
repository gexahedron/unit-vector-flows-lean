module

public import JainFirst.Pairwise.HamiltonianImageContinuationData
public import JainFirst.Floer.ContinuationCurvature
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import all JainFirst.Floer.ContinuationCore

/-!
# Uniform curvature for the actual independent-data continuation

The length curvature is precisely the derivative of the native interpolation
profile times the actual difference of the two end Hamiltonians. Consequently
its integrated absolute value is bounded by the variation of that profile,
not by the length of a possibly expanding transition window.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The actual curvature, with the original longitudinal direction and no
assumption on the geometry of the solution. -/
theorem cylindricalInterpolation_curvature (P Q : StripData form)
    (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (z : ℝ × ℝ) (x : M) :
    (cylindricalInterpolation P Q a ha).curvature z x =
      deriv (fun s ↦ Real.smoothTransition (a s)) z.1 *
        (Q.hamiltonian (z.2, x) - P.hamiltonian (z.2, x)) := by
  have hD : Differentiable ℝ (fun w : ℝ × ℝ ↦
      (cylindricalInterpolation P Q a ha).hamiltonian (w, x)) :=
    (contMDiff_iff_contDiff.mp ((cylindricalInterpolation P Q a ha).hamiltonian.contMDiff.comp
      (contMDiff_id.prodMk (contMDiff_const (c := x))))).differentiable (by simp)
  unfold ContinuationData.curvature
  rw [TauCeti.fderiv_apply_mk_one_zero (hD z)]
  change deriv (fun s ↦ P.hamiltonian (z.2, x) + Real.smoothTransition (a s) *
    (Q.hamiltonian (z.2, x) - P.hamiltonian (z.2, x))) z.1 = _
  have hb : DifferentiableAt ℝ (fun s ↦ Real.smoothTransition (a s)) z.1 :=
    (Real.smoothTransition.contDiff.comp ha).differentiable (by simp) z.1
  rw [deriv_const_add, deriv_mul_const hb]

/-- The one-way joining data are stationary on the actual negative and positive tails. -/
theorem cylindricalContinuationBetween_ends (P Q : StripData form) :
    (cylindricalContinuationBetween P Q).CylindricalEnds 1
      (fun t x ↦ P.hamiltonian (t, x)) (fun t x ↦ Q.hamiltonian (t, x)) := by
  constructor
  · intro s hs
    exact (cylindricalInterpolation_negative P Q id contDiff_id
      (show id s ≤ 0 by change s ≤ 0; linarith)).1
  · intro s hs
    exact (cylindricalInterpolation_positive P Q id contDiff_id (le_of_lt hs)).1

/-- A nonnegative integrable majorant for the absolute derivative of the
clock profile bounds the accumulated curvature along every native solution.
The comparison depends on the actual end Hamiltonians through their uniform
difference on the closed unit time interval. -/
theorem cylindricalInterpolation_curvatureCost_le (P Q : StripData form)
    (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) {R : ℝ} {Hm Hp : ℝ → M → ℝ}
    (hends : (cylindricalInterpolation P Q a ha).CylindricalEnds R Hm Hp)
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip (cylindricalInterpolation P Q a ha) lower upper input output)
    {B : ℝ}
    (hH : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      |Q.hamiltonian (t, x) - P.hamiltonian (t, x)| ≤ B)
    {m : ℝ → ℝ} (hm : Integrable m)
    (hmaj : ∀ s, |deriv (fun r ↦ Real.smoothTransition (a r)) s| ≤ m s) :
    (∫ z in openStrip, |(cylindricalInterpolation P Q a ha).curvature z (stripMap u.map z)|) ≤
      B * ∫ s, m s := by
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  have hset : openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by ext z; simp [openStrip]
  have hgi : IntegrableOn (fun z : ℝ × ℝ ↦ m z.1 * B) openStrip := by
    rw [IntegrableOn, hset, hvol, ← Measure.prod_restrict, Measure.restrict_univ]
    exact hm.mul_prod (integrableOn_const (measure_Ioo_lt_top.ne))
  have hmem : MeasurableSet openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
  calc
    (∫ z in openStrip, |(cylindricalInterpolation P Q a ha).curvature z (stripMap u.map z)|)
        ≤ ∫ z in openStrip, m z.1 * B := by
      refine setIntegral_mono_on (u.curvature_integrable hends).abs hgi hmem fun z hz ↦ ?_
      rw [cylindricalInterpolation_curvature, abs_mul]
      exact mul_le_mul (hmaj _) (hH _ hz _) (abs_nonneg _) ((abs_nonneg _).trans (hmaj _))
    _ = (∫ s, m s) * ∫ t in Ioo (0 : ℝ) 1, B := by
      rw [hset, hvol]
      simpa only [setIntegral_univ] using
        (setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
          m (fun _ : ℝ ↦ B) (univ : Set ℝ) (Ioo (0 : ℝ) 1))
    _ = B * ∫ s, m s := by simp [Measure.real, mul_comm]

/-- The entire native one-way interpolation costs at most the uniform end
Hamiltonian difference, with no arbitrary length-window multiplier. -/
theorem cylindricalContinuationBetween_curvatureCost_le (P Q : StripData form)
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip (cylindricalContinuationBetween P Q) lower upper input output)
    {B : ℝ}
    (hH : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      |Q.hamiltonian (t, x) - P.hamiltonian (t, x)| ≤ B) :
    (∫ z in openStrip, |(cylindricalContinuationBetween P Q).curvature z (stripMap u.map z)|) ≤ B := by
  have h := cylindricalInterpolation_curvatureCost_le P Q id contDiff_id
    (cylindricalContinuationBetween_ends P Q) u hH Real.smoothTransition.integrable_deriv
    (fun s ↦ by
      change |deriv Real.smoothTransition s| ≤ _
      rw [abs_of_nonneg (Real.smoothTransition.monotone.deriv_nonneg)])
  simpa only [cylindricalContinuationBetween, Real.smoothTransition.integral_deriv, mul_one] using h

end JainFirst.Floer
