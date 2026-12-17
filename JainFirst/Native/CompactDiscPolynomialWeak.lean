module

public import JainFirst.Native.CompactDiscPolynomialDensity
public import JainFirst.DiscRotatingLine
import all JainFirst.DiscSobolev

/-!
# Polynomial solutions in the actual weak disc space

The global scalar formulas give actual elements of the rotating-line Sobolev
domain. Their equation is the existing normalized weak Cauchy--Riemann operator,
and their continuous representatives agree with the formulas on the closed disc.
The right-hand sides are dense in the original open-disc measure.
-/

public noncomputable section

open Complex ComplexConjugate Filter Function MeasureTheory Metric Set TauCeti
open JainFirst.DiscSobolev JainFirst.Native.CompactDiscPolynomial
open scoped ENNReal NNReal Topology ContDiff

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private instance : IsFiniteMeasure discMeasure :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

private theorem disc_ae_mem_closedBall : ∀ᵐ z ∂discMeasure, z ∈ closedBall (0 : ℂ) 1 :=
  (ae_restrict_mem disc.isOpen.measurableSet).mono fun _ hz ↦ ball_subset_closedBall hz

/-- A polynomial right-hand side in the actual open-disc `Lp` space. -/
def discPolynomialLp (p : ℝ≥0∞) (Q : MvPolynomial Bool ℂ) : DiscLp ℂ p :=
  polynomialToLp (closedBall (0 : ℂ) 1) discMeasure p disc_ae_mem_closedBall Q

theorem discPolynomialLp_coeFn (p : ℝ≥0∞) (Q : MvPolynomial Bool ℂ) :
    discPolynomialLp p Q =ᵐ[discMeasure] polynomialValue Q :=
  polynomialToLp_coeFn (closedBall (0 : ℂ) 1) discMeasure p disc_ae_mem_closedBall Q

/-- These explicit right-hand sides are dense in the unchanged disc measure. -/
theorem discPolynomialLp_denseRange (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    DenseRange (discPolynomialLp p) :=
  polynomialToLp_denseRange (closedBall (0 : ℂ) 1) discMeasure p disc_ae_mem_closedBall hp

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

/-- Every polynomial right-hand side has a rotating weak solution represented by
a globally smooth function, for every twist at least `-1`. -/
theorem rotating_polynomial_smooth_solution (k : ℤ) (hk : -1 ≤ k)
    (Q : MvPolynomial Bool ℂ) :
    ∃ u : RotatingW1p hq k,
      rotatingDbarL hq k u = discPolynomialLp q Q ∧
      ∃ ξ : ℂ → ℂ, ContDiff ℝ ∞ ξ ∧
        ∀ z : closedBall (0 : ℂ) 1, representativeL hq u.val z = ξ z := by
  obtain ⟨ξ, hξ, hD, hB⟩ := exists_polynomial_solution k hk Q
  obtain ⟨u, hv, hd⟩ := exists_of_contDiff (p := (q : ℝ≥0∞)) (hξ.of_le (by simp))
  have hr (z : closedBall (0 : ℂ) 1) : representativeL hq u z = ξ z :=
    representativeL_eq_of_ae_eq hq u hξ.continuous.continuousOn hv z
  have hu : u ∈ boundarySubmodule hq id (rotatingLine k) := by
    apply (mem_boundarySubmodule hq id (rotatingLine k)).2
    intro w
    change representativeL hq u (circleInclusion w) ∈ rotatingLine k w
    rw [hr (circleInclusion w), mem_rotatingLine]
    exact hB w w.property
  refine ⟨⟨u, hu⟩, ?_, ξ, hξ, hr⟩
  apply Lp.ext
  change dbarL u =ᵐ[discMeasure] discPolynomialLp q Q
  have hpart : dbarL u =ᵐ[discMeasure]
      fun z ↦ conjWirtingerPartL (derivativeL u z) :=
    (conjWirtingerPartL (E := ℂ)).coeFn_compLpL (derivativeL u)
  filter_upwards [hpart, hd, discPolynomialLp_coeFn (q : ℝ≥0∞) Q] with z hz hdz hQz
  rw [hz, hdz, hQz]
  simpa [conjWirtingerPartL, conjWirtingerDeriv_apply, mul_add] using hD z

end JainFirst.NativeInterface.V2
