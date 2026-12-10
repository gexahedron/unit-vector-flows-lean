module

import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckMarkedPhysicalACMean

/-! Exact API and axiom audit for the weighted physical AC mean estimate.
This checks the cutoff/Leibniz prerequisite only, not the uniform inverse. -/

open MeasureTheory
open scoped ENNReal Interval
open JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ExtendedMarkedPolar

set_option autoImplicit false

example :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (upper : Bool) (node : ℝ) {R : ℝ} (hR0 : Real.log 32 ≤ R) (δ : ℝ)
      (ℓ : E →L[ℝ] ℝ) (jₛ jₜ : (ℝ × ℝ) → E) (m : ℝ → ℝ)
      (hB : IntegrableOn (centeredOriginalMeasuredRadialMeanDerivative upper node R δ ℓ jₛ jₜ)
        (centeredMarkedRadialBand R))
      (hFTC : ∀ x ∈ centeredMarkedRadialBand R, m x - m 0 =
        ∫ t in 0..x, centeredOriginalMeasuredRadialMeanDerivative upper node R δ ℓ jₛ jₜ t),
      centeredOriginalDeltaPhysicalFourthMass upper node R δ
          (fun x ↦ ENNReal.ofReal (‖m x - m 0‖ ^ 4)) ^ (1 / 4 : ℝ) ≤
        (ENNReal.ofReal (Real.exp (|δ| * (centeredMarkedRawUpper R - centeredMarkedRawLower R))) *
            (2 * ENNReal.ofReal (Real.sqrt 6))) *
          centeredOriginalDeltaPhysicalFourthMass upper node R δ
            (fun x ↦ ENNReal.ofReal
              (‖centeredOriginalMeasuredRadialMeanDerivative upper node R δ ℓ jₛ jₜ x‖ ^ 4)) ^
              (1 / 4 : ℝ) :=
  @JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ExtendedMarkedPolar.centeredOriginalDeltaPhysicalFourthRoot_le_of_measuredRadialPrimitive

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ExtendedMarkedPolar.centeredOriginalDeltaPhysicalFourthRoot_le_of_measuredRadialPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ExtendedMarkedPolar.centeredOriginalDeltaPhysicalFourthRoot_le_of_measuredRadialPrimitive
