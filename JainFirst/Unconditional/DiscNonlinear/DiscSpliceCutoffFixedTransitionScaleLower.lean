module

public import JainFirst.Unconditional.DiscNonlinear.Scale
import Mathlib.Tactic

/-! A scale-independent bound only on the actual original transition or exterior. -/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open JainFirst.NativeDiscFacePreglue
open JainFirst.Unconditional.DiscNonlinear

set_option autoImplicit false

/-- An elementary lower bound for the actual original scale field, on the
fixed annulus and exterior. No lower bound uniform at the node is asserted. -/
theorem scaleFactor_lower_off_core (ε : ℝ) {ζ : ℂ}
    (hζ : (1 : ℝ) / 8 ≤ ‖ζ‖) :
    (1 : ℝ) / 9 ≤ scaleFactor ε ζ := by
  have hr₀ : 0 ≤ radialRadius ε ζ := Real.sqrt_nonneg _
  have hrsq : radialRadius ε ζ ^ 2 = ε ^ 2 + ‖ζ‖ ^ 2 :=
    radialRadius_sq ε ζ
  have hnorm : ‖ζ‖ ≤ radialRadius ε ζ := by
    nlinarith [sq_nonneg ε, norm_nonneg ζ]
  have hr : (1 : ℝ) / 8 ≤ radialRadius ε ζ := hζ.trans hnorm
  have hd : 0 < 1 + radialRadius ε ζ := by linarith
  have hb : insertionCutoff ζ / (1 + radialRadius ε ζ) ≤ (8 : ℝ) / 9 := by
    apply (div_le_iff₀ hd).2
    nlinarith [insertionCutoff_le_one ζ]
  change (1 : ℝ) / 9 ≤ 1 - insertionCutoff ζ / (1 + radialRadius ε ζ)
  linarith

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.scaleFactor_lower_off_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.scaleFactor_lower_off_core

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open JainFirst.Unconditional.DiscNonlinear

/-- On the original fixed transition or exterior, the literal density
of the original conformal measure is at most eighty-one. The scale and
end weight are not changed, and no global source-equivalence estimate
at the marked node is asserted. -/
theorem conformalDensity_le_eightyOne_off_core (ε : ℝ) {ζ : ℂ}
    (hζ : (1 : ℝ) / 8 ≤ ‖ζ‖) :
    conformalDensity ε ζ ≤ 81 := by
  have ha : (1 : ℝ) / 9 ≤ scaleFactor ε ζ :=
    scaleFactor_lower_off_core ε hζ
  have hpos : 0 < scaleFactor ε ζ := by linarith
  have hinv : (scaleFactor ε ζ)⁻¹ ≤ 9 :=
    (inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 9)).2
      (by simpa only [one_div] using ha)
  have hnonneg : 0 ≤ (scaleFactor ε ζ)⁻¹ := inv_nonneg.mpr hpos.le
  change (scaleFactor ε ζ)⁻¹ ^ 2 ≤ 81
  nlinarith


end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.conformalDensity_le_eightyOne_off_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.conformalDensity_le_eightyOne_off_core
