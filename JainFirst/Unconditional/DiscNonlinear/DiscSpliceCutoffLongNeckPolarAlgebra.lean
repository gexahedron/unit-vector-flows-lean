module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! The literal polar pairing that compensates the norm and the end
weight of an original conformal disc-section row. It is algebraic:
the analytic change of variables and the actual symbol/traces are
separate and are not assumed here. -/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact angular target rotation before any compatibility of the
frozen norm or J is assumed. -/
def discNeckPolarGauge (J : E →L[ℝ] E) (c s : ℝ) : E →L[ℝ] E :=
  c • ContinuousLinearMap.id ℝ E - s • J

theorem discNeckPolarGauge_apply (J : E →L[ℝ] E) (c s : ℝ) (v : E) :
    discNeckPolarGauge J c s v = c • v - s • J v := rfl

/-- Complex rotation of the output converts the frozen symbol into
the radial/angular symbol, with no approximation. -/
theorem discNeckPolarGauge_frozen_symbol (J : E →L[ℝ] E)
    (hJ : ∀ x, J (J x) = -x) (c s : ℝ) (d₁ d₂ : E) :
    discNeckPolarGauge J c s (d₁ + J d₂) =
      (c • d₁ + s • d₂) + J (-s • d₁ + c • d₂) := by
  simp only [discNeckPolarGauge_apply,map_add,map_smul,map_neg,hJ,smul_neg,neg_smul]
  abel

/-- `σ` is the sign of the original attaching-side coordinate.
The physical source factor is a, the original strip weight is w, and
the measure readback on the logarithmic half-annulus is r²/a².
The covector factor a/(r*w) cancels that density and both physical
jet scales exactly. No change of either Banach norm is made. -/
theorem discNeckPolarGauge_original_weight_pairing (J : E →L[ℝ] E)
    (hJ : ∀ x, J (J x) = -x) (ℓ : E →L[ℝ] ℝ)
    (c s σ β : ℝ) {a r w : ℝ} (ha : a ≠ 0) (hr : r ≠ 0) (hw : w ≠ 0)
    (d₁ d₂ : E) :
    (r ^ 2 / a ^ 2) * (β * (σ * (a / (r * w))) *
      ℓ (discNeckPolarGauge J c s ((w * a) • (d₁ + J d₂)))) =
      β * ℓ ((σ * r) • (c • d₁ + s • d₂) +
        J ((σ * r) • (-s • d₁ + c • d₂))) := by
  rw [map_smul,discNeckPolarGauge_frozen_symbol J hJ]
  rw [map_smul,smul_eq_mul]
  rw [J.map_smul (σ * r) (-s • d₁ + c • d₂), ← smul_add, map_smul, smul_eq_mul]
  field_simp [ha,hr,hw]

/-- Original symbols at a given physical strip point differ by the
exact first and zeroth order errors; the longitudinal derivative is
unchanged. -/
theorem discNeck_original_slot_difference
    (J J₀ Z : E →L[ℝ] E) (g₁ g₂ v : E) :
    (g₁ + J g₂ + Z v) - (g₁ + J₀ g₂) = (J - J₀) g₂ + Z v := by
  rw [sub_apply]
  abel

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckPolarGauge_frozen_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckPolarGauge_frozen_symbol

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckPolarGauge_original_weight_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckPolarGauge_original_weight_pairing
