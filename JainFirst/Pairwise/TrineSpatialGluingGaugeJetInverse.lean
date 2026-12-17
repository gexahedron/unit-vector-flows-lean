module

public import JainFirst.Pairwise.TrineSpatialGluingGaugeJetFields
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Uniform continuity of the inverse first jet

The inverse is taken in the Banach algebra of bounded continuous operator
fields. Evaluation identifies it with the pointwise fibre inverse. The two
inverse derivative fields are the exact differentiated-inverse formulas.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local notation "Pt" => ℝ × ℝ
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local notation "Endo" => V →L[ℝ] V

/-- The selected forward field belongs to the unit neighborhood in the
Banach algebra of bounded continuous fields. -/
theorem edgeGaugeField_isUnit (C : Bool → ℝ →ᵇ Endo)
    (hSmall : ∀ b s, ‖C b s‖ ≤ 1/2) : IsUnit (edgeGaugeField C) := by
  have hn : ‖edgeGaugeField C - 1‖ ≤ (1/2 : ℝ) := by
    apply (BoundedContinuousFunction.norm_le (by norm_num)).2
    intro z
    change ‖edgeGauge (fun b ↦ C b) z - 1‖ ≤ 1/2
    have hc0 : 0 ≤ edgeGaugeCutoff z.2 :=
      sub_nonneg.mpr (TauCeti.Floer.pregluingCutoff_le_one _)
    have hc1 : edgeGaugeCutoff z.2 ≤ 1 :=
      sub_le_self _ (TauCeti.Floer.pregluingCutoff_nonneg _)
    have he : edgeGauge (fun b ↦ C b) z - 1 =
        (1 - edgeGaugeCutoff z.2) • C false z.1 + edgeGaugeCutoff z.2 • C true z.1 := by
      dsimp only [edgeGauge]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hc1), abs_of_nonneg hc0]
    calc
      _ ≤ (1-edgeGaugeCutoff z.2)*(1/2) + edgeGaugeCutoff z.2*(1/2) := add_le_add
        (mul_le_mul_of_nonneg_left (hSmall false z.1) (sub_nonneg.mpr hc1))
        (mul_le_mul_of_nonneg_left (hSmall true z.1) hc0)
      _ = _ := by ring
  have hn' : ‖1 - edgeGaugeField C‖ ≤ (1/2 : ℝ) := by
    apply (BoundedContinuousFunction.norm_le (by norm_num)).2
    intro z
    change ‖1 - edgeGauge (fun b ↦ C b) z‖ ≤ 1/2
    rw [norm_sub_rev]
    exact (BoundedContinuousFunction.norm_coe_le_norm (edgeGaugeField C - 1) z).trans hn
  have hlt : ‖1 - edgeGaugeField C‖ < 1 := hn'.trans_lt (by norm_num)
  have he : (1 : Pt →ᵇ Endo) - (1-edgeGaugeField C) = edgeGaugeField C := by
    apply BoundedContinuousFunction.ext
    intro z
    change (1 : Endo) - (1-edgeGaugeField C z) = edgeGaugeField C z
    abel
  rw [← he]
  exact isUnit_one_sub_of_norm_lt_one (R := Pt →ᵇ Endo) hlt

/-- The reverse coefficient as one element of the bounded-function algebra. -/
@[expose] def edgeGaugeInverseField (C : Bool → ℝ →ᵇ Endo) : Pt →ᵇ Endo :=
  Ring.inverse (edgeGaugeField C)

/-- Evaluation of the algebra inverse is the actual pointwise fibre inverse. -/
theorem edgeGaugeInverseField_apply (C : Bool → ℝ →ᵇ Endo)
    (hSmall : ∀ b s, ‖C b s‖ ≤ 1/2) (z : Pt) :
    edgeGaugeInverseField C z = (edgeGauge (fun b ↦ C b) z).inverse := by
  let ev : (Pt →ᵇ Endo) →* Endo := {
    toFun := fun f ↦ f z
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl }
  have he := (edgeGaugeField_isUnit C hSmall).map_ringInverse ev
  simpa only [ev, edgeGaugeInverseField, MonoidHom.coe_mk, OneHom.coe_mk,
    ContinuousLinearMap.ringInverse_eq_inverse, edgeGaugeField_apply] using he

/-- The longitudinal inverse derivative coefficient. -/
@[expose] def edgeGaugeInverseLongitudinalField
    (C dC : Bool → ℝ →ᵇ Endo) : Pt →ᵇ Endo :=
  -(edgeGaugeInverseField C * (edgeGaugeLongitudinalField dC * edgeGaugeInverseField C))

/-- The transverse inverse derivative coefficient. -/
@[expose] def edgeGaugeInverseTransverseField (C : Bool → ℝ →ᵇ Endo) : Pt →ᵇ Endo :=
  -(edgeGaugeInverseField C * (edgeGaugeTransverseField C * edgeGaugeInverseField C))

/-- Uniform parameter continuity of the selected inverse. -/
theorem continuous_edgeGaugeInverseField {α : Type*} [TopologicalSpace α]
    (C : α → Bool → ℝ →ᵇ Endo) (hC : ∀ b, Continuous (fun a ↦ C a b))
    (hSmall : ∀ a b s, ‖C a b s‖ ≤ 1/2) :
    Continuous (fun a ↦ edgeGaugeInverseField (C a)) := by
  apply continuous_iff_continuousAt.2
  intro a
  have hi : ContinuousAt (fun f : Pt →ᵇ Endo ↦ Ring.inverse f) (edgeGaugeField (C a)) :=
    (differentiableAt_inverse (𝕜 := ℝ) (R := Pt →ᵇ Endo)
      (edgeGaugeField_isUnit (C a) (hSmall a))).continuousAt
  exact hi.comp (f := fun b : α ↦ edgeGaugeField (C b))
    (continuous_edgeGaugeField C hC).continuousAt

/-- Uniform parameter continuity of both differentiated inverse coefficients. -/
theorem continuous_edgeGaugeInverseDerivativeFields {α : Type*} [TopologicalSpace α]
    (C dC : α → Bool → ℝ →ᵇ Endo)
    (hC : ∀ b, Continuous (fun a ↦ C a b))
    (hdC : ∀ b, Continuous (fun a ↦ dC a b))
    (hSmall : ∀ a b s, ‖C a b s‖ ≤ 1/2) :
    Continuous (fun a ↦ edgeGaugeInverseLongitudinalField (C a) (dC a)) ∧
    Continuous (fun a ↦ edgeGaugeInverseTransverseField (C a)) := by
  have hi := continuous_edgeGaugeInverseField C hC hSmall
  exact ⟨(hi.mul ((continuous_edgeGaugeLongitudinalField dC hdC).mul hi)).neg,
    (hi.mul ((continuous_edgeGaugeTransverseField C hC).mul hi)).neg⟩

/-- The inverse coefficient fields represent the actual two spatial derivatives. -/
theorem edgeGauge_inverse_derivative_fields
    (C dC : Bool → ℝ →ᵇ Endo) (hC : ∀ b, ContDiff ℝ ∞ (C b))
    (hdC : ∀ b s, dC b s = deriv (C b) s)
    (hSmall : ∀ b s, ‖C b s‖ ≤ 1/2) (z : Pt) :
    fderiv ℝ (fun w ↦ (edgeGauge (fun b ↦ C b) w).inverse) z (1, 0) =
      edgeGaugeInverseLongitudinalField C dC z ∧
    fderiv ℝ (fun w ↦ (edgeGauge (fun b ↦ C b) w).inverse) z (0, 1) =
      edgeGaugeInverseTransverseField C z := by
  let K := max ‖dC false‖ ‖dC true‖
  have hK : 0 ≤ K := (norm_nonneg (dC false)).trans (le_max_left _ _)
  have hD (b : Bool) (s : ℝ) : ‖deriv (C b) s‖ ≤ K := by
    rw [← hdC]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ s).trans
      (by cases b with
        | false => exact le_max_left _ _
        | true => exact le_max_right _ _)
  have hb := (edgeGauge_bounds (fun b ↦ C b) hC hSmall hK hD).choose_spec
  have hf := hb.2.1.differentiable (by simp) z
  have hi := hb.2.2.1 z
  have hfields := edgeGauge_derivative_fields C dC hC hdC z
  constructor
  · rw [hf.fderiv_clm_inverse hi, hfields.1]
    change -((edgeGauge (fun b ↦ C b) z).inverse *
      (edgeGaugeLongitudinalField dC z * (edgeGauge (fun b ↦ C b) z).inverse)) = _
    change _ = -(edgeGaugeInverseField C z *
      (edgeGaugeLongitudinalField dC z * edgeGaugeInverseField C z))
    rw [edgeGaugeInverseField_apply C hSmall]
  · rw [hf.fderiv_clm_inverse hi, hfields.2]
    change -((edgeGauge (fun b ↦ C b) z).inverse *
      (edgeGaugeTransverseField C z * (edgeGauge (fun b ↦ C b) z).inverse)) = _
    change _ = -(edgeGaugeInverseField C z *
      (edgeGaugeTransverseField C z * edgeGaugeInverseField C z))
    rw [edgeGaugeInverseField_apply C hSmall]

end JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
