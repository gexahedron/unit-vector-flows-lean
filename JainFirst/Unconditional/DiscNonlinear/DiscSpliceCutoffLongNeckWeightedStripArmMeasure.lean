module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedCayley

/-! The untouched, signed strip coordinate is an affine plane isometry.
This transports the original conformally measured numerator on the strip
arm, without making an identification of completed section spaces. -/

@[expose] public noncomputable section

open Complex Function MeasureTheory Set
open scoped ENNReal

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Point" => (ℝ × ℝ)

private theorem markedPuncture_sideCoordinate_integral (upper : Bool) (node : ℝ)
    {U : Set Point} (hU : MeasurableSet U) (g : ℂ → ℝ≥0∞) :
    (∫⁻ y in sideCoordinate upper node '' U, g y) =
      ∫⁻ p in U, g (sideCoordinate upper node p) := by
  let L := Complex.equivRealProdCLM
  let V := L ⁻¹' U
  let F := sideCoordinate upper node ∘ L
  let b := sideCoordinate upper node (0,0)
  let D : ℂ →L[ℝ] ℂ := if upper then -ContinuousLinearMap.id ℝ ℂ
    else ContinuousLinearMap.id ℝ ℂ
  have hForm : F = fun z : ℂ ↦ b + (if upper then -z else z) := by
    funext z
    change sideCoordinate upper node (L z) = _
    rw [sideCoordinate_eq_add,sideLinear_apply]
    have hL : ((L z).1 : ℂ) + ((L z).2 : ℂ) * I = z := by
      apply Complex.ext <;> simp [L]
    rw [hL]
    change b + ((sideSign upper : ℝ) : ℂ) * z = _
    cases upper <;> simp [sideSign]
  have hV : MeasurableSet V := hU.preimage L.continuous.measurable
  have hDeriv (z : ℂ) (_ : z ∈ V) : HasFDerivWithinAt F D V z := by
    rw [hForm]
    cases upper
    · exact ((hasFDerivAt_id z).const_add b).hasFDerivWithinAt
    · exact ((hasFDerivAt_id z).neg.const_add b).hasFDerivWithinAt
  have hInj : Injective F := by
    rw [hForm]
    intro x y h
    have h' := add_left_cancel h
    cases upper <;> simpa using h'
  have hJac : |D.det| = 1 := by
    cases upper
    · change |(LinearMap.id : ℂ →ₗ[ℝ] ℂ).det| = 1
      simp
    · change |(-(LinearMap.id : ℂ →ₗ[ℝ] ℂ)).det| = 1
      rw [← neg_one_smul ℝ (LinearMap.id : ℂ →ₗ[ℝ] ℂ),
        LinearMap.det_smul,LinearMap.det_id,Complex.finrank_real_complex]
      norm_num
  have hImage : F '' V = sideCoordinate upper node '' U := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨L z,hz,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨L.symm p,by simpa [V],by simp [F]⟩
  calc
    _ = ∫⁻ y in F '' V, g y := by rw [hImage]
    _ = ∫⁻ z in V, ENNReal.ofReal |D.det| * g (F z) :=
      lintegral_image_eq_lintegral_abs_det_fderiv_mul
        (μ := (volume : Measure ℂ)) hV hDeriv hInj.injOn g
    _ = ∫⁻ z in V, g (F z) := by simp [hJac]
    _ = _ := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      L.toHomeomorph.measurableEmbedding (fun p : Point ↦ g (sideCoordinate upper node p)) U

/-- Actual original measured fourth power on the strip arm. The weight is
only an additional scalar on the original conformal jet, and the image
uses the literal signed affine coordinate at the attaching edge. -/
theorem markedPuncture_stripArm_measuredLp_fourth
    (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {U : Set Point} (hU : MeasurableSet U) (hStrip : U ⊆ Floer.openStrip)
    (hCore : ∀ p ∈ U, ‖sideCoordinate upper node p‖ < 1 / 8)
    (hArm : ∀ p ∈ U, ε ≤ radialRadius ε (sideCoordinate upper node p) ^ 2)
    (hRadius : ∀ p ∈ U, radialRadius ε (sideCoordinate upper node p) ≤ 1)
    (g : ℂ → ℝ≥0∞) :
    let ζ := sideCoordinate upper node
    let w (p : Point) := markedPunctureNeckWeight ε (ζ p)
    let a := faceSourceFactor upper node ε
    let G := ∫⁻ y in ζ '' U, g y
    let H := ∫⁻ p in U, ENNReal.ofReal ((w p * a p) ^ 4) * g (ζ p)
      ∂faceConformalMeasure upper node ε
    ENNReal.ofReal (1 / 16 : ℝ) * G ≤ H ∧ H ≤ G := by
  let ζ := sideCoordinate upper node
  let w (p : Point) := markedPunctureNeckWeight ε (ζ p)
  let a := faceSourceFactor upper node ε
  let G := ∫⁻ y in ζ '' U, g y
  let H := ∫⁻ p in U, ENNReal.ofReal ((w p * a p) ^ 4) * g (ζ p)
    ∂faceConformalMeasure upper node ε
  let k (p : Point) := w p ^ 4 * a p ^ 2
  have hG : G = ∫⁻ p in U, g (ζ p) :=
    markedPuncture_sideCoordinate_integral upper node hU g
  have hM : Measurable (fun p ↦ ENNReal.ofReal (conformalDensity ε (ζ p))) :=
    ((contDiff_conformalDensity hε).continuous.comp
      (sideCoordinate_contDiff upper node).continuous).measurable.ennreal_ofReal
  have hH : H = ∫⁻ p in U, ENNReal.ofReal (k p) * g (ζ p) := by
    dsimp only [H]
    rw [faceConformalMeasure_exact upper node hε,
      setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ hM _ hU
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      Measure.restrict_restrict_of_subset hStrip]
    apply setLIntegral_congr_fun hU
    intro p _
    have ha : a p ≠ 0 := (faceSourceFactor_pos upper node hε p).ne'
    have hEq : (a p)⁻¹ ^ 2 * (w p * a p) ^ 4 = k p := by
      dsimp only [k]
      field_simp [ha]
    change ENNReal.ofReal ((a p)⁻¹ ^ 2) *
        (ENNReal.ofReal ((w p * a p) ^ 4) * g (ζ p)) =
      ENNReal.ofReal (k p) * g (ζ p)
    rw [← mul_assoc,← ENNReal.ofReal_mul (sq_nonneg _),hEq]
  change ENNReal.ofReal (1 / 16 : ℝ) * G ≤ H ∧ H ≤ G
  rw [hG,hH,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor <;> apply lintegral_mono_ae <;>
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Point)) hU] with p hp
  · have h := (markedPuncture_stripArm_fourth_density upper node hε
      (hCore p hp) (hArm p hp) (hRadius p hp)).1
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _
  · have h := (markedPuncture_stripArm_fourth_density upper node hε
      (hCore p hp) (hArm p hp) (hRadius p hp)).2
    have hk : ENNReal.ofReal (k p) ≤ 1 := by
      exact (ENNReal.ofReal_le_ofReal h).trans_eq ENNReal.ofReal_one
    simpa only [one_mul] using mul_le_mul_left hk (g (ζ p))

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_stripArm_measuredLp_fourth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_stripArm_measuredLp_fourth
