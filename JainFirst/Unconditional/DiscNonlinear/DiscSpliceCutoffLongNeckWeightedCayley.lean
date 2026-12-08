module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalTarget
public import JainFirst.Unconditional.DiscResidual.Coordinate
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! Puncture rescaling for a possible *different* face norm. The conformal
source factor, signed Cayley map and measure are those of the literal
preglue. The additional weight is tested only on its two core arms.
Nothing here selects a new completed family or changes the original one. -/

@[expose] public noncomputable section

open Complex Function MeasureTheory Set
open scoped ENNReal ContDiff

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

local notation "Point" => (ℝ × ℝ)

/-- Smooth at positive scale, this equals `(ρ+ε/ρ)^(-1/2)` on the core.
The fourth power of this weight compensates for the unweighted compact
Cartesian derivative or residual after the respective arm coordinate change. -/
def markedPunctureNeckWeight (ε : ℝ) (ζ : ℂ) : ℝ :=
  Real.sqrt (radialRadius ε ζ / (radialRadius ε ζ ^ 2 + ε))

private theorem markedPunctureNeckWeight_sq {ε : ℝ} (hε : 0 < ε) (ζ : ℂ) :
    markedPunctureNeckWeight ε ζ ^ 2 = radialRadius ε ζ / (radialRadius ε ζ ^ 2 + ε) :=
  Real.sq_sqrt (div_nonneg (radialRadius_pos hε ζ).le
    (add_nonneg (sq_nonneg _) hε.le))

/-- On the strip arm the original physical coordinates and original first
jet factor are used: after inserting the extra weight, the fourth-power
density factor relative to Cartesian area is between `1/16` and `1`. -/
theorem markedPuncture_stripArm_fourth_density
    (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) {p : Point}
    (hcore : ‖sideCoordinate upper node p‖ < 1 / 8)
    (hlo : ε ≤ radialRadius ε (sideCoordinate upper node p) ^ 2)
    (hhi : radialRadius ε (sideCoordinate upper node p) ≤ 1) :
    let w := markedPunctureNeckWeight ε (sideCoordinate upper node p)
    let a := faceSourceFactor upper node ε p
    (1 : ℝ) / 16 ≤ w ^ 4 * a ^ 2 ∧ w ^ 4 * a ^ 2 ≤ 1 := by
  let ζ := sideCoordinate upper node p
  let ρ := radialRadius ε ζ
  let w := markedPunctureNeckWeight ε ζ
  let a := faceSourceFactor upper node ε p
  have hρ : 0 < ρ := radialRadius_pos hε ζ
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have h1 : 0 < 1 + ρ := by linarith
  have hA : a = ρ / (1 + ρ) := scaleFactor_core hε hcore.le
  have hW : w ^ 2 = ρ / (ρ ^ 2 + ε) := markedPunctureNeckWeight_sq hε ζ
  have hD : 0 < (ρ ^ 2 + ε) * (1 + ρ) := by positivity
  have hE : w ^ 2 * a = ρ ^ 2 / ((ρ ^ 2 + ε) * (1 + ρ)) := by
    rw [hW,hA,div_mul_div_comm]
    ring
  have hUpper : (ρ ^ 2 + ε) * (1 + ρ) ≤ 4 * ρ ^ 2 := by
    calc
      _ ≤ (2 * ρ ^ 2) * 2 := mul_le_mul (by linarith) (by linarith)
        h1.le (by positivity)
      _ = _ := by ring
  have hLower : ρ ^ 2 ≤ (ρ ^ 2 + ε) * (1 + ρ) := by
    calc
      _ ≤ (ρ ^ 2 + ε) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hB₀ : (1 : ℝ) / 4 ≤ w ^ 2 * a := by
    rw [hE,le_div_iff₀ hD]
    linarith
  have hB₁ : w ^ 2 * a ≤ 1 := by
    rw [hE,div_le_iff₀ hD,one_mul]
    exact hLower
  change (1 : ℝ) / 16 ≤ w ^ 4 * a ^ 2 ∧ w ^ 4 * a ^ 2 ≤ 1
  constructor <;> nlinarith [sq_nonneg (w ^ 2 * a - 1 / 4),
    mul_nonneg (sub_nonneg.mpr hB₀) (show 0 ≤ w ^ 2 * a + 1 / 4 by linarith),
    mul_nonneg (sub_nonneg.mpr hB₁) (show 0 ≤ 1 + w ^ 2 * a by linarith)]

/-- On the disc arm the source frame is multiplied by the exact dilation
of the signed physical Cayley derivative. The loss from inverse area
is precisely its square, not its fourth power. -/
theorem markedPuncture_discArm_fourth_density
    (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {p : Point} (hp : p ∈ Floer.closedStrip)
    (hcore : ‖sideCoordinate upper node p‖ < 1 / 8)
    (hArm : radialRadius ε (sideCoordinate upper node p) ^ 2 ≤ ε) :
    let w := markedPunctureNeckWeight ε (sideCoordinate upper node p)
    let a := faceSourceFactor upper node ε p
    let dil := ‖fderiv ℝ (discCoordinate upper node ε) p (1,0)‖
    (1 : ℝ) / 16 ≤ w ^ 4 * a ^ 2 * dil ^ 2 ∧ w ^ 4 * a ^ 2 * dil ^ 2 ≤ 4 := by
  let ζ := sideCoordinate upper node p
  let ρ := radialRadius ε ζ
  let d := ζ.re ^ 2 + (ζ.im + ε) ^ 2
  let w := markedPunctureNeckWeight ε ζ
  let a := faceSourceFactor upper node ε p
  let dil := ‖fderiv ℝ (discCoordinate upper node ε) p (1,0)‖
  have hρ : 0 < ρ := radialRadius_pos hε ζ
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have hρ₁ : ρ ≤ 1 := (sq_le_sq₀ hρ.le zero_le_one).1 (by simpa using hArm.trans hε₁)
  have hIm : 0 ≤ ζ.im := sideCoordinate_im_nonneg upper node hp
  have hS : ρ ^ 2 = ε ^ 2 + (ζ.re ^ 2 + ζ.im ^ 2) := by
    rw [radialRadius_sq, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hdLo : ρ ^ 2 ≤ d := by
    dsimp only [d]
    nlinarith [mul_nonneg hIm hε.le]
  have hdHi : d ≤ 2 * ρ ^ 2 := by
    dsimp only [d]
    nlinarith [sq_nonneg (ζ.im - ε), sq_nonneg ζ.re]
  have hd : 0 < d := hρ2.trans_le hdLo
  have hA : a = ρ / (1 + ρ) := scaleFactor_core hε hcore.le
  have hW : w ^ 2 = ρ / (ρ ^ 2 + ε) := markedPunctureNeckWeight_sq hε ζ
  have hdil : dil = 2 * ε / d := norm_fderiv_discCoordinate_core upper node hε hp hcore
  have hD : 0 < (ρ ^ 2 + ε) * (1 + ρ) * d := by positivity
  have hE : w ^ 2 * a * dil = (2 * ε * ρ ^ 2) / ((ρ ^ 2 + ε) * (1 + ρ) * d) := by
    rw [hW,hA,hdil,div_mul_div_comm,div_mul_div_comm]
    ring
  have hUpper : (ρ ^ 2 + ε) * (1 + ρ) * d ≤ 8 * ε * ρ ^ 2 := by
    calc
      _ ≤ ((2 * ε) * 2) * (2 * ρ ^ 2) :=
        mul_le_mul (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
          hdHi hd.le (by positivity)
      _ = _ := by ring
  have hLower : ε * ρ ^ 2 ≤ (ρ ^ 2 + ε) * (1 + ρ) * d := by
    simpa only [mul_one] using
      (mul_le_mul (mul_le_mul (le_add_of_nonneg_left (sq_nonneg ρ))
        (show (1 : ℝ) ≤ 1 + ρ by linarith) zero_le_one (by positivity))
        hdLo hρ2.le (by positivity))
  have hB₀ : (1 : ℝ) / 4 ≤ w ^ 2 * a * dil := by
    rw [hE,le_div_iff₀ hD]
    linarith
  have hB₁ : w ^ 2 * a * dil ≤ 2 := by
    rw [hE,div_le_iff₀ hD]
    linarith
  change (1 : ℝ) / 16 ≤ w ^ 4 * a ^ 2 * dil ^ 2 ∧ w ^ 4 * a ^ 2 * dil ^ 2 ≤ 4
  constructor <;> nlinarith [
    mul_nonneg (sub_nonneg.mpr hB₀) (show 0 ≤ w ^ 2 * a * dil + 1 / 4 by linarith),
    mul_nonneg (sub_nonneg.mpr hB₁) (show 0 ≤ 2 + w ^ 2 * a * dil by linarith)]

private theorem markedPuncture_cayley_injOn (upper : Bool) (node : ℝ)
    {ε : ℝ} (hε : 0 < ε) {U : Set Point} (hStrip : U ⊆ Floer.closedStrip)
    (hCore : ∀ p ∈ U, ‖sideCoordinate upper node p‖ < 1 / 8) :
    InjOn (discCoordinate upper node ε) U := by
  intro p hp q hq h
  let ζ := sideCoordinate upper node p
  let η := sideCoordinate upper node q
  let c := Complex.I * (ε : ℂ)
  have h₁ : ζ + c ≠ 0 := by
    have h' := sideCoordinate_denominator_ne_zero upper node hε (hStrip hp)
    simpa only [ζ,c,insertionCutoff_one (hCore p hp).le,mul_one] using h'
  have h₂ : η + c ≠ 0 := by
    have h' := sideCoordinate_denominator_ne_zero upper node hε (hStrip hq)
    simpa only [η,c,insertionCutoff_one (hCore q hq).le,mul_one] using h'
  have hcross : (ζ - c) * (η + c) = (η - c) * (ζ + c) :=
    (div_eq_div_iff h₁ h₂).1 (by
      simpa only [discCoordinate,cutoffCayley,insertionCutoff_one (hCore p hp).le,
        insertionCutoff_one (hCore q hq).le,mul_one,ζ,η,c] using h)
  have hProd : (ζ - η) * (2 * c) = 0 := by linear_combination hcross
  have hNZ : (2 : ℂ) * c ≠ 0 := by
    exact mul_ne_zero (by norm_num) (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne'))
  have hEq : ζ = η := sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_right hNZ)
  have hre := congrArg Complex.re hEq
  have him := congrArg Complex.im hEq
  cases upper <;> apply Prod.ext <;>
    simp only [ζ,η,sideCoordinate_re,sideCoordinate_im,Bool.false_eq_true,ite_true,ite_false] at hre him <;>
    linarith

private def markedPuncture_complexMultiplier (a : ℂ) : ℂ →L[ℝ] ℂ :=
  (a • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

private theorem markedPuncture_complexMultiplier_det (a : ℂ) :
    (markedPuncture_complexMultiplier a).det = Complex.normSq a := by
  change ((a • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).restrictScalars ℝ).det = _
  rw [LinearMap.det_restrictScalars_eq_normSq, LinearMap.det_smul, LinearMap.det_id]
  simp

private theorem markedPuncture_disc_conformal_pullback (upper : Bool) (node : ℝ)
    {ε : ℝ} (hε : 0 < ε) {U : Set Point} (hU : MeasurableSet U)
    (hStrip : U ⊆ Floer.closedStrip)
    (hCore : ∀ p ∈ U, ‖sideCoordinate upper node p‖ < 1 / 8) (g : ℂ → ℝ≥0∞) :
    let d := discCoordinate upper node ε
    (∫⁻ y in d '' U, g y) =
      ∫⁻ p in U, ENNReal.ofReal (‖fderiv ℝ d p (1,0)‖ ^ 2) * g (d p) := by
  let d := discCoordinate upper node ε
  let L := Complex.equivRealProdCLM
  let V := L ⁻¹' U
  let F := d ∘ L
  let D (z : ℂ) := markedPuncture_complexMultiplier (fderiv ℝ d (L z) (1,0))
  have hV : MeasurableSet V := hU.preimage L.continuous.measurable
  have hF (z : ℂ) (hz : z ∈ V) : HasFDerivWithinAt F (D z) V z := by
    let A := fderiv ℝ d (L z)
    have hA : A (0,1) = I * A (1,0) :=
      fderiv_discCoordinate_core_cauchyRiemann upper node hε (hStrip hz) (hCore (L z) hz)
    have hDA : A.comp L.toContinuousLinearMap = D z := by
      ext w
      have hL : L w = w.re • ((1,0) : Point) + w.im • ((0,1) : Point) := by
        apply Prod.ext <;> simp [L]
      change A (L w) = (A (1,0)) * w
      rw [hL,map_add,map_smul,map_smul,hA]
      have hw : ((w.re : ℂ) + (w.im : ℂ) * I) = w := by apply Complex.ext <;> simp
      conv_rhs => rw [← hw]
      simp only [Complex.real_smul]
      ring
    have hd := (differentiableAt_discCoordinate upper node hε (hStrip hz)).hasFDerivAt
    exact ((hd.comp z L.hasFDerivAt).congr_fderiv hDA).hasFDerivWithinAt
  have hInj := markedPuncture_cayley_injOn upper node hε hStrip hCore
  have hFinj : InjOn F V := fun _ hp _ hq h ↦ L.injective (hInj hp hq h)
  have hImage : F '' V = d '' U := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨L z,hz,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨L.symm p,by simpa [V],by simp [F]⟩
  change (∫⁻ y in d '' U, g y) = _
  calc
    (∫⁻ y in d '' U, g y) = ∫⁻ y in F '' V, g y := by rw [hImage]
    _ = ∫⁻ z in V, ENNReal.ofReal |(D z).det| * g (F z) :=
      lintegral_image_eq_lintegral_abs_det_fderiv_mul
        (μ := (volume : Measure ℂ)) hV hF hFinj g
    _ = ∫⁻ z in V, ENNReal.ofReal (‖fderiv ℝ d (L z) (1,0)‖ ^ 2) * g (d (L z)) := by
      apply setLIntegral_congr_fun hV
      intro z _
      change ENNReal.ofReal |(markedPuncture_complexMultiplier
        (fderiv ℝ d (L z) (1,0))).det| * g (d (L z)) = _
      rw [markedPuncture_complexMultiplier_det,← Complex.sq_norm,abs_of_nonneg (sq_nonneg _)]
    _ = _ := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      L.toHomeomorph.measurableEmbedding
      (fun p : Point ↦ ENNReal.ofReal (‖fderiv ℝ d p (1,0)‖ ^ 2) * g (d p)) U

/-- Actual p=4 change of variables on the disc arm, for an arbitrary
nonnegative fourth-power slot on the original Cayley image. The same
fibre readback is used on each side. For a first-order slot the disc
dilation multiplies the original conformal first jet. This is only a
scalar density comparison; it does not identify completed moving traces,
transport a target frame, or select a new family of sections. -/
theorem markedPuncture_discArm_measuredLp_fourth
    (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {U : Set Point} (hU : MeasurableSet U) (hStrip : U ⊆ Floer.openStrip)
    (hCore : ∀ p ∈ U, ‖sideCoordinate upper node p‖ < 1 / 8)
    (hArm : ∀ p ∈ U, radialRadius ε (sideCoordinate upper node p) ^ 2 ≤ ε)
    (g : ℂ → ℝ≥0∞) :
    let d := discCoordinate upper node ε
    let w (p : Point) := markedPunctureNeckWeight ε (sideCoordinate upper node p)
    let a := faceSourceFactor upper node ε
    let dil (p : Point) := ‖fderiv ℝ d p (1,0)‖
    let G := ∫⁻ y in d '' U, g y
    let H := ∫⁻ p in U, ENNReal.ofReal ((w p * a p * dil p) ^ 4) * g (d p)
      ∂faceConformalMeasure upper node ε
    ENNReal.ofReal (1 / 16 : ℝ) * G ≤ H ∧ H ≤ 4 * G := by
  let d := discCoordinate upper node ε
  let w (p : Point) := markedPunctureNeckWeight ε (sideCoordinate upper node p)
  let a := faceSourceFactor upper node ε
  let dil (p : Point) := ‖fderiv ℝ d p (1,0)‖
  let ρf (p : Point) := conformalDensity ε (sideCoordinate upper node p)
  let G := ∫⁻ y in d '' U, g y
  let H := ∫⁻ p in U, ENNReal.ofReal ((w p * a p * dil p) ^ 4) * g (d p)
    ∂faceConformalMeasure upper node ε
  let J (p : Point) := ENNReal.ofReal (dil p ^ 2) * g (d p)
  let k (p : Point) := w p ^ 4 * a p ^ 2 * dil p ^ 2
  have hClosed : U ⊆ Floer.closedStrip := hStrip.trans openStrip_subset_closedStrip
  have hG : G = ∫⁻ p in U, J p :=
    markedPuncture_disc_conformal_pullback upper node hε hU hClosed hCore g
  have hM : Measurable (fun p ↦ ENNReal.ofReal (ρf p)) :=
    ((contDiff_conformalDensity hε).continuous.comp
      (sideCoordinate_contDiff upper node).continuous).measurable.ennreal_ofReal
  have hH : H = ∫⁻ p in U, ENNReal.ofReal (k p) * J p := by
    dsimp only [H]
    rw [faceConformalMeasure_exact upper node hε,
      setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ hM _ hU
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      Measure.restrict_restrict_of_subset hStrip]
    apply setLIntegral_congr_fun hU
    intro p _
    have ha : a p ≠ 0 := (faceSourceFactor_pos upper node hε p).ne'
    have hEq : (a p)⁻¹ ^ 2 * (w p * a p * dil p) ^ 4 = k p * dil p ^ 2 := by
      dsimp only [k]
      field_simp [ha]
    change ENNReal.ofReal ((a p)⁻¹ ^ 2) *
        (ENNReal.ofReal ((w p * a p * dil p) ^ 4) * g (d p)) =
      ENNReal.ofReal (k p) * (ENNReal.ofReal (dil p ^ 2) * g (d p))
    rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (by dsimp only [k]; positivity),hEq]
  change ENNReal.ofReal (1 / 16 : ℝ) * G ≤ H ∧ H ≤ 4 * G
  rw [hG,hH,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (4 : ℝ≥0∞) _ (by norm_num)]
  constructor <;> apply lintegral_mono_ae <;>
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Point)) hU] with p hp
  · have h := (markedPuncture_discArm_fourth_density upper node hε hε₁
      (hClosed hp) (hCore p hp) (hArm p hp)).1
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _
  · have h := (markedPuncture_discArm_fourth_density upper node hε hε₁
      (hClosed hp) (hCore p hp) (hArm p hp)).2
    have h' : ENNReal.ofReal (k p) ≤ (4 : ℝ≥0∞) := by
      calc
        _ ≤ ENNReal.ofReal (4 : ℝ) := ENNReal.ofReal_le_ofReal h
        _ = _ := by norm_num
    exact mul_le_mul_left h' _

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_stripArm_fourth_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_stripArm_fourth_density

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_discArm_fourth_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_discArm_fourth_density

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_discArm_measuredLp_fourth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_discArm_measuredLp_fourth
