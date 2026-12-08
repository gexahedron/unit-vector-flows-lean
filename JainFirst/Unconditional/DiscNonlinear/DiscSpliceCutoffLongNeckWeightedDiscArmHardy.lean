module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedCayley
public import JainFirst.CornerRadialHardy

/-! The marked value slot on the original signed disc arm. This uses the
already proved native weighted Cayley comparison and the established
compact fourth-power Hardy estimate, without selecting a new completion
or a new actual frame. -/

@[expose] public noncomputable section

open Complex Function MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local notation "Point" => (ℝ × ℝ)

/-- On the true disc arm, the distance to the normalized marked boundary
point `1` is bounded by four times the *actual* conformal-frame size of
the signed Cayley derivative. This includes the physical core `ζ=0`, not
just its punctured complement. -/
theorem markedPuncture_discArm_distance_le_sourceDilation
    (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {p : Point} (hp : p ∈ Floer.closedStrip)
    (hCore : ‖sideCoordinate upper node p‖ < 1 / 8)
    (hArm : radialRadius ε (sideCoordinate upper node p) ^ 2 ≤ ε) :
    let d := discCoordinate upper node ε
    let a := faceSourceFactor upper node ε p
    let dil := ‖fderiv ℝ d p (1,0)‖
    0 < ‖d p - 1‖ ∧ ‖d p - 1‖ ≤ 4 * (a * dil) := by
  let ζ := sideCoordinate upper node p
  let ρ := radialRadius ε ζ
  let b := ζ + I * (ε : ℂ)
  let a := faceSourceFactor upper node ε p
  let d := discCoordinate upper node ε
  let dil := ‖fderiv ℝ d p (1,0)‖
  have hρ : 0 < ρ := radialRadius_pos hε ζ
  have hρ₁ : ρ ≤ 1 :=
    (sq_le_sq₀ hρ.le zero_le_one).1 (by simpa using hArm.trans hε₁)
  have hb₀ : b ≠ 0 := by
    have h := sideCoordinate_denominator_ne_zero upper node hε hp
    simpa only [b,ζ,insertionCutoff_one hCore.le,mul_one] using h
  have hb : 0 < ‖b‖ := norm_pos_iff.mpr hb₀
  have hρSq : ρ ^ 2 = ε ^ 2 + (ζ.re ^ 2 + ζ.im ^ 2) := by
    rw [radialRadius_sq,Complex.sq_norm,Complex.normSq_apply]
    ring
  have hbSq : ‖b‖ ^ 2 = ζ.re ^ 2 + (ζ.im + ε) ^ 2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [b,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    ring
  have hbρ : ‖b‖ ≤ 2 * ρ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    nlinarith [sq_nonneg (ζ.im - ε),sq_nonneg ζ.re,sq_nonneg ρ]
  have ha : a = ρ / (1 + ρ) := scaleFactor_core hε hCore.le
  have hρa : ρ ≤ 2 * a := by
    rw [ha,← mul_div_assoc]
    apply (le_div_iff₀ (show 0 < 1 + ρ by linarith)).2
    nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hρ₁)]
  have hba : ‖b‖ ≤ 4 * a := by linarith
  have hDist : ‖d p - 1‖ = 2 * ε / ‖b‖ := by
    simpa only [d,discCoordinate,b,ζ,insertionCutoff_one hCore.le,mul_one] using
      cutoffCayley_norm_sub_one insertionCutoff insertionCutoff_nonneg insertionCutoff_pos_zero
        hε (sideCoordinate_mem_halfPlane upper node hp)
  have hDil : dil = 2 * ε / ‖b‖ ^ 2 := by
    rw [hbSq]
    exact norm_fderiv_discCoordinate_core upper node hε hp hCore
  change 0 < ‖d p - 1‖ ∧ ‖d p - 1‖ ≤ 4 * (a * dil)
  constructor
  · rw [hDist]
    exact div_pos (by positivity) hb
  · calc
      ‖d p - 1‖ = dil * ‖b‖ := by
        rw [hDist,hDil]
        field_simp [hb.ne']
      _ ≤ dil * (4 * a) := mul_le_mul_of_nonneg_left hba (norm_nonneg _)
      _ = 4 * (a * dil) := by ring

private theorem markedPuncture_fourth_lintegral_eq_eLpNorm
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {u : α → F} {μ : Measure α} (hu : AEStronglyMeasurable u μ) :
    (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 4) ∂μ) = eLpNorm u 4 μ ^ (4 : ℕ) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (4 : NNReal)) (by norm_num) hu
  symm
  calc
    _ = ∫⁻ x, ‖u x‖ₑ ^ (4 : ℕ) ∂μ := by
      simpa only [ENNReal.coe_ofNat,NNReal.coe_ofNat,ENNReal.rpow_ofNat] using h
    _ = _ := by
      apply lintegral_congr
      intro x
      rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

/-- The actual measured fourth power of the weighted nodal-subtracted
value on a true disc arm is controlled by the compact derivative.
The same physical frame readback is an exact input, with only its
stated bound used. The external end factor is the original one, and no
derivative of the frame or new completed norm is asserted here. -/
theorem markedPuncture_discArm_weightedValue_Hardy_fourth
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (upper : Bool) (node : ℝ) {ε δ M : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    {U : Set Point} (hU : MeasurableSet U) (hStrip : U ⊆ Floer.openStrip)
    (hCore : ∀ p ∈ U, ‖sideCoordinate upper node p‖ < 1 / 8)
    (hArm : ∀ p ∈ U, radialRadius ε (sideCoordinate upper node p) ^ 2 ≤ ε)
    {f : ℂ → V} (hf : ContDiff ℝ 1 f)
    (A : Point → V →L[ℝ] E) (hA : ∀ p ∈ U, ‖A p‖ ≤ M)
    (ξ : Point → E)
    (hReadback : ∀ p ∈ U, ξ p = A p (f (discCoordinate upper node ε p) - f 1)) :
    let w (p : Point) := markedPunctureNeckWeight ε (sideCoordinate upper node p)
    let e (p : Point) := Real.exp (δ * |p.1|)
    let μD := (volume : Measure ℂ).restrict (closedBall (0 : ℂ) 1)
    let B := 4 * M * Real.exp (δ * (|node| + 1 / 8))
    (∫⁻ p in U, ENNReal.ofReal (‖(w p * e p) • ξ p‖ ^ 4) ∂faceConformalMeasure upper node ε) ≤
      ENNReal.ofReal B ^ (4 : ℕ) *
        (4 * (2 * eLpNorm (fun y ↦ ‖fderiv ℝ f y‖) 4 μD) ^ (4 : ℕ)) := by
  let w (p : Point) := markedPunctureNeckWeight ε (sideCoordinate upper node p)
  let e (p : Point) := Real.exp (δ * |p.1|)
  let a := faceSourceFactor upper node ε
  let d := discCoordinate upper node ε
  let dil (p : Point) := ‖fderiv ℝ d p (1,0)‖
  let S := closedBall (0 : ℂ) 1
  let μD := (volume : Measure ℂ).restrict S
  let μ := faceConformalMeasure upper node ε
  let C := Real.exp (δ * (|node| + 1 / 8))
  let B := 4 * M * C
  let F (y : ℂ) := f y - f 1
  let q (y : ℂ) := ‖F y‖ / ‖y - 1‖
  let g (y : ℂ) := ENNReal.ofReal (q y ^ 4)
  let df (y : ℂ) := ‖fderiv ℝ f y‖
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hB : 0 ≤ B := by positivity
  have hW (p : Point) : 0 ≤ w p := Real.sqrt_nonneg _
  have hE (p : Point) : 0 ≤ e p := (Real.exp_pos _).le
  have hq (y : ℂ) : 0 ≤ q y := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hClosed : U ⊆ Floer.closedStrip := hStrip.trans openStrip_subset_closedStrip
  have hF : ContDiff ℝ 1 F := hf.sub contDiff_const
  have hDF (y : ℂ) : fderiv ℝ F y = fderiv ℝ f y :=
    (((hf.differentiable one_ne_zero y).hasFDerivAt).sub_const (f 1)).fderiv
  have hS : MeasurableSet S := isClosed_closedBall.measurableSet
  have h1S : (1 : ℂ) ∈ S := by simp [S]
  have hQLp : eLpNorm q 4 μD ≤ 2 * eLpNorm df 4 μD := by
    simpa only [q,df,μD,hDF] using
      JainFirst.CornerCap.eLpNorm_cornerRadial_div_le hS (convex_closedBall (0 : ℂ) 1)
        h1S hF (show F 1 = 0 from sub_self _)
  have hDenom : Measurable (fun y : ℂ ↦ ‖y - 1‖) := by fun_prop
  have hNum : Measurable q := hF.continuous.norm.measurable.div hDenom
  have hQMeas : AEStronglyMeasurable q μD := hNum.aestronglyMeasurable
  have hQ₄ : (∫⁻ y, g y ∂μD) ≤ (2 * eLpNorm df 4 μD) ^ (4 : ℕ) := by
    have hEq : (∫⁻ y, g y ∂μD) = eLpNorm q 4 μD ^ (4 : ℕ) := by
      rw [← markedPuncture_fourth_lintegral_eq_eLpNorm hQMeas]
      apply lintegral_congr
      intro y
      change ENNReal.ofReal (q y ^ 4) = ENNReal.ofReal (‖q y‖ ^ 4)
      rw [Real.norm_of_nonneg (hq y)]
    rw [hEq]
    exact ENNReal.pow_le_pow_left hQLp
  have hImg : d '' U ⊆ S := by
    rintro y ⟨p,hp,rfl⟩
    exact mem_closedBall_zero_iff.mpr
      (discCoordinate_norm_le_one upper node hε (hClosed hp))
  have hImg₄ : (∫⁻ y in d '' U, g y) ≤ (2 * eLpNorm df 4 μD) ^ (4 : ℕ) :=
    (lintegral_mono_set hImg).trans hQ₄
  have hPoint (p : Point) (hp : p ∈ U) :
      ‖(w p * e p) • ξ p‖ ≤ B * ((w p * a p * dil p) * q (d p)) := by
    obtain ⟨hDist0,hDist⟩ := markedPuncture_discArm_distance_le_sourceDilation
      upper node hε hε₁ (hClosed hp) (hCore p hp) (hArm p hp)
    have hSub : ‖F (d p)‖ = q (d p) * ‖d p - 1‖ := by
      dsimp only [q]
      rw [div_mul_cancel₀ _ hDist0.ne']
    have heC : e p ≤ C := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hδ
      have hAbs := abs_add_le (p.1 - node) node
      rw [sub_add_cancel] at hAbs
      linarith [abs_longitudinal_le_norm_sideCoordinate upper node p,(hCore p hp).le]
    have hξ : ‖ξ p‖ ≤ M * ‖F (d p)‖ := by
      rw [hReadback p hp]
      exact ((A p).le_opNorm (F (d p))).trans
        (mul_le_mul_of_nonneg_right (hA p hp) (norm_nonneg _))
    calc
      _ = (w p * e p) * ‖ξ p‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hW p) (hE p))]
      _ ≤ (w p * C) * (M * ‖F (d p)‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left heC (hW p)) hξ
          (norm_nonneg _) (mul_nonneg (hW p) hC)
      _ = (w p * C * M * q (d p)) * ‖d p - 1‖ := by rw [hSub]; ring
      _ ≤ (w p * C * M * q (d p)) * (4 * (a p * dil p)) :=
        mul_le_mul_of_nonneg_left hDist
          (mul_nonneg (mul_nonneg (mul_nonneg (hW p) hC) hM) (hq (d p)))
      _ = _ := by ring
  have hBtop : ENNReal.ofReal B ^ (4 : ℕ) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hTransfer :
      (∫⁻ p in U, ENNReal.ofReal (‖(w p * e p) • ξ p‖ ^ 4) ∂μ) ≤
        ENNReal.ofReal B ^ (4 : ℕ) *
          ∫⁻ p in U, ENNReal.ofReal ((w p * a p * dil p) ^ 4) * g (d p) ∂μ := by
    rw [← lintegral_const_mul' _ _ hBtop]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := μ) hU] with p hp
    have h₀ := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hPoint p hp) 4)
    refine h₀.trans_eq ?_
    have hh : 0 ≤ w p * a p * dil p := mul_nonneg
      (mul_nonneg (hW p) (faceSourceFactor_pos upper node hε p).le) (norm_nonneg _)
    rw [show (B * ((w p * a p * dil p) * q (d p))) ^ 4 =
      B ^ 4 * ((w p * a p * dil p) ^ 4 * q (d p) ^ 4) by ring,
      ENNReal.ofReal_mul (pow_nonneg hB 4),
      ENNReal.ofReal_mul (pow_nonneg hh 4), ENNReal.ofReal_pow hB]
  have hMeasure : (∫⁻ p in U, ENNReal.ofReal ((w p * a p * dil p) ^ 4) * g (d p) ∂μ) ≤
      4 * (∫⁻ y in d '' U, g y) :=
    (markedPuncture_discArm_measuredLp_fourth upper node hε hε₁ hU hStrip hCore hArm g).2
  exact hTransfer.trans (mul_le_mul_right
    (hMeasure.trans (mul_le_mul_right hImg₄ 4)) _)

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_discArm_distance_le_sourceDilation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_discArm_distance_le_sourceDilation

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_discArm_weightedValue_Hardy_fourth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_discArm_weightedValue_Hardy_fourth
