module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedStripArmMeasure
public import JainFirst.CornerRadialHardy
public import Mathlib.Analysis.Complex.Convex

/-! A fourth-power marked Hardy bound on the original strip arm. It
uses the literal oriented coordinate of the attaching boundary, the
original source measure and a supplied genuine bounded frame readback.
The trace-compatible subtraction itself is proved in WeightedLocalTrace. -/

@[expose] public noncomputable section

open Complex Function MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Point" => (ℝ × ℝ)

/-- The signed strip reference mark is zero and its actual compact
neighborhood is the closed half-ball at that mark. Its straight edge
is the actual attaching edge; no reflection or full-disc derivative is
charged. -/
def markedPunctureStripReference : Set ℂ :=
  closedBall (0 : ℂ) (1 / 8) ∩ upperHalfPlane

/-- The distance to the strip arm's actual attaching node is controlled
by the original jet's conformal factor. This inequality also holds at
the physical node itself; no artificial puncture is needed. -/
theorem markedPuncture_stripArm_distance_le_sourceFactor
    (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) {p : Point}
    (hCore : ‖sideCoordinate upper node p‖ < 1 / 8)
    (hRadius : radialRadius ε (sideCoordinate upper node p) ≤ 1) :
    ‖sideCoordinate upper node p‖ ≤ 2 * faceSourceFactor upper node ε p := by
  let ζ := sideCoordinate upper node p
  let ρ := radialRadius ε ζ
  have hρ : 0 < ρ := radialRadius_pos hε ζ
  have hρ₁ : ρ ≤ 1 := hRadius
  have hdist : ‖ζ‖ ≤ ρ := by
    apply (sq_le_sq₀ (norm_nonneg _) hρ.le).1
    change ‖ζ‖ ^ 2 ≤ radialRadius ε ζ ^ 2
    rw [radialRadius_sq]
    nlinarith [sq_nonneg ε]
  have ha : faceSourceFactor upper node ε p = ρ / (1 + ρ) :=
    scaleFactor_core hε hCore.le
  rw [ha,← mul_div_assoc]
  exact hdist.trans ((le_div_iff₀ (show 0 < 1 + ρ by linarith)).2
    (by nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hρ₁)]))

/-- The actual original measured weighted value on the strip arm is
controlled by the Cartesian reference derivative on its genuine signed
half-ball. No derivative bound on the frame, or choice of a new
completed space, enters this value-slot estimate. -/
theorem markedPuncture_stripArm_weightedValue_Hardy_fourth
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (upper : Bool) (node : ℝ) {ε δ M : ℝ} (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    {U : Set Point} (hU : MeasurableSet U) (hStrip : U ⊆ Floer.openStrip)
    (hCore : ∀ p ∈ U, ‖sideCoordinate upper node p‖ < 1 / 8)
    (hArm : ∀ p ∈ U, ε ≤ radialRadius ε (sideCoordinate upper node p) ^ 2)
    (hRadius : ∀ p ∈ U, radialRadius ε (sideCoordinate upper node p) ≤ 1)
    {f : ℂ → V} (hf : ContDiff ℝ 1 f)
    (A : Point → V →L[ℝ] E) (hA : ∀ p ∈ U, ‖A p‖ ≤ M)
    (ξ : Point → E)
    (hReadback : ∀ p ∈ U, ξ p = A p (f (sideCoordinate upper node p) - f 0)) :
    let w (p : Point) := markedPunctureNeckWeight ε (sideCoordinate upper node p)
    let e (p : Point) := Real.exp (δ * |p.1|)
    let μS := (volume : Measure ℂ).restrict markedPunctureStripReference
    let B := 2 * M * Real.exp (δ * (|node| + 1 / 8))
    (∫⁻ p in U, ENNReal.ofReal (‖(w p * e p) • ξ p‖ ^ 4) ∂faceConformalMeasure upper node ε) ≤
      ENNReal.ofReal B ^ (4 : ℕ) *
        (2 * eLpNorm (fun y ↦ ‖fderiv ℝ f y‖) 4 μS) ^ (4 : ℕ) := by
  let ζ := sideCoordinate upper node
  let w (p : Point) := markedPunctureNeckWeight ε (ζ p)
  let e (p : Point) := Real.exp (δ * |p.1|)
  let a := faceSourceFactor upper node ε
  let S := markedPunctureStripReference
  let μS := (volume : Measure ℂ).restrict S
  let μ := faceConformalMeasure upper node ε
  let C := Real.exp (δ * (|node| + 1 / 8))
  let B := 2 * M * C
  let F (y : ℂ) := f y - f 0
  let q (y : ℂ) := ‖F y‖ / ‖y‖
  let g (y : ℂ) := ENNReal.ofReal (q y ^ 4)
  let df (y : ℂ) := ‖fderiv ℝ f y‖
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hB : 0 ≤ B := by positivity
  have hW (p : Point) : 0 ≤ w p := Real.sqrt_nonneg _
  have hE (p : Point) : 0 ≤ e p := (Real.exp_pos _).le
  have hq (y : ℂ) : 0 ≤ q y := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hF : ContDiff ℝ 1 F := hf.sub contDiff_const
  have hDF (y : ℂ) : fderiv ℝ F y = fderiv ℝ f y :=
    (((hf.differentiable one_ne_zero y).hasFDerivAt).sub_const (f 0)).fderiv
  have hHalf : IsClosed (upperHalfPlane : Set ℂ) :=
    (isClosed_Ici (a := (0 : ℝ))).preimage Complex.continuous_im
  have hS : MeasurableSet S := isClosed_closedBall.measurableSet.inter hHalf.measurableSet
  have hConv : Convex ℝ S := (convex_closedBall (0 : ℂ) (1 / 8)).inter
    (convex_halfSpace_im_ge 0)
  have h0S : (0 : ℂ) ∈ S := by simp [S,markedPunctureStripReference,upperHalfPlane]
  have hQLp : eLpNorm q 4 μS ≤ 2 * eLpNorm df 4 μS := by
    simpa only [q,df,μS,sub_zero,hDF] using
      JainFirst.CornerCap.eLpNorm_cornerRadial_div_le hS hConv h0S hF
        (show F 0 = 0 from sub_self _)
  have hDenom : Measurable (fun y : ℂ ↦ ‖y‖) := continuous_norm.measurable
  have hNum : Measurable q := hF.continuous.norm.measurable.div hDenom
  have hQMeas : AEStronglyMeasurable q μS := hNum.aestronglyMeasurable
  have hQ₄ : (∫⁻ y, g y ∂μS) ≤ (2 * eLpNorm df 4 μS) ^ (4 : ℕ) := by
    have hEq : eLpNorm q 4 μS ^ (4 : ℕ) = ∫⁻ y, g y ∂μS := by
      calc
        _ = ∫⁻ y, ‖q y‖ₑ ^ (4 : ℕ) ∂μS := by
          simpa only [ENNReal.coe_ofNat,NNReal.coe_ofNat,ENNReal.rpow_ofNat] using
            (eLpNorm_nnreal_pow_eq_lintegral (p := (4 : NNReal)) (by norm_num) hQMeas)
        _ = _ := by
          apply lintegral_congr
          intro y
          change ‖q y‖ₑ ^ (4 : ℕ) = ENNReal.ofReal (q y ^ 4)
          rw [← ofReal_norm,Real.norm_of_nonneg (hq y),ENNReal.ofReal_pow (hq y)]
    rw [← hEq]
    exact ENNReal.pow_le_pow_left hQLp
  have hImg : ζ '' U ⊆ S := by
    rintro y ⟨p,hp,rfl⟩
    exact ⟨mem_closedBall_zero_iff.mpr (hCore p hp).le,
      sideCoordinate_mem_halfPlane upper node (openStrip_subset_closedStrip (hStrip hp))⟩
  have hImg₄ : (∫⁻ y in ζ '' U, g y) ≤ (2 * eLpNorm df 4 μS) ^ (4 : ℕ) :=
    (lintegral_mono_set hImg).trans hQ₄
  have hPoint (p : Point) (hp : p ∈ U) :
      ‖(w p * e p) • ξ p‖ ≤ B * ((w p * a p) * q (ζ p)) := by
    have hDist := markedPuncture_stripArm_distance_le_sourceFactor
      upper node hε (hCore p hp) (hRadius p hp)
    have hSub : ‖F (ζ p)‖ = q (ζ p) * ‖ζ p‖ := by
      dsimp only [q]
      by_cases hz : ζ p = 0
      · rw [hz]
        simp [F]
      · exact (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)).symm
    have heC : e p ≤ C := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hδ
      have hAbs := abs_add_le (p.1 - node) node
      rw [sub_add_cancel] at hAbs
      linarith [abs_longitudinal_le_norm_sideCoordinate upper node p,(hCore p hp).le]
    have hξ : ‖ξ p‖ ≤ M * ‖F (ζ p)‖ := by
      rw [hReadback p hp]
      exact ((A p).le_opNorm (F (ζ p))).trans
        (mul_le_mul_of_nonneg_right (hA p hp) (norm_nonneg _))
    calc
      _ = (w p * e p) * ‖ξ p‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hW p) (hE p))]
      _ ≤ (w p * C) * (M * ‖F (ζ p)‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left heC (hW p)) hξ
          (norm_nonneg _) (mul_nonneg (hW p) hC)
      _ = (w p * C * M * q (ζ p)) * ‖ζ p‖ := by rw [hSub]; ring
      _ ≤ (w p * C * M * q (ζ p)) * (2 * a p) :=
        mul_le_mul_of_nonneg_left hDist
          (mul_nonneg (mul_nonneg (mul_nonneg (hW p) hC) hM) (hq (ζ p)))
      _ = _ := by ring
  have hBtop : ENNReal.ofReal B ^ (4 : ℕ) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hTransfer :
      (∫⁻ p in U, ENNReal.ofReal (‖(w p * e p) • ξ p‖ ^ 4) ∂μ) ≤
        ENNReal.ofReal B ^ (4 : ℕ) *
          ∫⁻ p in U, ENNReal.ofReal ((w p * a p) ^ 4) * g (ζ p) ∂μ := by
    rw [← lintegral_const_mul' _ _ hBtop]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := μ) hU] with p hp
    have h₀ := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hPoint p hp) 4)
    refine h₀.trans_eq ?_
    have hh : 0 ≤ w p * a p := mul_nonneg (hW p) (faceSourceFactor_pos upper node hε p).le
    rw [show (B * ((w p * a p) * q (ζ p))) ^ 4 =
      B ^ 4 * ((w p * a p) ^ 4 * q (ζ p) ^ 4) by ring,
      ENNReal.ofReal_mul (pow_nonneg hB 4),
      ENNReal.ofReal_mul (pow_nonneg hh 4),ENNReal.ofReal_pow hB]
  have hMeasure : (∫⁻ p in U, ENNReal.ofReal ((w p * a p) ^ 4) * g (ζ p) ∂μ) ≤
      ∫⁻ y in ζ '' U, g y :=
    (markedPuncture_stripArm_measuredLp_fourth upper node hε hU hStrip hCore hArm hRadius g).2
  exact hTransfer.trans (mul_le_mul_right (hMeasure.trans hImg₄) _)

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_stripArm_distance_le_sourceFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_stripArm_distance_le_sourceFactor

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_stripArm_weightedValue_Hardy_fourth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_stripArm_weightedValue_Hardy_fourth
