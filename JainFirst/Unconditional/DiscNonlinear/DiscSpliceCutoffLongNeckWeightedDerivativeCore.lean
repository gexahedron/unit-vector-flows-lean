module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedJets
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedDerivativeDilation

/-! First-jet bound on a genuine held-scale signed arm. The main jet
and the moving-frame derivative are kept separate. The Hardy input
is on the reference tail itself and does not require an inverse bound
for the actual physical frame. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Point" => (ℝ × ℝ)

private theorem fourth_sum_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  calc
    _ ≤ (x + y) ^ 4 + (x - y) ^ 2 * (7*x^2 + 10*x*y + 7*y^2) :=
      le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
        (by nlinarith [sq_nonneg x,sq_nonneg y,mul_nonneg hx hy]))
    _ = _ := by ring

private theorem markedPunctureNeckWeight_measurable
    (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Measurable (fun p : Point ↦ markedPunctureNeckWeight ε (sideCoordinate upper node p)) := by
  let ρ (p : Point) := radialRadius ε (sideCoordinate upper node p)
  have hρc : Continuous ρ :=
    (contDiff_radialRadius hε).continuous.comp (sideCoordinate_contDiff upper node).continuous
  have hr : Measurable ρ := hρc.measurable
  change Measurable (fun p : Point ↦ Real.sqrt (ρ p / (ρ p ^ 2 + ε)))
  exact Real.continuous_sqrt.measurable.comp (hr.div ((hr.pow_const 2).add_const ε))

/-- Physical weighted first derivative in a fixed physical direction.
The local readback is a germ in the literal closed strip, not just a
pointwise equality on a measurable test set. `hFrameDeriv` is precisely
the scaled derivative of the actual moving frame. The envelope inputs
are supplied by the exact arm transport and reference-tail Hardy
estimate in the concrete strip/disc callers. -/
theorem markedPuncture_weightedDir_fourth_of_signed_transport
    {V : Type*} {E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (upper : Bool) (node : ℝ) {ε δ M K : ℝ} (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    {U : Set Point} (hU : MeasurableSet U) (hStrip : U ⊆ Floer.openStrip)
    (hCore : ∀ p ∈ U, ‖sideCoordinate upper node p‖ < 1 / 8)
    (dir : Point) (ψ : Point → ℂ) (dil : Point → ℝ) (hψm : Measurable ψ)
    (hψ : ∀ p ∈ U, DifferentiableAt ℝ ψ p)
    (hDil : ∀ p ∈ U, ‖fderiv ℝ ψ p dir‖ ≤ dil p)
    {f : ℂ → V} (hf : ContDiff ℝ 1 f) (n : V)
    (A : Point → V →L[ℝ] E) (DA : Point → Point →L[ℝ] (V →L[ℝ] E))
    (hA : ∀ p ∈ U, HasFDerivWithinAt A (DA p) Floer.closedStrip p)
    (hFrame : ∀ p ∈ U, ‖A p‖ ≤ M)
    (hFrameDeriv : ∀ p ∈ U, faceSourceFactor upper node ε p * ‖DA p dir‖ ≤ K)
    (ξ : Point → E)
    (hRead : ∀ p ∈ U, ξ =ᶠ[𝓝[Floer.closedStrip] p] markedPunctureFramedTail A f ψ n)
    {Bmain Bvalue : ℝ≥0∞}
    (hMeasure :
      (∫⁻ p in U, ENNReal.ofReal
        ((markedPunctureNeckWeight ε (sideCoordinate upper node p) *
          faceSourceFactor upper node ε p * dil p)^4) *
        ENNReal.ofReal (‖fderiv ℝ f (ψ p)‖^4) ∂faceConformalMeasure upper node ε) ≤ Bmain)
    (hHardy :
      (∫⁻ p in U, ENNReal.ofReal
        (‖(markedPunctureNeckWeight ε (sideCoordinate upper node p) *
          Real.exp (δ * |p.1|)) • (f (ψ p) - n)‖^4) ∂faceConformalMeasure upper node ε) ≤ Bvalue) :
    let C := Real.exp (δ * (|node| + 1/8))
    (∫⁻ p in U, ENNReal.ofReal
      (‖(markedPunctureNeckWeight ε (sideCoordinate upper node p) *
        (faceSourceFactor upper node ε p * Real.exp (δ * |p.1|))) •
        fderivWithin ℝ ξ Floer.closedStrip p dir‖^4) ∂faceConformalMeasure upper node ε) ≤
      8 * (ENNReal.ofReal (M*C)^ (4 : ℕ) * Bmain + ENNReal.ofReal K ^ (4 : ℕ) * Bvalue) := by
  let w (p : Point) := markedPunctureNeckWeight ε (sideCoordinate upper node p)
  let a := faceSourceFactor upper node ε
  let e (p : Point) := Real.exp (δ * |p.1|)
  let C := Real.exp (δ * (|node| + 1/8))
  let μ := (faceConformalMeasure upper node ε).restrict U
  let v (p : Point) := f (ψ p) - n
  let dF (p : Point) := fderiv ℝ f (ψ p)
  let P (p : Point) := ENNReal.ofReal ((w p*a p*dil p)^4) * ENNReal.ofReal (‖dF p‖^4)
  let T (p : Point) := ENNReal.ofReal ((w p * e p * ‖v p‖)^4)
  let X (p : Point) := M*C*(w p*a p*dil p)*‖dF p‖
  let Y (p : Point) := K*(w p*e p*‖v p‖)
  let J (p : Point) := ‖(w p*(a p*e p)) • fderivWithin ℝ ξ Floer.closedStrip p dir‖
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hw (p : Point) : 0 ≤ w p := Real.sqrt_nonneg _
  have ha (p : Point) : 0 ≤ a p := (faceSourceFactor_pos upper node hε p).le
  have he (p : Point) : 0 ≤ e p := (Real.exp_pos _).le
  have heC (p : Point) (hp : p ∈ U) : e p ≤ C := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hδ
    have hAbs := abs_add_le (p.1-node) node
    rw [sub_add_cancel] at hAbs
    linarith [abs_longitudinal_le_norm_sideCoordinate upper node p,(hCore p hp).le]
  have hPoint (p : Point) (hp : p ∈ U) : J p ≤ X p + Y p := by
    have hpS := openStrip_subset_closedStrip (hStrip hp)
    let Tp := (dF p).comp (fderiv ℝ ψ p)
    have hv : HasFDerivWithinAt v Tp Floer.closedStrip p :=
      ((((hf.differentiable one_ne_zero (ψ p)).hasFDerivAt).comp p
        ((hψ p hp).hasFDerivAt)).sub_const n).hasFDerivWithinAt
    have hj : HasFDerivWithinAt (markedPunctureFramedTail A f ψ n)
        ((A p).comp Tp + (DA p).flip (v p)) Floer.closedStrip p :=
      (hA p hp).clm_apply hv
    have hj' := hj.congr_of_eventuallyEq (hRead p hp) ((hRead p hp).eq_of_nhdsWithin hpS)
    have hJ := hj'.fderivWithin (uniqueDiffOn_closedStrip p hpS)
    have hMain : ‖A p (dF p (fderiv ℝ ψ p dir))‖ ≤ M*(‖dF p‖*dil p) :=
      ((A p).le_opNorm _).trans
        (mul_le_mul (hFrame p hp)
          (((dF p).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hDil p hp) (norm_nonneg _)))
          (norm_nonneg _) hM)
    have hTail : a p * ‖DA p dir (v p)‖ ≤ K * ‖v p‖ := by
      calc
        _ ≤ a p*(‖DA p dir‖ * ‖v p‖) :=
          mul_le_mul_of_nonneg_left ((DA p dir).le_opNorm _) (ha p)
        _ = (a p * ‖DA p dir‖) * ‖v p‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hFrameDeriv p hp) (norm_nonneg _)
    have hMain' : w p*(a p*e p)*‖A p (dF p (fderiv ℝ ψ p dir))‖ ≤ X p := by
      calc
        _ ≤ w p*(a p*C)*(M*(‖dF p‖*dil p)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (heC p hp) (ha p)) (hw p)) hMain
            (norm_nonneg _) (mul_nonneg (hw p) (mul_nonneg (ha p) hC))
        _ = _ := by dsimp only [X]; ring
    have hTail' : w p*(a p*e p)*‖DA p dir (v p)‖ ≤ Y p := by
      calc
        _ = (w p*e p)*(a p*‖DA p dir (v p)‖) := by ring
        _ ≤ (w p*e p)*(K*‖v p‖) := mul_le_mul_of_nonneg_left hTail (mul_nonneg (hw p) (he p))
        _ = _ := by dsimp only [Y]; ring
    change ‖(w p*(a p*e p)) • fderivWithin ℝ ξ Floer.closedStrip p dir‖ ≤ _
    rw [hJ]
    simp only [add_apply,ContinuousLinearMap.comp_apply,Tp,
      ContinuousLinearMap.flip_apply,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hw p) (mul_nonneg (ha p) (he p)))]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _)
      (mul_nonneg (hw p) (mul_nonneg (ha p) (he p)))).trans
        (by rw [mul_add]; exact add_le_add hMain' hTail')
  have hTm : Measurable T := by
    have hNorm : Continuous (fun z : ℂ ↦ ‖f z - n‖) := (hf.continuous.sub continuous_const).norm
    have hW := markedPunctureNeckWeight_measurable upper node hε
    have hE : Measurable e := (Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)).measurable
    have h : Measurable (fun p : Point ↦ (w p * e p * ‖v p‖)^4) :=
      ((hW.mul hE).mul (hNorm.measurable.comp hψm)).pow_const 4
    exact h.ennreal_ofReal
  have hT : (∫⁻ p, T p ∂μ) ≤ Bvalue := by
    apply le_trans (b := ∫⁻ p, ENNReal.ofReal (‖(w p * e p) • v p‖ ^ 4) ∂μ) _ hHardy
    refine le_of_eq (lintegral_congr fun p ↦ ?_)
    change ENNReal.ofReal ((w p*e p*‖v p‖)^4) = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hw p) (he p))]
  have hP : (∫⁻ p, P p ∂μ) ≤ Bmain := hMeasure
  let B := ENNReal.ofReal (M*C) ^ (4 : ℕ)
  let D := ENNReal.ofReal K ^ (4 : ℕ)
  have hBtop : B ≠ (∞ : ℝ≥0∞) := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hDtop : D ≠ (∞ : ℝ≥0∞) := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hX (p : Point) (hp : p ∈ U) : ENNReal.ofReal (X p ^ 4) = B * P p := by
    have hℓ := mul_nonneg (mul_nonneg (hw p) (ha p)) ((norm_nonneg _).trans (hDil p hp))
    change ENNReal.ofReal ((M*C*(w p*a p*dil p)*‖dF p‖)^4) = _
    rw [show (M*C*(w p*a p*dil p)*‖dF p‖)^4 =
      (M*C)^4 * ((w p*a p*dil p)^4 * ‖dF p‖^4) by ring,
      ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hM hC) 4),
      ENNReal.ofReal_mul (pow_nonneg hℓ 4),ENNReal.ofReal_pow (mul_nonneg hM hC)]
  have hY (p : Point) : ENNReal.ofReal (Y p ^ 4) = D * T p := by
    change ENNReal.ofReal ((K*(w p*e p*‖v p‖))^4) = _
    rw [mul_pow,ENNReal.ofReal_mul (pow_nonneg hK 4),ENNReal.ofReal_pow hK]
  have hJT : (∫⁻ p, ENNReal.ofReal (J p ^ 4) ∂μ) ≤
      ∫⁻ p, 8 * (B * P p + D * T p) ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := faceConformalMeasure upper node ε) hU] with p hp
    have hDilNonneg : 0 ≤ dil p := (norm_nonneg _).trans (hDil p hp)
    have hX₀ : 0 ≤ X p := mul_nonneg
      (mul_nonneg (mul_nonneg hM hC) (mul_nonneg (mul_nonneg (hw p) (ha p)) hDilNonneg))
      (norm_nonneg _)
    have hY₀ : 0 ≤ Y p := mul_nonneg hK
      (mul_nonneg (mul_nonneg (hw p) (he p)) (norm_nonneg _))
    apply (ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) (hPoint p hp) 4).trans
      (fourth_sum_nonneg hX₀ hY₀))).trans_eq
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
      ENNReal.ofReal_add (pow_nonneg hX₀ 4) (pow_nonneg hY₀ 4),hX p hp,hY p]
    norm_num
  have hTm' : Measurable (fun p : Point ↦ D*T p) := measurable_const.mul hTm
  calc
    (∫⁻ p, ENNReal.ofReal (J p ^ 4) ∂μ) ≤ ∫⁻ p, 8 * (B * P p + D * T p) ∂μ := hJT
    _ = 8 * (B * (∫⁻ p, P p ∂μ) + D * (∫⁻ p, T p ∂μ)) := by
      rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_right _ hTm',
        lintegral_const_mul' _ _ hBtop,lintegral_const_mul' _ _ hDtop]
    _ ≤ _ := mul_le_mul_right (add_le_add (mul_le_mul_right hP B) (mul_le_mul_right hT D)) 8

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_weightedDir_fourth_of_signed_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_weightedDir_fourth_of_signed_transport
