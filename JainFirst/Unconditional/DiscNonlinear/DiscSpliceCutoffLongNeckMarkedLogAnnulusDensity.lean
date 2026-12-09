module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckPhysicalPolar
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedCayley
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckMarkedHalfNeckHardy
import TauCeti.MeasureTheory.Function.LpSeminorm.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact fourth-power density of the marked norm on the original
middle log annulus, and the corresponding finite signed radial anchor
estimate. No transverse equation or angular estimate is used. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ENNReal Interval

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ

/-- Fourth-power density per unit centred logarithmic radius and angle.
In the original rectangle parameter the density is \(R\) times this. -/
def markedLogAnnulusDensity (upper : Bool) (node R : ℝ) (q : Point) : ℝ :=
  let ε := Real.exp (-3 * R)
  let p := discNeckLogPolar upper node R q
  let r := discNeckLogRadius R q.1
  let w := markedPunctureNeckWeight ε (sideCoordinate upper node p)
  let a := faceSourceFactor upper node ε p
  w ^ 4 * (r / a) ^ 2

private theorem discNeckLogRadius_sq_centered (R t : ℝ) :
    discNeckLogRadius R t ^ 2 =
      Real.exp (-3 * R) * Real.exp (2 * (R * (t - 1 / 2))) := by
  unfold discNeckLogRadius
  rw [pow_two, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The angular endpoints use the same old signed coordinate; the radial
centre at angle π/2 is the literal physical sample with coordinate i√ε. -/
theorem markedLogAnnulus_balanced_sideCoordinate (upper : Bool) (node R : ℝ) :
    sideCoordinate upper node (discNeckLogPolar upper node R (1 / 2, Real.pi / 2)) =
      (Real.sqrt (Real.exp (-3 * R)) : ℂ) * Complex.I := by
  let ε := Real.exp (-3 * R)
  have he : 0 < ε := Real.exp_pos _
  have hr₂ : discNeckLogRadius R (1 / 2) ^ 2 = ε := by
    rw [discNeckLogRadius_sq_centered R ((1 : ℝ) / 2)]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one, ε]
  have hr : discNeckLogRadius R (1 / 2) = Real.sqrt ε :=
    (sq_eq_sq₀ (discNeckLogRadius_pos _ _).le (Real.sqrt_nonneg _)).mp
      (hr₂.trans (Real.sq_sqrt he.le).symm)
  rw [discNeckLogPolar_sideCoordinate]
  change Complex.polarCoord.symm (discNeckLogRadius R (1 / 2), Real.pi / 2) = _
  rw [hr, Complex.polarCoord_symm_apply]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two,
    Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_add, ε]

/-- At the original Cartesian arm threshold \(\rho^2=\epsilon\), the
centred logarithmic radius is not zero. No identification of the two
sign halves with the Cartesian arm partition is made. -/
theorem markedLogAnnulus_arm_threshold (upper : Bool) (node : ℝ)
    {R : ℝ} (hR : 0 < R) (q : Point) :
    let ε := Real.exp (-3 * R)
    let p := discNeckLogPolar upper node R q
    let x := R * (q.1 - 1 / 2)
    radialRadius ε (sideCoordinate upper node p) ^ 2 = ε ↔
      x = Real.log (1 - ε) / 2 := by
  let ε := Real.exp (-3 * R)
  let p := discNeckLogPolar upper node R q
  let x := R * (q.1 - 1 / 2)
  have hε : 0 < ε := Real.exp_pos _
  have hε₁ : ε < 1 := Real.exp_lt_one_iff.mpr (show -3 * R < 0 by linarith)
  have hρ : radialRadius ε (sideCoordinate upper node p) ^ 2 =
      ε ^ 2 + ε * Real.exp (2 * x) := by
    rw [radialRadius_sq, discNeckLogPolar_sideCoordinate_norm _ _ _ _,
      discNeckLogRadius_sq_centered]
  change radialRadius ε (sideCoordinate upper node p) ^ 2 = ε ↔
    x = Real.log (1 - ε) / 2
  rw [hρ]
  constructor
  · intro h
    have hz : ε * (Real.exp (2 * x) - (1 - ε)) = 0 := by nlinarith only [h]
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hε.ne')
    have hl := congrArg Real.log he
    rw [Real.log_exp] at hl
    linarith only [hl]
  · intro h
    have he : Real.exp (2 * x) = 1 - ε := by
      rw [show 2 * x = Real.log (1 - ε) by linarith only [h], Real.exp_log (sub_pos.mpr hε₁)]
    rw [he]
    ring

/-- With \(M=\max(r^2,\epsilon)\), the rational fourth-power density is
between \(1/9\) and \(4\) times \(r^2/M^2\). The precise regularized
denominator \((r^2+\epsilon+\epsilon^2)^2\) is retained. -/
private theorem markedLogAnnulus_scalarDensity_bounds
    {ε r ρ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    let M := max (r ^ 2) ε
    let B := r ^ 2 / M ^ 2
    let D := r ^ 2 * (1 + ρ) ^ 2 / (r ^ 2 + ε + ε ^ 2) ^ 2
    B / 9 ≤ D ∧ D ≤ 4 * B := by
  let d := r ^ 2 + ε + ε ^ 2
  let M := max (r ^ 2) ε
  have hMε : ε ≤ M := le_max_right _ _
  have hMr : r ^ 2 ≤ M := le_max_left _ _
  have hM : 0 < M := hε.trans_le hMε
  have hε₂ : ε ^ 2 ≤ ε := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hε₁ hε.le
  have hMd : M ≤ d := by
    apply max_le <;> dsimp only [d] <;> linarith [sq_nonneg r, sq_nonneg ε]
  have hd : 0 < d := hM.trans_le hMd
  have hdM : d ≤ 3 * M := by
    dsimp only [d]
    linarith only [hMr, hMε, hε₂]
  have hd₂Lo : M ^ 2 ≤ d ^ 2 := (sq_le_sq₀ hM.le hd.le).2 hMd
  have hd₂Hi : d ^ 2 ≤ 9 * M ^ 2 := calc
    _ ≤ (3 * M) ^ 2 := (sq_le_sq₀ hd.le (by linarith)).2 hdM
    _ = _ := by ring
  have hNumLo : (1 : ℝ) ≤ (1 + ρ) ^ 2 := by
    nlinarith only [hρ₀, sq_nonneg ρ]
  have hNumHi : (1 + ρ) ^ 2 ≤ 4 := calc
    _ ≤ (2 : ℝ) ^ 2 := (sq_le_sq₀ (by linarith) (by norm_num)).2 (by linarith)
    _ = _ := by norm_num
  change (r ^ 2 / M ^ 2) / 9 ≤ r ^ 2 * (1 + ρ) ^ 2 / d ^ 2 ∧
    r ^ 2 * (1 + ρ) ^ 2 / d ^ 2 ≤ 4 * (r ^ 2 / M ^ 2)
  constructor
  · calc
      (r ^ 2 / M ^ 2) / 9 = r ^ 2 / (9 * M ^ 2) := by
        rw [div_div, mul_comm (M ^ 2) 9]
      _ ≤ r ^ 2 / d ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg r) (sq_pos_of_pos hd) hd₂Hi
      _ ≤ _ := div_le_div_of_nonneg_right (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hNumLo (sq_nonneg r))
        (sq_nonneg d)
  · calc
      _ ≤ (r ^ 2 * 4) / d ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNumHi (sq_nonneg r)) (sq_nonneg d)
      _ ≤ (r ^ 2 * 4) / M ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg r) (by norm_num))
          (sq_pos_of_pos hM) hd₂Lo
      _ = _ := by ring

/-- Exact density and two-sided comparison on the original middle band.
The input is the closed rectangle only to include the true angular traces;
the physical integration uses its open interior. -/
theorem markedLogAnnulusDensity_eq_and_bounds (upper : Bool) (node : ℝ)
    {R : ℝ} (hR : 0 < R) (hHead : Real.exp (-R) < 1 / 8)
    {q : Point} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi) :
    let ε := Real.exp (-3 * R)
    let p := discNeckLogPolar upper node R q
    let x := R * (q.1 - 1 / 2)
    let r := discNeckLogRadius R q.1
    let ρ := radialRadius ε (sideCoordinate upper node p)
    let D := markedLogAnnulusDensity upper node R q
    let B := ε⁻¹ * Real.exp (-2 * |x|)
    D = r ^ 2 * (1 + ρ) ^ 2 / (r ^ 2 + ε + ε ^ 2) ^ 2 ∧
      B / 9 ≤ D ∧ D ≤ 4 * B := by
  let ε := Real.exp (-3 * R)
  let p := discNeckLogPolar upper node R q
  let ζ := sideCoordinate upper node p
  let ρ := radialRadius ε ζ
  let r := discNeckLogRadius R q.1
  let x := R * (q.1 - 1 / 2)
  let w := markedPunctureNeckWeight ε ζ
  let a := faceSourceFactor upper node ε p
  let D := markedLogAnnulusDensity upper node R q
  let B := ε⁻¹ * Real.exp (-2 * |x|)
  let d := r ^ 2 + ε + ε ^ 2
  let M := max (r ^ 2) ε
  have hε : 0 < ε := Real.exp_pos _
  have hε₁ : ε ≤ 1 := (Real.exp_lt_one_iff.mpr (show -3 * R < 0 by linarith)).le
  have hρ : 0 < ρ := radialRadius_pos hε ζ
  have hOne : 0 < 1 + ρ := by positivity
  have hr : 0 < r := discNeckLogRadius_pos _ _
  have hζ : ‖ζ‖ = r := discNeckLogPolar_sideCoordinate_norm _ _ _ _
  have hRr := discNeckLogRadius_window hR hq.1
  have hεr : ε ≤ r :=
    (Real.exp_le_exp.mpr (show -3 * R ≤ -2 * R by linarith)).trans hRr.1
  have hr₈ : r ≤ (1 : ℝ) / 8 := hRr.2.trans hHead.le
  have hζ₈ : ‖ζ‖ ≤ (1 : ℝ) / 8 := hζ.trans_le hr₈
  have hρ₂ : ρ ^ 2 = ε ^ 2 + r ^ 2 := by
    change radialRadius ε ζ ^ 2 = _
    rw [radialRadius_sq, hζ]
  have hρ₁ : ρ ≤ 1 := by
    apply (sq_le_sq₀ hρ.le zero_le_one).1
    rw [hρ₂]
    have hεs := (sq_le_sq₀ hε.le (by norm_num : (0 : ℝ) ≤ 1 / 8)).2 (hεr.trans hr₈)
    have hrs := (sq_le_sq₀ hr.le (by norm_num : (0 : ℝ) ≤ 1 / 8)).2 hr₈
    nlinarith only [hεs, hrs]
  have hA : a = ρ / (1 + ρ) := scaleFactor_core hε hζ₈
  have hW : w ^ 2 = ρ / (ρ ^ 2 + ε) :=
    Real.sq_sqrt (div_nonneg hρ.le (by positivity))
  have hd : 0 < d := by dsimp only [d]; positivity
  have hDρ : ρ ^ 2 + ε = d := by rw [hρ₂]; dsimp only [d]; ring
  have hExact : D = r ^ 2 * (1 + ρ) ^ 2 / d ^ 2 := by
    change w ^ 4 * (r / a) ^ 2 = _
    calc
      _ = (w ^ 2) ^ 2 * (r / a) ^ 2 := by ring
      _ = _ := by
        rw [hW, hA, hDρ]
        field_simp [hd.ne', hρ.ne', hOne.ne']
  have hSq : r ^ 2 = ε * Real.exp (2 * x) := discNeckLogRadius_sq_centered _ _
  have hB : B = r ^ 2 / M ^ 2 := by
    change ε⁻¹ * Real.exp (-2 * |x|) = _
    rcases le_or_gt 0 x with hx | hx
    · have he : 1 ≤ Real.exp (2 * x) := by
        simpa only [Real.exp_zero] using
          Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 2 * x by linarith)
      have hM : M = r ^ 2 := max_eq_left (by
        rw [hSq]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he hε.le)
      rw [abs_of_nonneg hx, show -2 * x = -(2 * x) by ring, Real.exp_neg, hM, hSq]
      field_simp [hε.ne', (Real.exp_pos (2 * x)).ne']
    · have he : Real.exp (2 * x) ≤ 1 :=
        (Real.exp_lt_one_iff.mpr (show 2 * x < 0 by linarith)).le
      have hM : M = ε := max_eq_right (by
        rw [hSq]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he hε.le)
      rw [abs_of_neg hx, show -2 * -x = 2 * x by ring, hM, hSq]
      field_simp [hε.ne']
  have hScalar := markedLogAnnulus_scalarDensity_bounds (ε := ε) (r := r)
    (ρ := ρ) hε hε₁ hρ.le hρ₁
  change (r ^ 2 / M ^ 2) / 9 ≤ r ^ 2 * (1 + ρ) ^ 2 / d ^ 2 ∧
    r ^ 2 * (1 + ρ) ^ 2 / d ^ 2 ≤ 4 * (r ^ 2 / M ^ 2) at hScalar
  change D = r ^ 2 * (1 + ρ) ^ 2 / d ^ 2 ∧ B / 9 ≤ D ∧ D ≤ 4 * B
  exact ⟨hExact, by simpa only [hB, hExact] using hScalar⟩

/-- Exact original conformal integral after inserting the marked fourth
power, before the affine change of the longitudinal rectangle variable. -/
theorem integral_markedLogAnnulusDensity_original (upper : Bool) (node : ℝ)
    {R : ℝ} (hR : 0 < R) (f : Point → ℝ) :
    let ε := Real.exp (-3 * R)
    let p := discNeckLogPolar upper node R
    (∫ z in p '' discNeckLogRectangle,
        markedPunctureNeckWeight ε (sideCoordinate upper node z) ^ 4 * f z
          ∂faceConformalMeasure upper node ε) =
      ∫ q in discNeckLogRectangle, (R * markedLogAnnulusDensity upper node R q) * f (p q) := by
  let ε := Real.exp (-3 * R)
  let p := discNeckLogPolar upper node R
  change (∫ z in p '' discNeckLogRectangle,
        markedPunctureNeckWeight ε (sideCoordinate upper node z) ^ 4 * f z
          ∂faceConformalMeasure upper node ε) = _
  rw [discNeckLogPolar_conformal_change upper node (Real.exp_pos _) hR]
  apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
  intro q _
  change (R * (discNeckLogRadius R q.1 / faceSourceFactor upper node ε (p q)) ^ 2) *
      (markedPunctureNeckWeight ε (sideCoordinate upper node (p q)) ^ 4 * f (p q)) = _
  unfold markedLogAnnulusDensity
  ring

/-- Exact cancellation of the Jacobian factor R on each angular slice
when x=R(t−1/2). No endpoint is shifted in this readback. -/
theorem integral_markedLogAnnulus_centered_slice (upper : Bool) (node : ℝ)
    {R : ℝ} (hR : 0 < R) (θ : ℝ) (f : Point → ℝ) :
    (∫ t in (0 : ℝ)..1, (R * markedLogAnnulusDensity upper node R (t, θ)) * f (t, θ)) =
      ∫ x in (-R/2)..(R/2),
        markedLogAnnulusDensity upper node R (x/R + 1/2, θ) * f (x/R + 1/2, θ) := by
  let a (t : ℝ) := markedLogAnnulusDensity upper node R (t, θ) * f (t, θ)
  have h₀ : (-R / 2) / R + 1 / 2 = 0 := by field_simp [hR.ne']; ring
  have h₁ : (R / 2) / R + 1 / 2 = 1 := by field_simp [hR.ne']; ring
  have h := intervalIntegral.integral_comp_div_add (a := -R/2) (b := R/2) a hR.ne' (1/2)
  rw [h₀, h₁] at h
  calc
    _ = ∫ t in (0 : ℝ)..1, R • a t := by simp only [a, smul_eq_mul, mul_assoc]
    _ = R • ∫ t in (0 : ℝ)..1, a t := intervalIntegral.integral_smul R a
    _ = _ := h.symm

private theorem markedLogExpModelLp (μ : Measure ℝ) (f : ℝ → ℝ)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x ↦ Real.exp (-(1/2 : ℝ) * x) • f x) 4 μ =
      eLpNorm f 4 (μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-2 * x))) := by
  let a (x : ℝ) := Real.exp (-(1/2 : ℝ) * x)
  have ha : Continuous a := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  change eLpNorm (a • f) 4 μ = _
  rw [eLpNorm_smul_eq_eLpNorm_withDensity ha.aestronglyMeasurable hf (by norm_num)]
  congr 1
  congr 1
  funext x
  have hax : 0 ≤ a x := Real.exp_nonneg _
  rw [Real.eNorm_eq_ofReal hax, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat,
    ← ENNReal.ofReal_pow hax]
  dsimp only [a]
  rw [← Real.exp_nat_mul _ 4]
  exact congrArg (fun t : ℝ ↦ ENNReal.ofReal (Real.exp t))
    (show (↑(4 : ℕ) : ℝ) * (-(1/2 : ℝ) * x) = -2 * x by norm_num; ring)

private theorem markedLogThirtySixRoot :
    (36 : ℝ≥0∞) ^ ((1 / (4 : ℝ≥0∞)).toReal) = ENNReal.ofReal (Real.sqrt 6) := by
  have h₄ : (ENNReal.ofReal (Real.sqrt 6)) ^ (4 : ℝ) = 36 := by
    rw [ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    have h : Real.sqrt (6 : ℝ) ^ 4 = 36 := calc
      _ = (Real.sqrt (6 : ℝ) ^ 2) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
    rw [h]
    norm_num
  rw [← h₄, ← ENNReal.rpow_mul]
  have he : (4 : ℝ) * (1 / (4 : ℝ≥0∞)).toReal = 1 := by
    norm_num [one_div, ENNReal.toReal_inv]
  rw [he, ENNReal.rpow_one]

/-- Apply the proved primitive estimate to the exact original weighted
signed radial half, at every fixed angle. The mean is supplied as its real
profile, with its own value at zero subtracted. This does not control that
anchor value or derive the mean equation from an unreflected physical state. -/
theorem eLpNorm_markedLogAnnulus_signedAnchor_le (upper : Bool) (node : ℝ)
    {R T θ σ : ℝ} (hR : 0 < R) (hHead : Real.exp (-R) < 1 / 8)
    (hT : 0 ≤ T) (hTR : T ≤ R/2) (hθ : θ ∈ Icc (0 : ℝ) Real.pi)
    (hσ : σ = 1 ∨ σ = -1) (m g : ℝ → ℝ)
    (hm : ContinuousOn m (Icc (-T) T)) (hg : ContinuousOn g (Icc (-T) T))
    (hd : ∀ x ∈ Ioo (-T) T, HasDerivAt m (g x) x) :
    let μ := (volume : Measure ℝ).restrict (Icc 0 T)
    let D (x : ℝ) := markedLogAnnulusDensity upper node R (1/2 + σ*x/R,θ)
    let ν := μ.withDensity fun x ↦ ENNReal.ofReal (D x)
    eLpNorm (fun x ↦ m (σ*x) - m 0) 4 ν ≤
      (2 * ENNReal.ofReal (Real.sqrt 6)) * eLpNorm (fun x ↦ g (σ*x)) 4 ν := by
  let ε := Real.exp (-3 * R)
  let μ := (volume : Measure ℝ).restrict (Icc 0 T)
  let D (x : ℝ) := markedLogAnnulusDensity upper node R (1/2 + σ*x/R,θ)
  let ν := μ.withDensity fun x ↦ ENNReal.ofReal (D x)
  let V (x : ℝ) := ENNReal.ofReal (Real.exp (-2 * x))
  let c : ℝ≥0∞ := ENNReal.ofReal (ε⁻¹ / 9)
  let ν₀ := μ.withDensity V
  let νL := c • ν₀
  let f (x : ℝ) := m (σ*x) - m 0
  let h (x : ℝ) := g (σ*x)
  have hε : 0 < ε := Real.exp_pos _
  have hParam (x : ℝ) (hx : x ∈ Icc 0 T) :
      (1/2 + σ*x/R,θ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi := by
    have hxR : x ≤ R/2 := hx.2.trans hTR
    have hDiv : x/R ≤ (1 : ℝ)/2 := (div_le_iff₀ hR).2 (by linarith)
    have hNon : 0 ≤ x/R := div_nonneg hx.1 hR.le
    refine ⟨?_, hθ⟩
    change 0 ≤ 1/2 + σ*x/R ∧ 1/2 + σ*x/R ≤ 1
    rcases hσ with rfl | rfl
    · simp only [one_mul]; constructor <;> linarith
    · simp only [neg_one_mul, neg_div]; constructor <;> linarith
  have hX (x : ℝ) (hx : x ∈ Icc 0 T) :
      |R * ((1/2 + σ*x/R) - 1/2)| = x := by
    have he : R * ((1/2 + σ*x/R) - 1/2) = σ*x := by
      field_simp [hR.ne']; ring
    rw [he]
    rcases hσ with rfl | rfl
    · rw [one_mul, abs_of_nonneg hx.1]
    · rw [neg_one_mul, abs_neg, abs_of_nonneg hx.1]
  have hBound (x : ℝ) (hx : x ∈ Icc 0 T) :
      ε⁻¹ * Real.exp (-2 * x) / 9 ≤ D x ∧ D x ≤ 4 * (ε⁻¹ * Real.exp (-2 * x)) := by
    have hh := (markedLogAnnulusDensity_eq_and_bounds upper node hR hHead (hParam x hx)).2
    change ε⁻¹ * Real.exp (-2 * |R * ((1/2 + σ*x/R) - 1/2)|) / 9 ≤ D x ∧
      D x ≤ 4 * (ε⁻¹ * Real.exp (-2 * |R * ((1/2 + σ*x/R) - 1/2)|)) at hh
    simpa only [hX x hx] using hh
  have hV : Measurable V :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.ennreal_ofReal
  have hWith : νL = μ.withDensity (c • V) := (withDensity_smul c hV).symm
  have hCoeff (x : ℝ) : c * V x = ENNReal.ofReal (ε⁻¹ * Real.exp (-2*x) / 9) := by
    change ENNReal.ofReal (ε⁻¹ / 9) * ENNReal.ofReal (Real.exp (-2*x)) = _
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ ε⁻¹ / 9)]
    congr 1
    ring
  have hLower : νL ≤ ν := by
    rw [hWith]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc]
      with x (hx : x ∈ Icc 0 T)
    change c * V x ≤ ENNReal.ofReal (D x)
    rw [hCoeff x]
    exact ENNReal.ofReal_le_ofReal (hBound x hx).1
  have hV' : Measurable (c • V) := measurable_const.mul hV
  have hUpper : ν ≤ (36 : ℝ≥0∞) • νL := by
    rw [hWith, ← withDensity_smul 36 hV']
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc]
      with x (hx : x ∈ Icc 0 T)
    change ENNReal.ofReal (D x) ≤ (36 : ℝ≥0∞) * (c * V x)
    rw [hCoeff x, show (36 : ℝ≥0∞) = ENNReal.ofReal 36 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 36)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 4 * (ε⁻¹ * Real.exp (-2*x)) := (hBound x hx).2
      _ = _ := by ring
  have hc : Continuous (fun x : ℝ ↦ σ*x) := continuous_const.mul continuous_id
  have hMap : MapsTo (fun x : ℝ ↦ σ*x) (Icc 0 T) (Icc (-T) T) := by
    intro x hx
    rcases hx with ⟨hx₀,hxT⟩
    change -T ≤ σ*x ∧ σ*x ≤ T
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hf : ContinuousOn f (Icc 0 T) :=
    (hm.comp hc.continuousOn hMap).sub continuousOn_const
  have hh : ContinuousOn h (Icc 0 T) := hg.comp hc.continuousOn hMap
  have hHardy := eLpNorm_halfNeck_signedAnchor_le hT m g hm hg hd hσ
  change eLpNorm (fun x ↦ Real.exp (-(1/2 : ℝ) * x) • f x) 4 μ ≤
    2 * eLpNorm (fun x ↦ Real.exp (-(1/2 : ℝ) * x) • h x) 4 μ at hHardy
  rw [markedLogExpModelLp μ f (hf.aestronglyMeasurable measurableSet_Icc),
    markedLogExpModelLp μ h (hh.aestronglyMeasurable measurableSet_Icc)] at hHardy
  have hScale (a : ℝ≥0∞) (ρ : Measure ℝ) (u : ℝ → ℝ) :
      eLpNorm u 4 (a • ρ) = a ^ ((1 / (4 : ℝ≥0∞)).toReal) * eLpNorm u 4 ρ := by
    simpa only [smul_eq_mul] using
      (eLpNorm_smul_measure_of_ne_zero_of_ne_top
        (μ := ρ) (f := u) (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num) a)
  have hHardyL : eLpNorm f 4 νL ≤ 2 * eLpNorm h 4 νL := by
    change eLpNorm f 4 (c • ν₀) ≤ 2 * eLpNorm h 4 (c • ν₀)
    rw [hScale,hScale]
    calc
      _ ≤ c ^ ((1 / (4 : ℝ≥0∞)).toReal) * (2 * eLpNorm h 4 ν₀) :=
        mul_le_mul_right hHardy _
      _ = _ := by ac_rfl
  change eLpNorm f 4 ν ≤ (2 * ENNReal.ofReal (Real.sqrt 6)) * eLpNorm h 4 ν
  calc
    _ ≤ eLpNorm f 4 ((36 : ℝ≥0∞) • νL) := eLpNorm_mono_measure f hUpper
    _ = ENNReal.ofReal (Real.sqrt 6) * eLpNorm f 4 νL := by rw [hScale, markedLogThirtySixRoot]
    _ ≤ ENNReal.ofReal (Real.sqrt 6) * (2 * eLpNorm h 4 νL) := mul_le_mul_right hHardyL _
    _ = (2 * ENNReal.ofReal (Real.sqrt 6)) * eLpNorm h 4 νL := by ac_rfl
    _ ≤ _ := mul_le_mul_right (eLpNorm_mono_measure h hLower) _

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedLogAnnulus_balanced_sideCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedLogAnnulus_balanced_sideCoordinate

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedLogAnnulus_arm_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedLogAnnulus_arm_threshold

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedLogAnnulusDensity_eq_and_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedLogAnnulusDensity_eq_and_bounds

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.integral_markedLogAnnulusDensity_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.integral_markedLogAnnulusDensity_original

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.integral_markedLogAnnulus_centered_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.integral_markedLogAnnulus_centered_slice

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.eLpNorm_markedLogAnnulus_signedAnchor_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.eLpNorm_markedLogAnnulus_signedAnchor_le
