module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckMarkedLogAnnulusDensity
import TauCeti.MeasureTheory.Function.LpSeminorm.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ENNReal Interval

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.MarkedRegularizedBand

open JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff
open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ


private theorem discNeckLogRadius_sq_centered (R t : ℝ) :
    discNeckLogRadius R t ^ 2 =
      Real.exp (-3 * R) * Real.exp (2 * (R * (t - 1 / 2))) := by
  unfold discNeckLogRadius
  rw [pow_two, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring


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

/-- Endpoints are logarithms of the positive *physical* radii after removing ε². -/
def cutClockEdge (ε b : ℝ) : ℝ := Real.log ((b^2-ε^2)/ε) / 2

def cutBandMinus (R : ℝ) : ℝ :=
  -cutClockEdge (Real.exp (-3*R)) (Real.exp (-2*R))

def cutBandPlus (R : ℝ) : ℝ :=
  cutClockEdge (Real.exp (-3*R)) (Real.exp (-R))

private theorem edge_exp {ε b : ℝ} (hε : 0 < ε) (hb : ε < b) :
    Real.exp (2 * cutClockEdge ε b) = (b^2-ε^2)/ε := by
  have hp : 0 < (b^2-ε^2)/ε :=
    div_pos (sub_pos.mpr ((sq_lt_sq₀ hε.le (hε.trans hb).le).2 hb)) hε
  rw [cutClockEdge, show 2 * (Real.log ((b^2-ε^2)/ε) / 2) =
      Real.log ((b^2-ε^2)/ε) by ring, Real.exp_log hp]

/-- Pullback equivalence for the actual regularized-radius band, not the
smaller old physical annulus. Valid for either side, all θ, and all R>0. -/
theorem mem_canonical_cut_band_iff (side : Bool) (node : ℝ) {R : ℝ} (hR : 0 < R)
    (x θ : ℝ) :
    let ε := Real.exp (-3*R)
    let p := discNeckLogPolar side node R (1/2+x/R,θ)
    let ρ := radialRadius ε (sideCoordinate side node p)
    (Real.exp (-2*R) ≤ ρ ∧ ρ ≤ Real.exp (-R)) ↔
      x ∈ Icc (-cutBandMinus R) (cutBandPlus R) := by
  let ε := Real.exp (-3*R)
  let a := Real.exp (-2*R)
  let b := Real.exp (-R)
  let q : Point := (1/2+x/R,θ)
  let ζ := sideCoordinate side node (discNeckLogPolar side node R q)
  let ρ := radialRadius ε ζ
  change (a ≤ ρ ∧ ρ ≤ b) ↔ -(-cutClockEdge ε a) ≤ x ∧ x ≤ cutClockEdge ε b
  rw [neg_neg]
  have hε : 0 < ε := Real.exp_pos _
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hea : ε < a := Real.exp_lt_exp.mpr (by linarith)
  have heb : ε < b := Real.exp_lt_exp.mpr (by linarith)
  have hρ : 0 ≤ ρ := (radialRadius_pos hε ζ).le
  have hx : R*(q.1-1/2) = x := by dsimp [q]; field_simp [hR.ne']; ring
  have hs : ρ^2 = ε^2 + ε * Real.exp (2*x) := by
    change (radialRadius ε ζ)^2 = _
    rw [radialRadius_sq, show ‖ζ‖ = discNeckLogRadius R q.1
      from discNeckLogPolar_sideCoordinate_norm _ _ _ _, discNeckLogRadius_sq_centered, hx]
  have hLow : a ≤ ρ ↔ cutClockEdge ε a ≤ x := calc
    a ≤ ρ ↔ a^2 ≤ ρ^2 := (sq_le_sq₀ ha.le hρ).symm
    _ ↔ Real.exp (2*cutClockEdge ε a) ≤ Real.exp (2*x) := by
      rw [hs,edge_exp hε hea,div_le_iff₀ hε]
      constructor <;> intro k <;> nlinarith only [k]
    _ ↔ cutClockEdge ε a ≤ x := by
      rw [Real.exp_le_exp]; constructor <;> intro k <;> linarith
  have hHigh : ρ ≤ b ↔ x ≤ cutClockEdge ε b := calc
    ρ ≤ b ↔ ρ^2 ≤ b^2 := (sq_le_sq₀ hρ hb.le).symm
    _ ↔ Real.exp (2*x) ≤ Real.exp (2*cutClockEdge ε b) := by
      rw [hs,edge_exp hε heb,le_div_iff₀ hε]
      constructor <;> intro k <;> nlinarith only [k]
    _ ↔ x ≤ cutClockEdge ε b := by
      rw [Real.exp_le_exp]; constructor <;> intro k <;> linarith
  exact and_congr hLow hHigh

/-- At R≥log 32 the balanced physical radius sqrt ε is strictly inside
the actual cutoff band (so both oriented halves have nonnegative length). -/
theorem cutBand_halves_nonneg {R : ℝ} (hR : Real.log 32 ≤ R) :
    0 ≤ cutBandMinus R ∧ 0 ≤ cutBandPlus R := by
  have hR₀ : 0 < R := (Real.log_pos (by norm_num : (1:ℝ) < 32)).trans_le hR
  let t := Real.exp (-R)
  let ε := Real.exp (-3*R)
  have ht : 0 < t := Real.exp_pos _
  have htSmall : t ≤ 1/2 := calc
    t ≤ Real.exp (-Real.log 32) := Real.exp_le_exp.mpr (neg_le_neg hR)
    _ = (1:ℝ)/32 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<32),one_div]
    _ ≤ 1/2 := by norm_num
  have hε : ε = t^3 := by
    change Real.exp (-3*R) = Real.exp (-R)^3
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  let p := discNeckLogPolar false 0 R ((1/2:ℝ),0)
  let ζ := sideCoordinate false 0 p
  let ρ := radialRadius ε ζ
  have hp : 0 ≤ ρ := (radialRadius_pos (Real.exp_pos _) ζ).le
  have hs : ρ^2 = ε^2 + ε := by
    change (radialRadius ε ζ)^2 = _
    rw [radialRadius_sq, show ‖ζ‖ = discNeckLogRadius R (1/2)
      from discNeckLogPolar_sideCoordinate_norm _ _ _ _,discNeckLogRadius_sq_centered]
    simp [ε]
  have hl : Real.exp (-2*R) ≤ ρ := by
    apply (sq_le_sq₀ (Real.exp_pos _).le hp).1
    rw [hs]
    have h : Real.exp (-2*R)^2 ≤ ε := by
      change Real.exp (-2*R)^2 ≤ Real.exp (-3*R)
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      norm_num; linarith
    linarith [sq_nonneg ε]
  have hh : ρ ≤ Real.exp (-R) := by
    apply (sq_le_sq₀ hp ht.le).1
    rw [hs, hε]
    have ht1 : t ≤ 1 := by linarith
    have hsmall : t^3 ≤ 1 := by
      nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1),
        mul_nonneg ht.le (sub_nonneg.mpr ht1), ht1]
    have h33 : (t^3)^2 ≤ t^3 := by nlinarith only [mul_nonneg (by positivity : 0 ≤ t^3) (sub_nonneg.mpr hsmall)]
    have h32 : 2*t^3 ≤ t^2 := by nlinarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-2*t by linarith)]
    linarith
  have hmem := (mem_canonical_cut_band_iff false 0 hR₀ 0 0).1 (by simpa [p,ζ,ρ,ε] using And.intro hl hh)
  change -cutBandMinus R ≤ 0 ∧ 0 ≤ cutBandPlus R at hmem
  exact ⟨neg_nonpos.mp hmem.1,hmem.2⟩

/-- Actual positive-scale density equality and fixed comparison on the entire
regularized O/D band, not just its intersection with the old physical log rectangle. -/
theorem density_eq_and_bounds_regularized (upper : Bool) (node : ℝ)
    {R : ℝ} (hR : 0 < R) (hHead : Real.exp (-R) < 1 / 8) {q : Point}
    (hband : let ε := Real.exp (-3*R)
             let p := discNeckLogPolar upper node R q
             let ρ := radialRadius ε (sideCoordinate upper node p)
             Real.exp (-2*R) ≤ ρ ∧ ρ ≤ Real.exp (-R)) :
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
  have hhi : ρ ≤ Real.exp (-R) := hband.2
  have hρ₂ : ρ^2 = ε^2 + r^2 := by
    change (radialRadius ε ζ)^2 = _; rw [radialRadius_sq,hζ]
  have hrρ : r ≤ ρ := by
    apply (sq_le_sq₀ hr.le hρ.le).1
    rw [hρ₂]
    exact le_add_of_nonneg_left (sq_nonneg ε)
  have hr₈ : r ≤ (1 : ℝ)/8 := (hrρ.trans hhi).trans hHead.le
  have hζ₈ : ‖ζ‖ ≤ (1 : ℝ)/8 := hζ.trans_le hr₈
  have hρ₁ : ρ ≤ 1 := (hhi.trans hHead.le).trans (by norm_num)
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

/-- Oriented integration from the balanced radius controls *only* the
mean minus its value there. The input g is the oriented derivative, including
the minus sign for the inner half. The analytic origin is not the arm switch. -/
theorem eLpNorm_markedCutBand_orientedPrimitive_le (upper : Bool) (node : ℝ)
    {R θ : ℝ} (hR0 : Real.log 32 ≤ R) (outward : Bool)
    (g : ℝ → ℝ)
    (hg : IntegrableOn g (Icc 0 (if outward then cutBandPlus R else cutBandMinus R))) :
    let T := if outward then cutBandPlus R else cutBandMinus R
    let σ : ℝ := if outward then 1 else -1
    let μ := (volume : Measure ℝ).restrict (Icc 0 T)
    let D (x : ℝ) := markedLogAnnulusDensity upper node R (1/2+σ*x/R,θ)
    let ν := μ.withDensity fun x ↦ ENNReal.ofReal (D x)
    eLpNorm (fun x ↦ ∫ t in Icc 0 x, g t) 4 ν ≤
      (2 * ENNReal.ofReal (Real.sqrt 6)) * eLpNorm g 4 ν := by
  let T := if outward then cutBandPlus R else cutBandMinus R
  let σ : ℝ := if outward then 1 else -1
  have hR : 0 < R := (Real.log_pos (by norm_num : (1:ℝ)<32)).trans_le hR0
  have hHead : Real.exp (-R) < 1/8 := calc
    Real.exp (-R) ≤ Real.exp (-Real.log 32) := Real.exp_le_exp.mpr (neg_le_neg hR0)
    _ = (1:ℝ)/32 := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<32),one_div]
    _ < 1/8 := by norm_num
  have hPM := cutBand_halves_nonneg hR0
  have hσ : σ = 1 ∨ σ = -1 := by cases outward <;> simp [σ]
  let ε := Real.exp (-3 * R)
  let μ := (volume : Measure ℝ).restrict (Icc 0 T)
  let D (x : ℝ) := markedLogAnnulusDensity upper node R (1/2 + σ*x/R,θ)
  let ν := μ.withDensity fun x ↦ ENNReal.ofReal (D x)
  let V (x : ℝ) := ENNReal.ofReal (Real.exp (-2 * x))
  let c : ℝ≥0∞ := ENNReal.ofReal (ε⁻¹ / 9)
  let ν₀ := μ.withDensity V
  let νL := c • ν₀
  let f (x : ℝ) := ∫ t in Icc 0 x, g t
  let h := g
  have hε : 0 < ε := Real.exp_pos _
  have hParam (x : ℝ) (hx : x ∈ Icc 0 T) :
      σ*x ∈ Icc (-cutBandMinus R) (cutBandPlus R) := by
    rcases hx with ⟨hl,hu⟩
    cases outward
    · have hEnd : x ≤ cutBandMinus R := by simpa [T] using hu
      change -cutBandMinus R ≤ (-1:ℝ)*x ∧ (-1:ℝ)*x ≤ cutBandPlus R
      constructor <;> linarith [hPM.2]
    · have hEnd : x ≤ cutBandPlus R := by simpa [T] using hu
      change -cutBandMinus R ≤ (1:ℝ)*x ∧ (1:ℝ)*x ≤ cutBandPlus R
      constructor <;> linarith [hPM.1]
  have hX (x : ℝ) (hx : x ∈ Icc 0 T) :
      |R * ((1/2 + σ*x/R) - 1/2)| = x := by
    have he : R * ((1/2 + σ*x/R) - 1/2) = σ*x := by
      field_simp [hR.ne']; ring
    rw [he]
    rcases hσ with hpos | hneg
    · rw [hpos, one_mul, abs_of_nonneg hx.1]
    · rw [hneg, neg_one_mul, abs_neg, abs_of_nonneg hx.1]
  have hBound (x : ℝ) (hx : x ∈ Icc 0 T) :
      ε⁻¹ * Real.exp (-2 * x) / 9 ≤ D x ∧ D x ≤ 4 * (ε⁻¹ * Real.exp (-2 * x)) := by
    have hh := (density_eq_and_bounds_regularized upper node hR hHead
      (q := (1/2+σ*x/R,θ)) ((mem_canonical_cut_band_iff upper node hR (σ*x) θ).2 (hParam x hx))).2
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
  have hf : ContinuousOn f (Icc 0 T) :=
    intervalIntegral.continuousOn_primitive_Icc hg
  have hHardy := eLpNorm_halfNeck_anchoredPrimitive_le g hg
  change eLpNorm (fun x ↦ Real.exp (-(1/2:ℝ)*x) • f x) 4 μ ≤
    2 * eLpNorm (fun x ↦ Real.exp (-(1/2:ℝ)*x) • h x) 4 μ at hHardy
  rw [markedLogExpModelLp μ f (hf.aestronglyMeasurable measurableSet_Icc),
    markedLogExpModelLp μ h hg.aestronglyMeasurable] at hHardy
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

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.MarkedRegularizedBand

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.MarkedRegularizedBand.mem_canonical_cut_band_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.MarkedRegularizedBand.mem_canonical_cut_band_iff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.MarkedRegularizedBand.cutBand_halves_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.MarkedRegularizedBand.cutBand_halves_nonneg

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.MarkedRegularizedBand.density_eq_and_bounds_regularized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.MarkedRegularizedBand.density_eq_and_bounds_regularized

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.MarkedRegularizedBand.eLpNorm_markedCutBand_orientedPrimitive_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.MarkedRegularizedBand.eLpNorm_markedCutBand_orientedPrimitive_le
