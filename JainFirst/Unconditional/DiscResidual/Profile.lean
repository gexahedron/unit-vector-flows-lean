module

public import JainFirst.Unconditional.DiscResidual.Coordinate
public import JainFirst.NativeInterface.V2.StripSpaces
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Tactic

/-!
# The residual profile of the disc insertion and its weighted `L⁴` norm

Action `face-pregluing--disc-residual`, Agent A, plane analysis.

`profile ε ζ := if ‖ζ‖ < 1/4 then ε im ζ / (re ζ² + (im ζ + ε)²) + ε else 0` is the pointwise profile of the
residual of the disc preglue in the side coordinate `ζ = sideCoordinate upper node z`. Over the open strip

* `lintegral_profile_pow_four_le`: `∫⁻ profile⁴ ≤ K ε²` with the absolute constant `K = 8π² + 4`
  (`(ε y/(x²+(y+ε)²))⁴ ≤ [ε²/(x²+ε²)]·[ε²/(y²+ε²)]` and the Cauchy integral `∫ ε²/(x²+ε²) = πε`);
* `lintegral_pow_four_le_of_le_weighted_profile`: any function bounded a.e. by `B exp(δ|z.1|) profile` has
  fourth-power integral at most `(B exp(δ(|node|+1/4)))⁴ K ε²` (the profile vanishes for `|z.1 - node| ≥ 1/4`);
* `exists_stripLp_of_le_weighted_profile`: an a.e.-strongly measurable `f` with
  `‖f z‖ ≤ B exp(δ|z.1|) profile` a.e. is an element of `StripLp 4` of norm at most
  `B K' exp(δ(|node|+1/4)) √ε`, `K' = K^{1/4}`;
* `lintegral_weighted_pow_four_le_of_le_profile`: the `lintegral` form for a real function bounded by `B profile`.

All bounds hold for every side, every node and `0 < ε ≤ 1`, with constants fixed in advance.
-/

@[expose] public noncomputable section

open Complex Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace JainFirst.Unconditional.DiscResidual

open JainFirst.NativeDiscFacePreglue JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ## The profile -/

/-- The residual profile at scale `ε` in the side coordinate `ζ`. -/
def profile (ε : ℝ) (ζ : ℂ) : ℝ :=
  if ‖ζ‖ < 1 / 4 then ε * ζ.im / (ζ.re ^ 2 + (ζ.im + ε) ^ 2) + ε else 0

theorem profile_of_lt {ε : ℝ} {ζ : ℂ} (h : ‖ζ‖ < 1 / 4) :
    profile ε ζ = ε * ζ.im / (ζ.re ^ 2 + (ζ.im + ε) ^ 2) + ε := by
  unfold profile
  split_ifs with h'
  · rfl
  · exact absurd h h'

theorem profile_of_le {ε : ℝ} {ζ : ℂ} (h : 1 / 4 ≤ ‖ζ‖) : profile ε ζ = 0 := by
  unfold profile
  split_ifs with h'
  · exact absurd h' (not_lt.mpr h)
  · rfl

theorem profile_core_term_nonneg {ε : ℝ} (hε : 0 ≤ ε) {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    0 ≤ ε * ζ.im / (ζ.re ^ 2 + (ζ.im + ε) ^ 2) := by
  positivity

theorem profile_nonneg {ε : ℝ} (hε : 0 ≤ ε) {ζ : ℂ} (hζ : 0 ≤ ζ.im) : 0 ≤ profile ε ζ := by
  unfold profile
  split_ifs
  · have := profile_core_term_nonneg hε hζ
    linarith
  · exact le_rfl

/-- On the support the profile dominates the scale. -/
theorem le_profile_of_lt {ε : ℝ} (hε : 0 ≤ ε) {ζ : ℂ} (hζ : 0 ≤ ζ.im) (h : ‖ζ‖ < 1 / 4) :
    ε ≤ profile ε ζ := by
  rw [profile_of_lt h]
  linarith [profile_core_term_nonneg hε hζ]

/-- On the support the profile dominates the core term. -/
theorem core_le_profile_of_lt {ε : ℝ} (hε : 0 ≤ ε) {ζ : ℂ} (h : ‖ζ‖ < 1 / 4) :
    ε * ζ.im / (ζ.re ^ 2 + (ζ.im + ε) ^ 2) ≤ profile ε ζ := by
  rw [profile_of_lt h]
  linarith

theorem profile_sideCoordinate_nonneg (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip) :
    0 ≤ profile ε (sideCoordinate upper node z) :=
  profile_nonneg hε (sideCoordinate_im_nonneg upper node hz)

theorem profile_sideCoordinate_eq_zero_of_far (upper : Bool) (node ε : ℝ) {z : ℝ × ℝ}
    (hfar : 1 / 4 ≤ |z.1 - node|) : profile ε (sideCoordinate upper node z) = 0 :=
  profile_of_le (hfar.trans (abs_longitudinal_le_norm_sideCoordinate upper node z))

theorem measurable_profile (ε : ℝ) : Measurable (profile ε) := by
  unfold profile
  refine Measurable.ite (measurableSet_lt measurable_norm measurable_const) ?_ measurable_const
  exact ((Complex.measurable_im.const_mul ε).div ((Complex.measurable_re.pow_const 2).add
    ((Complex.measurable_im.add_const ε).pow_const 2))).add_const ε

theorem measurable_profile_sideCoordinate (upper : Bool) (node ε : ℝ) :
    Measurable fun z : ℝ × ℝ => profile ε (sideCoordinate upper node z) :=
  (measurable_profile ε).comp (sideCoordinate_contDiff upper node).continuous.measurable

/-! ## The pointwise product bound -/

/-- `(εy/(x²+(y+ε)²) + ε)⁴ ≤ 8 [ε²/(x²+ε²)][ε²/(y²+ε²)] + 8 ε⁴` for `y ≥ 0`, `ε > 0`. -/
theorem profile_core_pow_four_le {x y ε : ℝ} (hy : 0 ≤ y) (hε : 0 < ε) :
    (ε * y / (x ^ 2 + (y + ε) ^ 2) + ε) ^ 4 ≤
      8 * ((ε ^ 2 / (x ^ 2 + ε ^ 2)) * (ε ^ 2 / (y ^ 2 + ε ^ 2))) + 8 * ε ^ 4 := by
  set Dn := x ^ 2 + (y + ε) ^ 2 with hDn
  have hDpos : 0 < Dn := by positivity
  set a := ε * y / Dn with ha
  have ha0 : 0 ≤ a := by positivity
  have hsum : (a + ε) ^ 4 ≤ 8 * (a ^ 4 + ε ^ 4) := by
    nlinarith [mul_nonneg (sq_nonneg (a - ε))
      (by nlinarith [sq_nonneg (a + ε), sq_nonneg a, sq_nonneg ε] :
        (0 : ℝ) ≤ 7 * a ^ 2 + 10 * a * ε + 7 * ε ^ 2)]
  have hyε : 0 ≤ y * ε := mul_nonneg hy hε.le
  have hy2 : y ^ 2 ≤ Dn := by nlinarith [sq_nonneg x, sq_nonneg ε]
  have hS : x ^ 2 + y ^ 2 + ε ^ 2 ≤ Dn := by nlinarith
  have hS0 : 0 ≤ x ^ 2 + y ^ 2 + ε ^ 2 := by positivity
  have hP : (x ^ 2 + ε ^ 2) * (y ^ 2 + ε ^ 2) ≤ Dn ^ 2 := by
    calc (x ^ 2 + ε ^ 2) * (y ^ 2 + ε ^ 2) ≤ (x ^ 2 + y ^ 2 + ε ^ 2) ^ 2 := by
          nlinarith [sq_nonneg (x ^ 2), sq_nonneg (y ^ 2), mul_nonneg (sq_nonneg x) (sq_nonneg y),
            mul_nonneg (sq_nonneg x) (sq_nonneg ε), mul_nonneg (sq_nonneg y) (sq_nonneg ε)]
      _ ≤ Dn ^ 2 := pow_le_pow_left₀ hS0 hS 2
  have hP0 : 0 < (x ^ 2 + ε ^ 2) * (y ^ 2 + ε ^ 2) := by positivity
  have hy4 : y ^ 4 * ((x ^ 2 + ε ^ 2) * (y ^ 2 + ε ^ 2)) ≤ Dn ^ 4 := by
    have h1 : y ^ 4 ≤ Dn ^ 2 := by
      have := pow_le_pow_left₀ (sq_nonneg y) hy2 2
      calc y ^ 4 = (y ^ 2) ^ 2 := by ring
        _ ≤ Dn ^ 2 := this
    calc y ^ 4 * ((x ^ 2 + ε ^ 2) * (y ^ 2 + ε ^ 2)) ≤ Dn ^ 2 * Dn ^ 2 :=
          mul_le_mul h1 hP hP0.le (by positivity)
      _ = Dn ^ 4 := by ring
  have ha4 : a ^ 4 ≤ (ε ^ 2 / (x ^ 2 + ε ^ 2)) * (ε ^ 2 / (y ^ 2 + ε ^ 2)) := by
    rw [div_mul_div_comm, ha, div_pow, mul_pow, div_le_div_iff₀ (by positivity) hP0]
    calc ε ^ 4 * y ^ 4 * ((x ^ 2 + ε ^ 2) * (y ^ 2 + ε ^ 2))
        = ε ^ 4 * (y ^ 4 * ((x ^ 2 + ε ^ 2) * (y ^ 2 + ε ^ 2))) := by ring
      _ ≤ ε ^ 4 * Dn ^ 4 := mul_le_mul_of_nonneg_left hy4 (by positivity)
      _ = ε ^ 2 * ε ^ 2 * Dn ^ 4 := by ring
  linarith

theorem sideCoordinate_re_sq (upper : Bool) (node : ℝ) (z : ℝ × ℝ) :
    (sideCoordinate upper node z).re ^ 2 = (z.1 - node) ^ 2 := by
  rw [sideCoordinate_re]
  cases upper
  · rfl
  · simp only [↓reduceIte, neg_sq]

theorem sideCoordinate_im_sq (upper : Bool) (node : ℝ) {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip) :
    (sideCoordinate upper node z).im ^ 2 = (z.2 - sideTime upper) ^ 2 := by
  rw [← abs_sub_sideTime_eq_im upper node hz, sq_abs]

/-- The pointwise majorant of `profile⁴` by a sum of separated products. -/
theorem ofReal_profile_pow_four_le (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip) :
    ENNReal.ofReal (profile ε (sideCoordinate upper node z)) ^ 4 ≤
      ENNReal.ofReal (8 * (ε ^ 2 / ((z.1 - node) ^ 2 + ε ^ 2))) *
          ENNReal.ofReal (ε ^ 2 / ((z.2 - sideTime upper) ^ 2 + ε ^ 2)) +
        (Ioo (node - 1 / 4) (node + 1 / 4)).indicator (fun _ => ENNReal.ofReal (8 * ε ^ 4)) z.1 := by
  set ζ := sideCoordinate upper node z with hζ
  by_cases h : ‖ζ‖ < 1 / 4
  · have hlong : |z.1 - node| < 1 / 4 :=
      (abs_longitudinal_le_norm_sideCoordinate upper node z).trans_lt h
    have hmem : z.1 ∈ Ioo (node - 1 / 4) (node + 1 / 4) := by
      rcases abs_lt.mp hlong with ⟨h1, h2⟩
      constructor <;> linarith
    rw [indicator_of_mem hmem, profile_of_lt h]
    have hy : 0 ≤ ζ.im := sideCoordinate_im_nonneg upper node hz
    have hp0 : 0 ≤ ε * ζ.im / (ζ.re ^ 2 + (ζ.im + ε) ^ 2) + ε := by
      have := profile_core_term_nonneg hε.le hy
      linarith
    have key : (ε * ζ.im / (ζ.re ^ 2 + (ζ.im + ε) ^ 2) + ε) ^ 4 ≤
        8 * (ε ^ 2 / ((z.1 - node) ^ 2 + ε ^ 2)) * (ε ^ 2 / ((z.2 - sideTime upper) ^ 2 + ε ^ 2)) +
          8 * ε ^ 4 := by
      calc (ε * ζ.im / (ζ.re ^ 2 + (ζ.im + ε) ^ 2) + ε) ^ 4
          ≤ 8 * ((ε ^ 2 / (ζ.re ^ 2 + ε ^ 2)) * (ε ^ 2 / (ζ.im ^ 2 + ε ^ 2))) + 8 * ε ^ 4 :=
            profile_core_pow_four_le hy hε
        _ = 8 * (ε ^ 2 / ((z.1 - node) ^ 2 + ε ^ 2)) *
              (ε ^ 2 / ((z.2 - sideTime upper) ^ 2 + ε ^ 2)) + 8 * ε ^ 4 := by
            rw [hζ, sideCoordinate_re_sq, sideCoordinate_im_sq upper node hz]
            ring
    have h8 : 0 ≤ 8 * (ε ^ 2 / ((z.1 - node) ^ 2 + ε ^ 2)) := by positivity
    rw [← ENNReal.ofReal_pow hp0, ← ENNReal.ofReal_mul h8,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal key
  · rw [profile_of_le (not_lt.mp h)]
    simp

/-! ## The `L⁴` integral -/

theorem measurableSet_openStrip : MeasurableSet Floer.openStrip :=
  (isOpen_Ioo.preimage continuous_snd).measurableSet

theorem volume_restrict_openStrip :
    volume.restrict Floer.openStrip = (volume : Measure ℝ).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h : Floer.openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
    ext z
    simp [Floer.openStrip]
  rw [h, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-- The Cauchy (Lorentz) integral `∫ ε²/((x-a)²+ε²) dx = πε`. -/
theorem lintegral_lorentz (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ x : ℝ, ENNReal.ofReal (ε ^ 2 / ((x - a) ^ 2 + ε ^ 2)) = ENNReal.ofReal (Real.pi * ε) := by
  obtain ⟨γ, hγε⟩ : ∃ γ : ℝ≥0, (γ : ℝ) = ε := ⟨⟨ε, hε.le⟩, rfl⟩
  have hγ : γ ≠ 0 := by
    rintro rfl
    simp only [NNReal.coe_zero] at hγε
    linarith
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hfun : (fun x : ℝ => ε ^ 2 / ((x - a) ^ 2 + ε ^ 2)) =
      fun x => (Real.pi * ε) * ProbabilityTheory.cauchyPDFReal a γ x := by
    funext x
    rw [ProbabilityTheory.cauchyPDFReal_def, hγε]
    have hd : (x - a) ^ 2 + ε ^ 2 ≠ 0 := by positivity
    field_simp
  have hint : Integrable (fun x : ℝ => ε ^ 2 / ((x - a) ^ 2 + ε ^ 2)) := by
    rw [hfun]
    exact (ProbabilityTheory.integrable_cauchyPDFReal a).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x => show (0 : ℝ) ≤ ε ^ 2 / ((x - a) ^ 2 + ε ^ 2) by positivity), hfun,
    integral_const_mul, ProbabilityTheory.integral_cauchyPDFReal_eq_one a hγ, mul_one]

/-- The absolute constant `K = 8π² + 4` of the fourth-power integral. -/
def profileL4Const : ℝ := 8 * Real.pi ^ 2 + 4

theorem profileL4Const_pos : 0 < profileL4Const := by
  unfold profileL4Const
  positivity

/-- The absolute constant `K' = K^{1/4}` of the `L⁴` norm. -/
def profileLpConst : ℝ := profileL4Const ^ ((4 : ℝ)⁻¹)

theorem profileLpConst_pos : 0 < profileLpConst :=
  Real.rpow_pos_of_pos profileL4Const_pos _

theorem profileLpConst_pow_four : profileLpConst ^ 4 = profileL4Const := by
  unfold profileLpConst
  have := Real.rpow_inv_natCast_pow profileL4Const_pos.le (n := 4) (by norm_num)
  exact_mod_cast this

/-- The fourth-power integral of the profile over the open strip is at most `K ε²`. -/
theorem lintegral_profile_pow_four_le (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫⁻ z in Floer.openStrip, ENNReal.ofReal (profile ε (sideCoordinate upper node z)) ^ 4 ≤
      ENNReal.ofReal (profileL4Const * ε ^ 2) := by
  set f : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (8 * (ε ^ 2 / ((s - node) ^ 2 + ε ^ 2))) with hfdef
  set g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (ε ^ 2 / ((t - sideTime upper) ^ 2 + ε ^ 2))
    with hgdef
  set χ : ℝ → ℝ≥0∞ :=
    (Ioo (node - 1 / 4) (node + 1 / 4)).indicator (fun _ => ENNReal.ofReal (8 * ε ^ 4)) with hχdef
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (by fun_prop)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (by fun_prop)
  have hχ : Measurable χ := measurable_const.indicator measurableSet_Ioo
  have hfint : ∫⁻ s, f s = ENNReal.ofReal 8 * ENNReal.ofReal (Real.pi * ε) := by
    have : f = fun s => ENNReal.ofReal 8 * ENNReal.ofReal (ε ^ 2 / ((s - node) ^ 2 + ε ^ 2)) := by
      funext s
      simp only [hfdef]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
    rw [this, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lorentz node hε]
  have hgint : ∫⁻ t in Ioo (0 : ℝ) 1, g t ≤ ENNReal.ofReal (Real.pi * ε) :=
    (setLIntegral_le_lintegral _ _).trans (lintegral_lorentz (sideTime upper) hε).le
  have hχint : ∫⁻ s, χ s = ENNReal.ofReal (8 * ε ^ 4) * ENNReal.ofReal (1 / 2) := by
    rw [hχdef, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo]
    congr 2
    ring
  have hone : ∫⁻ _ in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) = 1 := by
    rw [setLIntegral_const, Real.volume_Ioo]
    simp
  have hsplit : ∫⁻ z in Floer.openStrip, (f z.1 * g z.2 + χ z.1) =
      (∫⁻ s, f s) * (∫⁻ t in Ioo (0 : ℝ) 1, g t) +
        (∫⁻ s, χ s) * (∫⁻ _ in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞)) := by
    have hfg : Measurable fun z : ℝ × ℝ => f z.1 * g z.2 :=
      (hf.comp measurable_fst).mul (hg.comp measurable_snd)
    rw [lintegral_add_left hfg,
      volume_restrict_openStrip, lintegral_prod_mul hf.aemeasurable hg.aemeasurable]
    have hχ1 : (fun z : ℝ × ℝ => χ z.1) = fun z => χ z.1 * (fun _ : ℝ => (1 : ℝ≥0∞)) z.2 := by
      funext z
      simp
    rw [hχ1, lintegral_prod_mul hχ.aemeasurable aemeasurable_const]
  have hπε : 0 ≤ Real.pi * ε := by positivity
  calc ∫⁻ z in Floer.openStrip, ENNReal.ofReal (profile ε (sideCoordinate upper node z)) ^ 4
      ≤ ∫⁻ z in Floer.openStrip, (f z.1 * g z.2 + χ z.1) :=
        setLIntegral_mono' measurableSet_openStrip fun z hz =>
          ofReal_profile_pow_four_le upper node hε (openStrip_subset_closedStrip hz)
    _ = (∫⁻ s, f s) * (∫⁻ t in Ioo (0 : ℝ) 1, g t) +
          (∫⁻ s, χ s) * (∫⁻ _ in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞)) := hsplit
    _ ≤ ENNReal.ofReal 8 * ENNReal.ofReal (Real.pi * ε) * ENNReal.ofReal (Real.pi * ε) +
          ENNReal.ofReal (8 * ε ^ 4) * ENNReal.ofReal (1 / 2) := by
        rw [hfint, hχint, hone, mul_one]
        gcongr
    _ = ENNReal.ofReal (8 * (Real.pi * ε) * (Real.pi * ε) + 8 * ε ^ 4 * (1 / 2)) := by
        have h1 : ENNReal.ofReal 8 * ENNReal.ofReal (Real.pi * ε) =
            ENNReal.ofReal (8 * (Real.pi * ε)) := (ENNReal.ofReal_mul (by norm_num)).symm
        have h2 : ENNReal.ofReal (8 * (Real.pi * ε)) * ENNReal.ofReal (Real.pi * ε) =
            ENNReal.ofReal (8 * (Real.pi * ε) * (Real.pi * ε)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
        have h3 : ENNReal.ofReal (8 * ε ^ 4) * ENNReal.ofReal (1 / 2) =
            ENNReal.ofReal (8 * ε ^ 4 * (1 / 2)) := (ENNReal.ofReal_mul (by positivity)).symm
        have h4 : ENNReal.ofReal (8 * (Real.pi * ε) * (Real.pi * ε)) +
              ENNReal.ofReal (8 * ε ^ 4 * (1 / 2)) =
            ENNReal.ofReal (8 * (Real.pi * ε) * (Real.pi * ε) + 8 * ε ^ 4 * (1 / 2)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
        rw [h1, h2, h3, h4]
    _ ≤ ENNReal.ofReal (profileL4Const * ε ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        unfold profileL4Const
        have hε2 : ε ^ 4 ≤ ε ^ 2 := by
          have : ε ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg ε]
        nlinarith

/-! ## The weight and the general bounds -/

theorem ae_openStrip_of_forall {P : ℝ × ℝ → Prop} (h : ∀ z ∈ Floer.openStrip, P z) :
    ∀ᵐ z ∂(volume.restrict Floer.openStrip), P z :=
  (ae_restrict_iff' measurableSet_openStrip).2 (ae_of_all _ h)

/-- On the support of the profile the weight is at most `exp(δ(|node| + 1/4))`. -/
theorem exp_mul_profile_le (upper : Bool) (node : ℝ) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip) :
    Real.exp (δ * |z.1|) * profile ε (sideCoordinate upper node z) ≤
      Real.exp (δ * (|node| + 1 / 4)) * profile ε (sideCoordinate upper node z) := by
  by_cases h : ‖sideCoordinate upper node z‖ < 1 / 4
  · refine mul_le_mul_of_nonneg_right ?_ (profile_sideCoordinate_nonneg upper node hε hz)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hδ
    have h1 : |z.1 - node| < 1 / 4 :=
      (abs_longitudinal_le_norm_sideCoordinate upper node z).trans_lt h
    have h2 := abs_sub_abs_le_abs_sub z.1 node
    linarith
  · rw [profile_of_le (not_lt.mp h)]
    simp

/-- The main integral bound: a function bounded a.e. on the open strip by `B exp(δ|z.1|) profile` has
fourth-power integral at most `(B exp(δ(|node|+1/4)))⁴ K ε²`. -/
theorem lintegral_pow_four_le_of_le_weighted_profile (upper : Bool) (node : ℝ)
    {h : ℝ × ℝ → ℝ} {B δ ε : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hh : ∀ᵐ z ∂(volume.restrict Floer.openStrip),
      h z ≤ B * Real.exp (δ * |z.1|) * profile ε (sideCoordinate upper node z)) :
    ∫⁻ z in Floer.openStrip, ENNReal.ofReal (h z) ^ 4 ≤
      ENNReal.ofReal ((B * Real.exp (δ * (|node| + 1 / 4))) ^ 4 * profileL4Const * ε ^ 2) := by
  set W := Real.exp (δ * (|node| + 1 / 4)) with hW
  have hW0 : 0 ≤ W := (Real.exp_pos _).le
  calc ∫⁻ z in Floer.openStrip, ENNReal.ofReal (h z) ^ 4
      ≤ ∫⁻ z in Floer.openStrip,
          ENNReal.ofReal (B * W) ^ 4 * ENNReal.ofReal (profile ε (sideCoordinate upper node z)) ^ 4 := by
        apply lintegral_mono_ae
        filter_upwards [hh, Floer.openStrip_ae] with z hz hzs
        have hzc := openStrip_subset_closedStrip hzs
        have hp0 := profile_sideCoordinate_nonneg upper node hε.le hzc
        have hexp := exp_mul_profile_le upper node hδ hε.le hzc
        rw [← mul_pow, ← ENNReal.ofReal_mul (mul_nonneg hB hW0)]
        have hle : h z ≤ B * W * profile ε (sideCoordinate upper node z) := by
          calc h z ≤ B * Real.exp (δ * |z.1|) * profile ε (sideCoordinate upper node z) := hz
            _ = B * (Real.exp (δ * |z.1|) * profile ε (sideCoordinate upper node z)) := by ring
            _ ≤ B * (W * profile ε (sideCoordinate upper node z)) :=
                mul_le_mul_of_nonneg_left hexp hB
            _ = B * W * profile ε (sideCoordinate upper node z) := by ring
        gcongr
    _ = ENNReal.ofReal (B * W) ^ 4 *
          ∫⁻ z in Floer.openStrip, ENNReal.ofReal (profile ε (sideCoordinate upper node z)) ^ 4 :=
        lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal (B * W) ^ 4 * ENNReal.ofReal (profileL4Const * ε ^ 2) := by
        gcongr
        exact lintegral_profile_pow_four_le upper node hε hε1
    _ = ENNReal.ofReal ((B * W) ^ 4 * profileL4Const * ε ^ 2) := by
        rw [← ENNReal.ofReal_pow (mul_nonneg hB hW0),
          ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hB hW0) 4), mul_assoc]

/-- The weighted fourth-power integral of the profile itself. -/
theorem lintegral_weighted_profile_pow_four_le (upper : Bool) (node : ℝ) {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫⁻ z in Floer.openStrip,
        ENNReal.ofReal (Real.exp (δ * |z.1|) * profile ε (sideCoordinate upper node z)) ^ 4 ≤
      ENNReal.ofReal (Real.exp (δ * (|node| + 1 / 4)) ^ 4 * profileL4Const * ε ^ 2) := by
  have := lintegral_pow_four_le_of_le_weighted_profile upper node
    (h := fun z => Real.exp (δ * |z.1|) * profile ε (sideCoordinate upper node z)) zero_le_one hδ hε
    hε1 (ae_of_all _ fun z => by simp)
  simpa only [one_mul] using this

/-- The `lintegral` form for a real function bounded by `B profile` (no measurability needed). -/
theorem lintegral_weighted_pow_four_le_of_le_profile (upper : Bool) (node : ℝ)
    {g : ℝ × ℝ → ℝ} {B δ ε : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hg : ∀ᵐ z ∂(volume.restrict Floer.openStrip), g z ≤ B * profile ε (sideCoordinate upper node z)) :
    ∫⁻ z in Floer.openStrip, ENNReal.ofReal (Real.exp (δ * |z.1|) * g z) ^ 4 ≤
      ENNReal.ofReal ((B * Real.exp (δ * (|node| + 1 / 4))) ^ 4 * profileL4Const * ε ^ 2) := by
  refine lintegral_pow_four_le_of_le_weighted_profile upper node hB hδ hε hε1 ?_
  filter_upwards [hg] with z hz
  calc Real.exp (δ * |z.1|) * g z
      ≤ Real.exp (δ * |z.1|) * (B * profile ε (sideCoordinate upper node z)) :=
        mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
    _ = B * Real.exp (δ * |z.1|) * profile ε (sideCoordinate upper node z) := by ring

/-! ## Packaging in the strip equation space -/

/-- The `L⁴` seminorm bound. -/
theorem eLpNorm_le_of_le_weighted_profile {F : Type*} [NormedAddCommGroup F] (upper : Bool)
    (node : ℝ) {f : ℝ × ℝ → F} {B δ ε : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict Floer.openStrip))
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hbound : ∀ᵐ z ∂(volume.restrict Floer.openStrip),
      ‖f z‖ ≤ B * Real.exp (δ * |z.1|) * profile ε (sideCoordinate upper node z)) :
    eLpNorm f 4 (volume.restrict Floer.openStrip) ≤
      ENNReal.ofReal (B * profileLpConst * Real.exp (δ * (|node| + 1 / 4)) * Real.sqrt ε) := by
  set X := B * profileLpConst * Real.exp (δ * (|node| + 1 / 4)) * Real.sqrt ε with hXdef
  have hX : 0 ≤ X :=
    mul_nonneg (mul_nonneg (mul_nonneg hB profileLpConst_pos.le) (Real.exp_pos _).le)
      (Real.sqrt_nonneg _)
  have hs : Real.sqrt ε ^ 4 = ε ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hε.le]
  have hX4 : X ^ 4 = (B * Real.exp (δ * (|node| + 1 / 4))) ^ 4 * profileL4Const * ε ^ 2 := by
    rw [hXdef, mul_pow, mul_pow, mul_pow, hs, profileLpConst_pow_four, mul_pow]
    ring
  have hmain := lintegral_pow_four_le_of_le_weighted_profile upper node
    (h := fun z => ‖f z‖) hB hδ hε hε1 hbound
  rw [← hX4, ENNReal.ofReal_pow hX] at hmain
  have hint : ∫⁻ z in Floer.openStrip, ‖f z‖ₑ ^ (4 : ℝ) ≤ ENNReal.ofReal X ^ (4 : ℝ) := by
    have e : ∀ z, ‖f z‖ₑ ^ (4 : ℝ) = ENNReal.ofReal ‖f z‖ ^ 4 := fun z => by
      rw [← ofReal_norm, ENNReal.rpow_ofNat]
    simp_rw [e]
    rw [ENNReal.rpow_ofNat]
    exact hmain
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  rw [h4]
  calc (∫⁻ z in Floer.openStrip, ‖f z‖ₑ ^ (4 : ℝ)) ^ (1 / (4 : ℝ))
      ≤ (ENNReal.ofReal X ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) := ENNReal.rpow_le_rpow hint (by norm_num)
    _ = ENNReal.ofReal X := by rw [one_div, ENNReal.rpow_rpow_inv (by norm_num)]

/-- (D5, abstract form) A function bounded a.e. on the open strip by `B exp(δ|z.1|) profile` is an element
of the strip equation space `StripLp 4` with norm at most `B K' exp(δ(|node|+1/4)) √ε`. -/
theorem exists_stripLp_of_le_weighted_profile {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (upper : Bool) (node : ℝ) {f : ℝ × ℝ → F} {B δ ε : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict Floer.openStrip))
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hbound : ∀ᵐ z ∂(volume.restrict Floer.openStrip),
      ‖f z‖ ≤ B * Real.exp (δ * |z.1|) * profile ε (sideCoordinate upper node z)) :
    ∃ g : NativeInterface.V2.StripLp (E := F) 4,
      (g : ℝ × ℝ → F) =ᵐ[volume.restrict Floer.openStrip] f ∧
        ‖g‖ ≤ B * profileLpConst * Real.exp (δ * (|node| + 1 / 4)) * Real.sqrt ε := by
  have hle := eLpNorm_le_of_le_weighted_profile upper node hf hB hδ hε hε1 hbound
  have hmem : MemLp f 4 (volume.restrict Floer.openStrip) :=
    memLp_iff.mpr (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)
  refine ⟨hmem.toLp f, hmem.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg (mul_nonneg hB profileLpConst_pos.le) (Real.exp_pos _).le)
      (Real.sqrt_nonneg _)) hle

/-- The bound `A √ε` tends to zero as `ε → 0⁺`. -/
theorem tendsto_mul_sqrt_nhdsGT_zero (A : ℝ) :
    Tendsto (fun ε : ℝ => A * Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ => A * Real.sqrt ε) (𝓝 0) (𝓝 (A * Real.sqrt 0)) :=
    (continuous_const.mul Real.continuous_sqrt).tendsto 0
  rw [Real.sqrt_zero, mul_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem tendsto_ofReal_mul_sqrt_nhdsGT_zero (A : ℝ) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (A * Real.sqrt ε)) (𝓝[>] 0) (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal (tendsto_mul_sqrt_nhdsGT_zero A)
  rwa [ENNReal.ofReal_zero] at h

end JainFirst.Unconditional.DiscResidual
