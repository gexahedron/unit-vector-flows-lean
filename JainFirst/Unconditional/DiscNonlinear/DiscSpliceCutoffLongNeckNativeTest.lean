module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckPhysicalPolar
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckPolarAlgebra
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! The native dual test for a logarithmic neck, supported in its literal
physical half-annulus and paired against the original measured target. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Point" => ℝ × ℝ
local notation "qD" => ENNReal.ofReal (4 / 3)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ qD) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)⟩
local instance : (qD).HolderConjugate 4 := by
  rw [ENNReal.holderConjugate_iff, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ (4 / 3)⁻¹)
      (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def discNeckPhysicalClock (upper : Bool) (node R : ℝ) (z : Point) : ℝ :=
  Real.log ‖sideCoordinate upper node z‖ / R + 2

/-- This is precisely the scalar multiplying each literal native strip
jet, not the derivative of a reweighted map. -/
def discNeckWeight (δ : ℝ) (z : Point) : ℝ := Real.exp (δ * |z.1|)

def discNeckDualPhysicalRaw (upper : Bool) (node ε δ R : ℝ)
    (J : E →L[ℝ] E) (ℓ : E →L[ℝ] ℝ) (β : ℝ → ℝ) (z : Point) : E →L[ℝ] ℝ :=
  let ζ := sideCoordinate upper node z
  let κ := β (discNeckPhysicalClock upper node R z) * sideSign upper *
    (faceSourceFactor upper node ε z / (‖ζ‖ * discNeckWeight δ z))
  κ • (Real.cos ζ.arg • ℓ - Real.sin ζ.arg • ℓ.comp J)

def discNeckPrimalPhysicalRaw (upper : Bool) (node ε δ : ℝ)
    (J : E →L[ℝ] E) (v : E) (z : Point) : E :=
  let ζ := sideCoordinate upper node z
  let κ := sideSign upper * (faceSourceFactor upper node ε z / ‖ζ‖) * discNeckWeight δ z
  κ • (Real.cos ζ.arg • v + Real.sin ζ.arg • J v)

theorem discNeckDualPhysicalRaw_aestronglyMeasurable
    (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) (δ R : ℝ)
    (J : E →L[ℝ] E) (ℓ : E →L[ℝ] ℝ) (β : ℝ → ℝ) (hβ : Measurable β)
    (μ : Measure Point) :
    AEStronglyMeasurable (discNeckDualPhysicalRaw upper node ε δ R J ℓ β) μ := by
  have hz := (sideCoordinate_contDiff upper node).continuous.measurable
  have ha : Measurable (faceSourceFactor upper node ε) :=
    (faceSourceFactor_smooth upper node hε).continuous.measurable
  have hw : Measurable (discNeckWeight δ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)).measurable
  have hθ := Complex.measurable_arg.comp hz
  have ht : Measurable (discNeckPhysicalClock upper node R) :=
    ((Real.measurable_log.comp hz.norm).div_const R).add_const 2
  have hκ := (((hβ.comp ht).mul_const (sideSign upper)).mul
    (ha.div (hz.norm.mul hw))).aestronglyMeasurable (μ := μ)
  change AEStronglyMeasurable (fun z ↦ _ • (_ • ℓ - _ • ℓ.comp J)) μ
  exact hκ.smul (((Real.continuous_cos.measurable.comp hθ).aestronglyMeasurable.smul
    aestronglyMeasurable_const).sub ((Real.continuous_sin.measurable.comp hθ).aestronglyMeasurable.smul
      aestronglyMeasurable_const))

theorem discNeckPrimalPhysicalRaw_aestronglyMeasurable
    (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) (δ : ℝ)
    (J : E →L[ℝ] E) (v : E) (μ : Measure Point) :
    AEStronglyMeasurable (discNeckPrimalPhysicalRaw upper node ε δ J v) μ := by
  have hz := (sideCoordinate_contDiff upper node).continuous.measurable
  have ha : Measurable (faceSourceFactor upper node ε) :=
    (faceSourceFactor_smooth upper node hε).continuous.measurable
  have hw : Measurable (discNeckWeight δ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)).measurable
  have hθ := Complex.measurable_arg.comp hz
  have hκ := (((ha.div hz.norm).const_mul (sideSign upper)).mul hw).aestronglyMeasurable (μ := μ)
  change AEStronglyMeasurable (fun z ↦ _ • (_ • v + _ • J v)) μ
  exact hκ.smul (((Real.continuous_cos.measurable.comp hθ).aestronglyMeasurable.smul
    aestronglyMeasurable_const).add ((Real.continuous_sin.measurable.comp hθ).aestronglyMeasurable.smul
      aestronglyMeasurable_const))

private theorem abs_sideSign (upper : Bool) : |sideSign upper| = 1 := by
  cases upper <;> simp [sideSign]

private theorem norm_polarCovector_le (J : E →L[ℝ] E) (ℓ : E →L[ℝ] ℝ) (θ : ℝ) :
    ‖Real.cos θ • ℓ - Real.sin θ • ℓ.comp J‖ ≤ (1 + ‖J‖) * ‖ℓ‖ := by
  calc
    _ ≤ ‖Real.cos θ • ℓ‖ + ‖Real.sin θ • ℓ.comp J‖ := norm_sub_le _ _
    _ ≤ ‖ℓ‖ + ‖ℓ‖ * ‖J‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
        ((mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans
          (ContinuousLinearMap.opNorm_comp_le _ _))
    _ = _ := by ring

private theorem norm_polarDirection_le (J : E →L[ℝ] E) (v : E) (θ : ℝ) :
    ‖Real.cos θ • v + Real.sin θ • J v‖ ≤ (1 + ‖J‖) * ‖v‖ := by
  calc
    _ ≤ ‖Real.cos θ • v‖ + ‖Real.sin θ • J v‖ := norm_add_le _ _
    _ ≤ ‖v‖ + ‖J‖ * ‖v‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
        ((mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans (J.le_opNorm v))
    _ = _ := by ring

/-- Bounded fields on the exact window are actual global Lp classes, and
retain each native norm computed with its original window mass. -/
theorem discNeckPhysicalWindow_boundedIndicator_lp
    {F : Type*} [NormedAddCommGroup F]
    {μ : Measure Point} {N : Set Point} (hN : MeasurableSet N) (hμ : μ N ≠ ⊤)
    (p : ℝ≥0∞) (f : Point → F) (hf : AEStronglyMeasurable f (μ.restrict N))
    {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ z ∈ N, ‖f z‖ ≤ B) :
    ∃ g : Lp F p μ, (g =ᵐ[μ] N.indicator f) ∧
      ‖g‖ ≤ B * (μ.real N) ^ p.toReal⁻¹ := by
  let : IsFiniteMeasure (μ.restrict N) := isFiniteMeasure_restrict.2 hμ
  have hAE : ∀ᵐ z ∂μ.restrict N, ‖f z‖ ≤ B :=
    (ae_restrict_iff' hN).2 (Eventually.of_forall hBound)
  have hg : MemLp (N.indicator f) p μ :=
    (memLp_indicator_iff_restrict hN.nullMeasurableSet).2 (MemLp.of_bound hf B hAE)
  refine ⟨hg.toLp _,hg.coeFn_toLp,?_⟩
  rw [Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict hN.nullMeasurableSet]
  have hE := eLpNorm_le_of_ae_bound (p := p) hf hAE
  simp only [Measure.restrict_apply_univ] at hE
  have hFin : (μ N ^ p.toReal⁻¹ * ENNReal.ofReal B) ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hμ)
      ENNReal.ofReal_ne_top
  exact (ENNReal.toReal_mono hFin hE).trans_eq (by
    rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal hB]
    change (μ.real N) ^ p.toReal⁻¹ * B = _
    exact mul_comm _ _)

/-- Pair the literal annular covector against the original L4 target. -/
def discNeckOriginalTargetTest (μ : Measure Point) (L : Lp (E →L[ℝ] ℝ) qD μ) :
    Lp E 4 μ →L[ℝ] ℝ :=
  (NormedSpace.inclusionInDoubleDual ℝ E).flip.lpPairing μ qD 4 L

theorem discNeckOriginalTargetTest_apply
    (μ : Measure Point) {N : Set Point} (hN : MeasurableSet N)
    (L : Lp (E →L[ℝ] ℝ) qD μ) (v : Lp E 4 μ)
    (f : Point → E →L[ℝ] ℝ) (g : Point → E)
    (hL : L =ᵐ[μ] N.indicator f) (hv : v =ᵐ[μ] g) :
    discNeckOriginalTargetTest μ L v = ∫ z in N, f z (g z) ∂μ := by
  rw [discNeckOriginalTargetTest,ContinuousLinearMap.lpPairing_eq_integral,← integral_indicator hN]
  apply integral_congr_ae
  filter_upwards [hL,hv] with z hzL hzv
  rw [hzL,hzv]
  by_cases hz : z ∈ N <;> simp [hz,NormedSpace.dual_def]

/-- Both the longitudinal cutoff and the angle are those of the actual
window. On it the test supplies a noncanceling forcing of order R. -/
theorem discNeckPhysicalPairing_original_forcing
    (upper : Bool) (node δ : ℝ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (J : E →L[ℝ] E) (hJ : ∀ x, J (J x) = -x)
    (ℓ : E →L[ℝ] ℝ) (v : E) (β : ℝ → ℝ) :
    let μ := faceConformalMeasure upper node ε
    let N := discNeckPhysicalWindow upper node R
    let f := discNeckDualPhysicalRaw upper node ε δ R J ℓ β
    let g := discNeckPrimalPhysicalRaw upper node ε δ J v
    (∫ z in N, f z (g z) ∂μ) =
      R * ℓ v * (∫ q in discNeckLogRectangle, β q.1) := by
  let f := discNeckDualPhysicalRaw upper node ε δ R J ℓ β
  let g := discNeckPrimalPhysicalRaw upper node ε δ J v
  change (∫ z in discNeckLogPolar upper node R '' discNeckLogRectangle,
    f z (g z) ∂faceConformalMeasure upper node ε) = _
  rw [discNeckLogPolar_conformal_change upper node hε hR (fun z ↦ f z (g z)),
    ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun q hq ↦ ?_
  let z := discNeckLogPolar upper node R q
  let ζ := sideCoordinate upper node z
  let a := faceSourceFactor upper node ε z
  let r := discNeckLogRadius R q.1
  let w := discNeckWeight δ z
  let σ := sideSign upper
  have ha : 0 < a := faceSourceFactor_pos upper node hε z
  have hr : 0 < r := discNeckLogRadius_pos R q.1
  have hw : 0 < w := Real.exp_pos _
  have hσ : σ ^ 2 = 1 := by cases upper <;> norm_num [σ,sideSign]
  have hN : ‖ζ‖ = r := discNeckLogPolar_sideCoordinate_norm upper node R q
  have hInv := discNeckLogPolar_inverseCoordinates upper node hR hq
  have ht := congrArg (fun u : Point ↦ u.1) hInv
  change discNeckPhysicalClock upper node R z = q.1 at ht
  have hθ := congrArg (fun u : Point ↦ u.2) hInv
  change ζ.arg = q.2 at hθ
  have hRotate : discNeckPolarGauge J (Real.cos q.2) (Real.sin q.2)
      (Real.cos q.2 • v + Real.sin q.2 • J v) = v := by
    calc
      _ = (Real.cos q.2 * Real.cos q.2 + Real.sin q.2 * Real.sin q.2) • v := by
        rw [discNeckPolarGauge_apply,map_add,map_smul,map_smul,hJ,smul_add,smul_add,add_smul]
        simp only [smul_smul,smul_neg,sub_eq_add_neg]
        rw [show Real.cos q.2 * Real.sin q.2 = Real.sin q.2 * Real.cos q.2 by ring]
        abel
      _ = v := by
        rw [show Real.cos q.2 * Real.cos q.2 + Real.sin q.2 * Real.sin q.2 = 1 by
          nlinarith [Real.sin_sq_add_cos_sq q.2],one_smul]
  have hCov (y : E) :
      (Real.cos q.2 • ℓ - Real.sin q.2 • ℓ.comp J) y =
        ℓ (discNeckPolarGauge J (Real.cos q.2) (Real.sin q.2) y) := by
    simp [discNeckPolarGauge_apply,map_sub,map_smul]
  change (R * (r / a)^2) *
    ((β (discNeckPhysicalClock upper node R z) * σ * (a/(‖ζ‖*w))) *
      ((Real.cos ζ.arg • ℓ - Real.sin ζ.arg • ℓ.comp J) 
        ((σ * (a/‖ζ‖) * w) • (Real.cos ζ.arg • v + Real.sin ζ.arg • J v)))) = _
  rw [hN,ht,hθ,hCov,map_smul,hRotate,map_smul,smul_eq_mul]
  calc
    _ = R * β q.1 * ℓ v * σ ^ 2 := by
      field_simp [ha.ne',hr.ne',hw.ne']
    _ = _ := by rw [hσ]; ring

theorem discNeckWeight_zero_bounds {δ : ℝ} (hδ : 0 ≤ δ)
    (upper : Bool) {z : Point} (hz : ‖sideCoordinate upper 0 z‖ ≤ 1) :
    1 ≤ discNeckWeight δ z ∧ discNeckWeight δ z ≤ Real.exp δ := by
  have hz₁ : |z.1| ≤ ‖sideCoordinate upper 0 z‖ := by
    cases upper
    · simpa [sideCoordinate_re,sideSign] using
        Complex.abs_re_le_norm (sideCoordinate false 0 z)
    · simpa [sideCoordinate_re,sideSign] using
        Complex.abs_re_le_norm (sideCoordinate true 0 z)
  constructor
  · rw [discNeckWeight,← Real.exp_zero,Real.exp_le_exp]
    positivity
  · exact Real.exp_le_exp.mpr (mul_le_of_le_one_right hδ (hz₁.trans hz))

/-- The forcing directions and dual densities have uniformly bounded
pointwise size on the genuine shrinking window at the fixed node zero.
It follows that their powers in the exact target norms depend only on
physical window mass. -/
theorem discNeckOriginalTargetTest_exists_fields
    (upper : Bool) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hHead : Real.exp (-R) < 1 / 8)
    (J : E →L[ℝ] E) (ℓ : E →L[ℝ] ℝ) (v : E)
    (β : ℝ → ℝ) (hβ : Measurable β) {B : ℝ} (hB : 0 ≤ B)
    (hBeta : ∀ t ∈ Ioo (0 : ℝ) 1, |β t| ≤ B) :
    let ε := Real.exp (-3 * R)
    let μ := faceConformalMeasure upper 0 ε
    let N := discNeckPhysicalWindow upper 0 R
    let f := discNeckDualPhysicalRaw upper 0 ε δ R J ℓ β
    let g := discNeckPrimalPhysicalRaw upper 0 ε δ J v
    ∃ L : Lp (E →L[ℝ] ℝ) qD μ, ∃ V : Lp E 4 μ,
      (L =ᵐ[μ] N.indicator f) ∧ (V =ᵐ[μ] N.indicator g) ∧
      ‖L‖ ≤ (2 * B * (1 + ‖J‖) * ‖ℓ‖) * (4 * Real.pi * R) ^ ((3 : ℝ) / 4) ∧
      ‖V‖ ≤ (2 * Real.exp δ * (1 + ‖J‖) * ‖v‖) * (4 * Real.pi * R) ^ ((1 : ℝ) / 4) := by
  let ε := Real.exp (-3 * R)
  let μ := faceConformalMeasure upper 0 ε
  let N := discNeckPhysicalWindow upper 0 R
  let f := discNeckDualPhysicalRaw upper 0 ε δ R J ℓ β
  let g := discNeckPrimalPhysicalRaw upper 0 ε δ J v
  let C := 2 * B * (1 + ‖J‖) * ‖ℓ‖
  let D := 2 * Real.exp δ * (1 + ‖J‖) * ‖v‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hε : 0 < ε := Real.exp_pos _
  have hN := discNeckPhysicalWindow_measurable upper 0 hR
  have hFin := (discNeckPhysicalWindow_conformal_finite upper 0 hε R).ne
  have hBounds : ∀ z ∈ N, ‖f z‖ ≤ C ∧ ‖g z‖ ≤ D := by
    rintro z ⟨q,hq,rfl⟩
    let z := discNeckLogPolar upper 0 R q
    let ζ := sideCoordinate upper 0 z
    let a := faceSourceFactor upper 0 ε z
    let r := discNeckLogRadius R q.1
    let w := discNeckWeight δ z
    have hζ : ‖ζ‖ = r := discNeckLogPolar_sideCoordinate_norm upper 0 R q
    have hr : 0 < r := discNeckLogRadius_pos R q.1
    have ha : 0 < a := faceSourceFactor_pos upper 0 hε z
    have hw : 0 < w := Real.exp_pos _
    have hClosed : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi :=
      ⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩
    have hra : a / r ≤ 2 := (discNeckLogPolar_ratio upper 0 hR hHead hClosed).1.2
    have hW := discNeckWeight_zero_bounds hδ upper
      (show ‖ζ‖ ≤ 1 from hζ.trans_le ((discNeckLogRadius_window hR hClosed.1).2.trans
        (Real.exp_le_one_iff.2 (neg_nonpos.mpr hR.le))))
    have ht := congrArg (fun u : Point ↦ u.1) (discNeckLogPolar_inverseCoordinates upper 0 hR hq)
    change discNeckPhysicalClock upper 0 R z = q.1 at ht
    have hfscalar : a / (r * w) ≤ 2 := by
      rw [div_mul_eq_div_div]
      exact (div_le_self (by positivity) hW.1).trans hra
    have hgscalar : a / r * w ≤ 2 * Real.exp δ :=
      mul_le_mul hra hW.2 hw.le (by norm_num)
    constructor
    · change ‖(β (discNeckPhysicalClock upper 0 R z) * sideSign upper * (a/(‖ζ‖*w))) •
        (Real.cos ζ.arg • ℓ - Real.sin ζ.arg • ℓ.comp J)‖ ≤ C
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_sideSign,mul_one,hζ,ht,
        abs_of_pos (div_pos ha (mul_pos hr hw))]
      dsimp only [C]
      calc
        _ ≤ (B * 2) * ((1 + ‖J‖) * ‖ℓ‖) := by
          gcongr
          · exact hBeta _ hq.1
          · exact norm_polarCovector_le J ℓ _
        _ = _ := by ring
    · change ‖(sideSign upper * (a/‖ζ‖) * w) •
        (Real.cos ζ.arg • v + Real.sin ζ.arg • J v)‖ ≤ D
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_sideSign,one_mul,hζ,
        abs_of_pos (div_pos ha hr),abs_of_pos hw]
      dsimp only [D]
      calc
        _ ≤ (2 * Real.exp δ) * ((1 + ‖J‖) * ‖v‖) :=
          mul_le_mul hgscalar (norm_polarDirection_le J v _) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  obtain ⟨L,hL,hNormL⟩ := discNeckPhysicalWindow_boundedIndicator_lp hN hFin qD f
    (discNeckDualPhysicalRaw_aestronglyMeasurable upper 0 hε δ R J ℓ β hβ _) hC
    (fun z hz ↦ (hBounds z hz).1)
  obtain ⟨V,hV,hNormV⟩ := discNeckPhysicalWindow_boundedIndicator_lp hN hFin 4 g
    (discNeckPrimalPhysicalRaw_aestronglyMeasurable upper 0 hε δ J v _) hD
    (fun z hz ↦ (hBounds z hz).2)
  have hMass := discNeckPhysicalWindow_conformal_mass_le upper 0 hR hHead
  have hMass₀ : 0 ≤ μ.real N := ENNReal.toReal_nonneg
  refine ⟨L,V,hL,hV,hNormL.trans ?_,hNormV.trans ?_⟩
  · rw [show (qD).toReal⁻¹ = (3 : ℝ)/4 by norm_num [ENNReal.toReal_ofReal]]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hMass₀ hMass (by norm_num)) hC
  · rw [show (4 : ℝ≥0∞).toReal⁻¹ = (1 : ℝ)/4 by norm_num]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hMass₀ hMass (by norm_num)) hD

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckPhysicalWindow_boundedIndicator_lp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckPhysicalWindow_boundedIndicator_lp

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckOriginalTargetTest_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckOriginalTargetTest_apply


/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckPhysicalPairing_original_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckPhysicalPairing_original_forcing

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckOriginalTargetTest_exists_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckOriginalTargetTest_exists_fields
