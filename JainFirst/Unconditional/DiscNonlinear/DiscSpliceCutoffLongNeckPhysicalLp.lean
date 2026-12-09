module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckPhysicalPolar
public import TauCeti.MeasureTheory.Function.Lp.Norm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Exact finite-window L¹ control by the original measured L4 source.
This is the step that makes both angular boundary error and interior
operator error small relative to the actual unsubtracted W norm. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

local notation "Point" => ℝ × ℝ

variable {F : Type*} [NormedAddCommGroup F]

/-- The full original W source norm controls the L¹ norm of a canonical
representative on the normalized rectangle with its correct R factor. -/
theorem discNeckLogPolar_norm_L1_le_native_L4
    (upper : Bool) (node : ℝ) {R : ℝ} (hR : 0 < R) (hHead : Real.exp (-R) < 1 / 8)
    (f : Point → F) (hf : ContinuousOn f Floer.closedStrip)
    (x : Lp F 4 (faceConformalMeasure upper node (Real.exp (-3 * R))))
    (hx : x =ᵐ[faceConformalMeasure upper node (Real.exp (-3 * R))] f) :
    R * (∫ q in discNeckLogRectangle, ‖f (discNeckLogPolar upper node R q)‖) ≤
      4 * (4 * Real.pi * R) ^ ((3 : ℝ) / 4) * ‖x‖ := by
  let ε := Real.exp (-3 * R)
  let p := discNeckLogPolar upper node R
  let μ := faceConformalMeasure upper node ε
  let N := discNeckPhysicalWindow upper node R
  let A (q : Point) := R * (discNeckLogRadius R q.1 / faceSourceFactor upper node ε (p q)) ^ 2
  let K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi
  have hε : 0 < ε := Real.exp_pos _
  have hp : Continuous p := (contDiff_discNeckLogPolar upper node R).continuous
  have hV : discNeckLogRectangle ⊆ K :=
    fun _ h ↦ ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hC := hf.comp hp.continuousOn (discNeckLogPolar_mapsTo_closedStrip upper node hR)
  have hA : Continuous A := continuous_const.mul
    (((Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_const))).div
      ((faceSourceFactor_smooth upper node hε).continuous.comp hp)
      (fun z ↦ (faceSourceFactor_pos upper node hε (p z)).ne')).pow 2)
  have hRect : MeasurableSet discNeckLogRectangle := measurableSet_Ioo.prod measurableSet_Ioo
  have hI₁ : IntegrableOn (fun q ↦ R * ‖f (p q)‖) discNeckLogRectangle :=
    ((continuousOn_const.mul hC.norm).integrableOn_compact hK).mono_set hV
  have hI₂ : IntegrableOn (fun q ↦ 4 * (A q * ‖f (p q)‖)) discNeckLogRectangle :=
    ((continuousOn_const.mul (hA.continuousOn.mul hC.norm)).integrableOn_compact hK).mono_set hV
  have hRcomp : R * (∫ q in discNeckLogRectangle, ‖f (p q)‖) ≤
      4 * (∫ z in N, ‖f z‖ ∂μ) := by
    change R * (∫ q in discNeckLogRectangle, ‖f (p q)‖) ≤
      4 * (∫ z in p '' discNeckLogRectangle, ‖f z‖ ∂μ)
    rw [discNeckLogPolar_conformal_change upper node hε hR (fun z ↦ ‖f z‖),
      ← integral_const_mul, ← integral_const_mul]
    apply setIntegral_mono_on hI₁ hI₂ hRect
    intro q hq
    have hratio := (discNeckLogPolar_ratio upper node hR hHead (hV hq)).2.1
    have hA_le : R ≤ 4 * A q := by
      have hSq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1/2)
        ((by norm_num : (0 : ℝ) ≤ 1/2).trans hratio)).2 hratio
      dsimp only [A]
      nlinarith only [mul_le_mul_of_nonneg_left hSq hR.le]
    exact (mul_le_mul_of_nonneg_right hA_le (norm_nonneg _)).trans_eq (by ring)
  have hFin := (discNeckPhysicalWindow_conformal_finite upper node hε R).ne
  let : IsFiniteMeasure (μ.restrict N) := isFiniteMeasure_restrict.2 hFin
  have hF : MemLp f 4 μ := MemLp.ae_eq hx (Lp.memLp x)
  have hH := (hF.restrict N).integral_norm_le_mul_eLpNorm (by norm_num : (1 : ℝ≥0∞) ≤ 4)
  have hXp : (eLpNorm f 4 (μ.restrict N)).toReal ≤ ‖x‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hx]
    exact ENNReal.toReal_mono hF.eLpNorm_ne_top (eLpNorm_restrict_le f 4 μ N)
  have hM : ((μ.restrict N) univ ^ (1 - 1 / (4 : ℝ≥0∞).toReal)).toReal ≤
      (4 * Real.pi * R) ^ ((3 : ℝ) / 4) := by
    rw [Measure.restrict_apply_univ, ← ENNReal.toReal_rpow]
    change (μ.real N) ^ _ ≤ _
    rw [show 1 - 1 / (4 : ℝ≥0∞).toReal = (3 : ℝ)/4 by norm_num]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg
      (discNeckPhysicalWindow_conformal_mass_le upper node hR hHead) (by norm_num)
  have hI : ∫ z in N, ‖f z‖ ∂μ ≤ (4 * Real.pi * R) ^ ((3 : ℝ) / 4) * ‖x‖ :=
    hH.trans (mul_le_mul hM hXp ENNReal.toReal_nonneg (by positivity))
  exact hRcomp.trans ((mul_le_mul_of_nonneg_left hI (by norm_num)).trans_eq (by ring))

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckLogPolar_norm_L1_le_native_L4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckLogPolar_norm_L1_le_native_L4
