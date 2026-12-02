module

public import JainFirst.StripEndEnergy
public import JainFirst.Native.StripAnalysis.StripScalarAngleFredholm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Coercivity on actual scalar end paths

These are inequalities for every smooth path with the indicated endpoint traces.
They do not require weighted membership, a Fourier expansion, or a decay premise.
The tangent potential is removed by a unitary gauge on the transverse interval.
The resulting endpoint lines are disjoint, so the existing transverse Poincare
inequality supplies a positive, possibly non-sharp, constant.
-/

public noncomputable section

open Complex MeasureTheory Set TauCeti
open scoped ContDiff

namespace JainFirst.Pairwise

open Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "T" => Icc (0 : ℝ) 1

/-- The actual scalar end operator with a constant real potential. -/
def scalarRealEndOperator (a : ℝ) (v : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.I * deriv v t + a • v t

/-- The same end operator using the canonical derivative within the closed
transverse interval. This representative is continuous up to its two sides. -/
def scalarRealEndWithinOperator (a : ℝ) (v : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.I * derivWithin v T t + a • v t

theorem continuousOn_scalarRealEndWithinOperator (a : ℝ) {v : ℝ → ℂ}
    (hv : ContDiffOn ℝ 1 v T) : ContinuousOn (scalarRealEndWithinOperator a v) T := by
  have hd := hv.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  exact (continuousOn_const.mul hd).add (hv.continuousOn.const_smul a)

theorem scalarRealEndWithinOperator_eq (a : ℝ) (v : ℝ → ℂ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    scalarRealEndWithinOperator a v t = scalarRealEndOperator a v t := by
  rw [scalarRealEndWithinOperator, scalarRealEndOperator,
    derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- Replacing the ambient derivative by the canonical within derivative
does not change the actual squared transverse end energy. -/
theorem integral_norm_scalarRealEndWithinOperator (a : ℝ) (v : ℝ → ℂ) :
    (∫ t in T, ‖scalarRealEndWithinOperator a v t‖ ^ 2) =
      ∫ t in T, ‖scalarRealEndOperator a v t‖ ^ 2 := by
  rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo
    (fun t ht ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (scalarRealEndWithinOperator_eq a v ht))

/-- The unitary transverse gauge converting the constant potential into an
angle between the two endpoint lines. -/
def scalarRealEndGauge (a : ℝ) (v : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp ((-(a * t) : ℝ) * Complex.I) * v t

@[simp] theorem norm_scalarRealEndGauge (a : ℝ) (v : ℝ → ℂ) (t : ℝ) :
    ‖scalarRealEndGauge a v t‖ = ‖v t‖ := by
  rw [scalarRealEndGauge, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem contDiffOn_scalarRealEndGauge (a : ℝ) {v : ℝ → ℂ}
    (hv : ContDiffOn ℝ 1 v T) : ContDiffOn ℝ 1 (scalarRealEndGauge a v) T := by
  have hg : ContDiff ℝ ∞ (fun t : ℝ ↦ Complex.exp ((-(a * t) : ℝ) * Complex.I)) :=
    Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id).neg).mul
        contDiff_const)
  exact (hg.of_le (by simp)).contDiffOn.mul hv

private theorem scalarRealEndGauge_deriv (a : ℝ) {v : ℝ → ℂ}
    (hv : ContDiffOn ℝ 1 v T) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (scalarRealEndGauge a v) t =
      -Complex.I * Complex.exp ((-(a * t) : ℝ) * Complex.I) *
        scalarRealEndOperator a v t := by
  have hdv : DifferentiableAt ℝ v t :=
    (hv.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  have hdg := ((((hasDerivAt_id t).const_mul a).neg.ofReal_comp).mul_const Complex.I).cexp
  have hd := hdg.mul hdv.hasDerivAt
  change HasDerivAt (scalarRealEndGauge a v) _ t at hd
  simp only [Pi.neg_apply, id_eq, mul_one, Complex.ofReal_neg] at hd
  rw [hd.deriv, scalarRealEndOperator, Complex.real_smul]
  simp only [Complex.ofReal_neg]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Squared transverse derivative energy after the unitary gauge is exactly
the squared energy of the original constant-potential end operator. -/
theorem integral_norm_deriv_scalarRealEndGauge (a : ℝ) {v : ℝ → ℂ}
    (hv : ContDiffOn ℝ 1 v T) :
    (∫ t in T, ‖deriv (scalarRealEndGauge a v) t‖ ^ 2) =
      ∫ t in T, ‖scalarRealEndOperator a v t‖ ^ 2 := by
  rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  change ‖deriv (scalarRealEndGauge a v) t‖ ^ 2 = ‖scalarRealEndOperator a v t‖ ^ 2
  rw [scalarRealEndGauge_deriv a hv ht, norm_mul, norm_mul, norm_neg,
    Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]

private theorem scalarRealEndGauge_lower (a : ℝ) {v : ℝ → ℂ}
    (hv : v 0 ∈ scalarStripRealLine) :
    scalarRealEndGauge a v 0 ∈ scalarStripRealLine := by
  simpa only [scalarRealEndGauge, mul_zero, neg_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, one_mul] using hv

private theorem scalarRealEndGauge_upper (a : ℝ) {v : ℝ → ℂ}
    (hv : v 1 ∈ scalarStripRealLine) :
    scalarRealEndGauge a v 1 ∈ Submodule.span ℝ {scalarStripAngleVector a} := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hv
  rw [scalarRealEndGauge, mul_one, ← hr]
  apply Submodule.mem_span_singleton.mpr
  refine ⟨r, ?_⟩
  simp only [scalarStripAngleVector, Complex.real_smul, mul_one]
  ring

/-- Every real/real path is controlled by its actual constant-potential
end operator. The same constant controls its maximum and squared integral. -/
theorem exists_scalarRealEnd_path_coercivity (a : ℝ) (ha : Real.sin a ≠ 0) :
    ∃ C > (0 : ℝ), ∀ v : ℝ → ℂ, ContDiffOn ℝ 1 v T →
      v 0 ∈ scalarStripRealLine → v 1 ∈ scalarStripRealLine →
      (∀ t ∈ T, ‖v t‖ ^ 2 ≤ C * ∫ r in T, ‖scalarRealEndOperator a v r‖ ^ 2) ∧
        (∫ t in T, ‖v t‖ ^ 2) ≤ C * ∫ t in T, ‖scalarRealEndOperator a v t‖ ^ 2 := by
  obtain ⟨C, hC, hpath⟩ := scalarStripRealLine.exists_norm_sq_le_mul_integral_norm_deriv_sq_of_disjoint
    (Submodule.span ℝ {scalarStripAngleVector a}) (disjoint_scalarStripAngleLine ha)
  refine ⟨C, hC, fun v hv hl hu ↦ ?_⟩
  have hpoint (t : ℝ) (ht : t ∈ T) :
      ‖v t‖ ^ 2 ≤ C * ∫ r in T, ‖scalarRealEndOperator a v r‖ ^ 2 := by
    have h := hpath (scalarRealEndGauge a v) (contDiffOn_scalarRealEndGauge a hv)
      (scalarRealEndGauge_lower a hl) (scalarRealEndGauge_upper a hu) t ht
    rwa [norm_scalarRealEndGauge, integral_norm_deriv_scalarRealEndGauge a hv] at h
  refine ⟨hpoint, ?_⟩
  calc
    _ ≤ ∫ _ in T, C * ∫ t in T, ‖scalarRealEndOperator a v t‖ ^ 2 :=
      setIntegral_mono_on (hv.continuousOn.norm.pow 2).integrableOn_Icc
        (integrableOn_const (by simp)) measurableSet_Icc hpoint
    _ = _ := by simp

/-- A genuine positive L2 spectral inequality for all real/real test paths.
This is the end operator itself, including its nonzero tangent potential. -/
theorem exists_scalarRealEnd_spectralGap (a : ℝ) (ha : Real.sin a ≠ 0) :
    ∃ γ > (0 : ℝ), ∀ v : ℝ → ℂ, ContDiffOn ℝ 1 v T →
      v 0 ∈ scalarStripRealLine → v 1 ∈ scalarStripRealLine →
      γ ^ 2 * (∫ t in T, ‖v t‖ ^ 2) ≤
        ∫ t in T, ‖scalarRealEndOperator a v t‖ ^ 2 := by
  obtain ⟨C, hC, hpath⟩ := exists_scalarRealEnd_path_coercivity a ha
  refine ⟨(Real.sqrt C)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hC), fun v hv hl hu ↦ ?_⟩
  have h := (hpath v hv hl hu).2
  rw [inv_pow, Real.sq_sqrt hC.le]
  exact (inv_mul_le_iff₀ hC).mpr h

/-- The real/real coercivity statement with the continuous within-derivative
representative, suitable for actual smooth closed-strip slices. -/
theorem exists_scalarRealEndWithin_path_coercivity (a : ℝ) (ha : Real.sin a ≠ 0) :
    ∃ C > (0 : ℝ), ∀ v : ℝ → ℂ, ContDiffOn ℝ 1 v T →
      v 0 ∈ scalarStripRealLine → v 1 ∈ scalarStripRealLine →
      (∀ t ∈ T, ‖v t‖ ^ 2 ≤ C * ∫ r in T, ‖scalarRealEndWithinOperator a v r‖ ^ 2) ∧
        (∫ t in T, ‖v t‖ ^ 2) ≤ C * ∫ t in T, ‖scalarRealEndWithinOperator a v t‖ ^ 2 := by
  obtain ⟨C, hC, hpath⟩ := exists_scalarRealEnd_path_coercivity a ha
  refine ⟨C, hC, fun v hv hl hu ↦ ?_⟩
  simpa only [integral_norm_scalarRealEndWithinOperator] using hpath v hv hl hu

theorem exists_scalarRealEndWithin_spectralGap (a : ℝ) (ha : Real.sin a ≠ 0) :
    ∃ γ > (0 : ℝ), ∀ v : ℝ → ℂ, ContDiffOn ℝ 1 v T →
      v 0 ∈ scalarStripRealLine → v 1 ∈ scalarStripRealLine →
      γ ^ 2 * (∫ t in T, ‖v t‖ ^ 2) ≤
        ∫ t in T, ‖scalarRealEndWithinOperator a v t‖ ^ 2 := by
  obtain ⟨γ, hγ, hpath⟩ := exists_scalarRealEnd_spectralGap a ha
  refine ⟨γ, hγ, fun v hv hl hu ↦ ?_⟩
  simpa only [integral_norm_scalarRealEndWithinOperator] using hpath v hv hl hu

private theorem disjoint_scalarReal_imaginary :
    Disjoint scalarStripRealLine (Submodule.span ℝ {Complex.I}) := by
  rw [Submodule.disjoint_def]
  intro v hv hv'
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv'
  have hr := mem_scalarStripRealLine.mp hv
  have hzero : r = 0 := by simpa [Complex.real_smul] using hr
  simp [hzero]

/-- The unperturbed normal block has a positive path coercivity constant
with the literal real lower and imaginary upper trace. -/
theorem exists_scalarNormalEnd_path_coercivity :
    ∃ C > (0 : ℝ), ∀ v : ℝ → ℂ, ContDiffOn ℝ 1 v T →
      v 0 ∈ scalarStripRealLine → v 1 ∈ Submodule.span ℝ {Complex.I} →
      (∀ t ∈ T, ‖v t‖ ^ 2 ≤ C * ∫ r in T, ‖Complex.I * deriv v r‖ ^ 2) ∧
        (∫ t in T, ‖v t‖ ^ 2) ≤ C * ∫ t in T, ‖Complex.I * deriv v t‖ ^ 2 := by
  obtain ⟨C, hC, hpath⟩ := scalarStripRealLine.exists_norm_sq_le_mul_integral_norm_deriv_sq_of_disjoint
    (Submodule.span ℝ {Complex.I}) disjoint_scalarReal_imaginary
  refine ⟨C, hC, fun v hv hl hu ↦ ?_⟩
  have hpoint (t : ℝ) (ht : t ∈ T) :
      ‖v t‖ ^ 2 ≤ C * ∫ r in T, ‖Complex.I * deriv v r‖ ^ 2 := by
    simpa only [norm_mul, Complex.norm_I, one_mul] using hpath v hv hl hu t ht
  refine ⟨hpoint, ?_⟩
  calc
    _ ≤ ∫ _ in T, C * ∫ t in T, ‖Complex.I * deriv v t‖ ^ 2 :=
      setIntegral_mono_on (hv.continuousOn.norm.pow 2).integrableOn_Icc
        (integrableOn_const (by simp)) measurableSet_Icc hpoint
    _ = _ := by simp

/-- A genuine positive L2 spectral inequality for the two normal blocks. -/
theorem exists_scalarNormalEnd_spectralGap :
    ∃ γ > (0 : ℝ), ∀ v : ℝ → ℂ, ContDiffOn ℝ 1 v T →
      v 0 ∈ scalarStripRealLine → v 1 ∈ Submodule.span ℝ {Complex.I} →
      γ ^ 2 * (∫ t in T, ‖v t‖ ^ 2) ≤
        ∫ t in T, ‖Complex.I * deriv v t‖ ^ 2 := by
  obtain ⟨C, hC, hpath⟩ := exists_scalarNormalEnd_path_coercivity
  refine ⟨(Real.sqrt C)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hC), fun v hv hl hu ↦ ?_⟩
  have h := (hpath v hv hl hu).2
  rw [inv_pow, Real.sq_sqrt hC.le]
  exact (inv_mul_le_iff₀ hC).mpr h

/-- The normal real/imaginary block, with its derivative taken within the
actual closed transverse interval. -/
theorem exists_scalarNormalEndWithin_path_coercivity :
    ∃ C > (0 : ℝ), ∀ v : ℝ → ℂ, ContDiffOn ℝ 1 v T →
      v 0 ∈ scalarStripRealLine → v 1 ∈ Submodule.span ℝ {Complex.I} →
      (∀ t ∈ T, ‖v t‖ ^ 2 ≤ C * ∫ r in T, ‖scalarRealEndWithinOperator 0 v r‖ ^ 2) ∧
        (∫ t in T, ‖v t‖ ^ 2) ≤ C * ∫ t in T, ‖scalarRealEndWithinOperator 0 v t‖ ^ 2 := by
  obtain ⟨C, hC, hpath⟩ := exists_scalarNormalEnd_path_coercivity
  refine ⟨C, hC, fun v hv hl hu ↦ ?_⟩
  simpa only [integral_norm_scalarRealEndWithinOperator, scalarRealEndOperator,
    zero_smul, add_zero] using hpath v hv hl hu

theorem exists_scalarNormalEndWithin_spectralGap :
    ∃ γ > (0 : ℝ), ∀ v : ℝ → ℂ, ContDiffOn ℝ 1 v T →
      v 0 ∈ scalarStripRealLine → v 1 ∈ Submodule.span ℝ {Complex.I} →
      γ ^ 2 * (∫ t in T, ‖v t‖ ^ 2) ≤
        ∫ t in T, ‖scalarRealEndWithinOperator 0 v t‖ ^ 2 := by
  obtain ⟨γ, hγ, hpath⟩ := exists_scalarNormalEnd_spectralGap
  refine ⟨γ, hγ, fun v hv hl hu ↦ ?_⟩
  simpa only [integral_norm_scalarRealEndWithinOperator, scalarRealEndOperator,
    zero_smul, add_zero] using hpath v hv hl hu

end JainFirst.Pairwise
