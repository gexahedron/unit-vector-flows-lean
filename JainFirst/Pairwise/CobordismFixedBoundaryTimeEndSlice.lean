module

public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator
public import TauCeti.Analysis.Sobolev.Poincare.TransverseBoundary

/-!
# The transverse time-slice operator at a zero-H end

The actual time-dependent compatible inner product makes the time
operator formally symmetric. The true two fixed transverse boundary
planes also give a uniform small real spectral gap on smooth slices.
These are not a Sobolev inverse on the whole strip.
-/

public noncomputable section

open Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

local notation "Width" => Icc (0 : ℝ) 1

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- At a zero-H end the true time operator differentiates the variation
and acts on it by the given time-dependent complex structure. -/
def cobordismFixedBoundary_timeEndOperator (J : ℝ → AlmostComplexStructure V) (v : ℝ → V) (t : ℝ) : V :=
  J t (deriv v t)

/-- Integration by parts with the fixed symplectic form proves formal
symmetry in the true time-dependent metric, with no derivative of J.
The isotropic side conditions cancel both boundary terms separately. -/
theorem cobordismFixedBoundary_timeEndOperator_symmetric
    (σ : SymplecticForm V) (J : ℝ → AlmostComplexStructure V)
    (hJ : ∀ t ∈ Width, σ.Invariant (J t))
    {L₀ L₁ : Submodule ℝ V} (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    {v w : ℝ → V} (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    (hv₀ : v 0 ∈ L₀) (hw₀ : w 0 ∈ L₀) (hv₁ : v 1 ∈ L₁) (hw₁ : w 1 ∈ L₁) :
    (∫ t in (0 : ℝ)..1, σ.associatedBilinForm (J t) (cobordismFixedBoundary_timeEndOperator J v t) (w t)) =
      ∫ t in (0 : ℝ)..1, σ.associatedBilinForm (J t) (v t) (cobordismFixedBoundary_timeEndOperator J w t) := by
  have hL (t : ℝ) (ht : t ∈ Width) :
      σ.associatedBilinForm (J t) (cobordismFixedBoundary_timeEndOperator J v t) (w t) =
        σ (deriv v t) (w t) := by
    rw [SymplecticForm.associatedBilinForm_apply, cobordismFixedBoundary_timeEndOperator,
      (σ.invariant_iff (J t)).mp (hJ t ht)]
  have hR (t : ℝ) :
      σ.associatedBilinForm (J t) (v t) (cobordismFixedBoundary_timeEndOperator J w t) =
        -σ (v t) (deriv w t) := by
    rw [SymplecticForm.associatedBilinForm_apply, cobordismFixedBoundary_timeEndOperator,
      AlmostComplexStructure.apply_apply]
    exact map_neg (σ.toBilinForm (v t)) (deriv w t)
  have hcontL : Continuous (fun t ↦ σ (deriv v t) (w t)) :=
    σ.continuous_apply_comp (hv.continuous_deriv le_rfl) hw.continuous
  have hcontR : Continuous (fun t ↦ σ (v t) (deriv w t)) :=
    σ.continuous_apply_comp hv.continuous (hw.continuous_deriv le_rfl)
  have hder (t : ℝ) : HasDerivAt (fun t ↦ σ (v t) (w t))
      (σ (deriv v t) (w t) + σ (v t) (deriv w t)) t :=
    σ.hasDerivAt_apply_comp (hv.differentiable one_ne_zero t).hasDerivAt
      (hw.differentiable one_ne_zero t).hasDerivAt
  have hZero : (∫ t in (0 : ℝ)..1, σ (deriv v t) (w t)) +
      ∫ t in (0 : ℝ)..1, σ (v t) (deriv w t) = 0 := by
    rw [← intervalIntegral.integral_add (hcontL.intervalIntegrable _ _) (hcontR.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hder t)
        ((hcontL.add hcontR).intervalIntegrable _ _)]
    simp only [SymplecticForm.isIsotropic_iff.mp hL₀ _ hv₀ _ hw₀,
      SymplecticForm.isIsotropic_iff.mp hL₁ _ hv₁ _ hw₁, sub_zero]
  rw [intervalIntegral.integral_congr (fun t ht ↦ hL t (by simpa only [uIcc_of_le zero_le_one] using ht)),
    intervalIntegral.integral_congr (fun t _ ↦ hR t), intervalIntegral.integral_neg]
  linarith

/-- Transversality controls the full slice value by the true nonautonomous
time operator, with a uniform positive constant for the entire width. -/
theorem exists_cobordismFixedBoundary_timeEndOperator_value_bound
    (J : ℝ → AlmostComplexStructure V)
    (hJc : ContinuousOn (fun t ↦ (J t).toLinearMap.toContinuousLinearMap) Width)
    {L₀ L₁ : Submodule ℝ V} (hL : Disjoint L₀ L₁) :
    ∃ B > (0 : ℝ), ∀ v : ℝ → V, ContDiffOn ℝ 1 v Width → v 0 ∈ L₀ → v 1 ∈ L₁ →
      ∀ t ∈ Width, ‖v t‖ ^ 2 ≤ B *
        ∫ s in Width, ‖cobordismFixedBoundary_timeEndOperator J v s‖ ^ 2 := by
  obtain ⟨C, hC, hP⟩ := L₀.exists_norm_sq_le_mul_integral_norm_deriv_sq_of_disjoint L₁ hL
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hJc
  let M := K + 1
  have hM : 0 < M := by
    dsimp [M]
    linarith [(norm_nonneg ((J 0).toLinearMap.toContinuousLinearMap)).trans (hK 0 (by simp))]
  refine ⟨C * M ^ 2, by positivity, fun v hv hv₀ hv₁ t ht ↦ ?_⟩
  let A := cobordismFixedBoundary_timeEndOperator J v
  have hu : ContinuousOn (derivWithin v Width) Width :=
    hv.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hu₁ : IntegrableOn (fun s : ℝ ↦ ‖derivWithin v Width s‖ ^ 2) Width :=
    (hu.norm.pow 2).integrableOn_compact isCompact_Icc
  have hu₂ : IntegrableOn (fun s : ℝ ↦ ‖J s (derivWithin v Width s)‖ ^ 2) Width :=
    ((hJc.clm_apply hu).norm.pow 2).integrableOn_compact isCompact_Icc
  have hAe : ∀ᵐ s ∂volume.restrict Width, derivWithin v Width s = deriv v s := by
    simp only [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  have hdi : IntegrableOn (fun s ↦ ‖deriv v s‖ ^ 2) Width :=
    hu₁.congr (hAe.mono fun s hs ↦ congrArg (fun a : V ↦ ‖a‖ ^ 2) hs)
  have hAi : IntegrableOn (fun s ↦ ‖A s‖ ^ 2) Width :=
    hu₂.congr (hAe.mono fun s hs ↦ congrArg (fun a : V ↦ ‖J s a‖ ^ 2) hs)
  have hBounds (s : ℝ) (hs : s ∈ Width) : ‖deriv v s‖ ^ 2 ≤ M ^ 2 * ‖A s‖ ^ 2 := by
    have hJA : J s (A s) = -deriv v s := (J s).apply_apply _
    have hnorm : ‖deriv v s‖ ≤ M * ‖A s‖ := by
      rw [← norm_neg (deriv v s), ← hJA]
      exact ((J s).toLinearMap.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hK s hs).trans (by dsimp [M]; linarith)) (norm_nonneg _))
    simpa only [mul_pow] using (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
  have hii := setIntegral_mono_on hdi (hAi.const_mul (M ^ 2)) measurableSet_Icc hBounds
  rw [integral_const_mul] at hii
  calc
    _ ≤ C * ∫ s in Width, ‖deriv v s‖ ^ 2 := hP v hv hv₀ hv₁ t ht
    _ ≤ C * (M ^ 2 * ∫ s in Width, ‖A s‖ ^ 2) := mul_le_mul_of_nonneg_left hii hC.le
    _ = _ := by ring

/-- A fixed positive neighbourhood of zero contains no nonzero smooth
eigenpath for the actual time-dependent transverse end operator. -/
theorem exists_cobordismFixedBoundary_timeEndOperator_no_small_eigenpaths
    (J : ℝ → AlmostComplexStructure V)
    (hJc : ContinuousOn (fun t ↦ (J t).toLinearMap.toContinuousLinearMap) Width)
    {L₀ L₁ : Submodule ℝ V} (hL : Disjoint L₀ L₁) :
    ∃ ε > (0 : ℝ), ∀ (lam : ℝ), |lam| < ε → ∀ v : ℝ → V, ContDiffOn ℝ 1 v Width →
      v 0 ∈ L₀ → v 1 ∈ L₁ →
      (∀ s ∈ Width, cobordismFixedBoundary_timeEndOperator J v s = lam • v s) →
      ∀ t ∈ Width, v t = 0 := by
  obtain ⟨B, hB, hP⟩ := exists_cobordismFixedBoundary_timeEndOperator_value_bound J hJc hL
  let ε := (Real.sqrt B)⁻¹
  have hε : 0 < ε := inv_pos.mpr (Real.sqrt_pos.mpr hB)
  refine ⟨ε, hε, fun lam hlam v hv hv₀ hv₁ hEq t ht ↦ ?_⟩
  let E := ∫ s in Width, ‖v s‖ ^ 2
  have hi : IntegrableOn (fun s ↦ ‖v s‖ ^ 2) Width :=
    (hv.continuousOn.norm.pow 2).integrableOn_compact isCompact_Icc
  have hEE : 0 ≤ E := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hE : (∫ s in Width, ‖cobordismFixedBoundary_timeEndOperator J v s‖ ^ 2) = lam ^ 2 * E := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    change ‖cobordismFixedBoundary_timeEndOperator J v s‖ ^ 2 = lam ^ 2 * ‖v s‖ ^ 2
    rw [hEq s hs, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hBlam : B * lam ^ 2 < 1 := by
    have hs : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
    have hh : |lam| * Real.sqrt B < 1 := (lt_div_iff₀ hs).mp (by simpa only [ε, one_div] using hlam)
    have hh₂ := (sq_lt_sq₀ (mul_nonneg (abs_nonneg _) hs.le) zero_le_one).2 hh
    rw [mul_pow, sq_abs, Real.sq_sqrt hB.le, one_pow, mul_comm] at hh₂
    exact hh₂
  have hV (s : ℝ) (hs : s ∈ Width) : ‖v s‖ ^ 2 ≤ (B * lam ^ 2) * E := by
    rw [mul_assoc, ← hE]
    exact hP v hv hv₀ hv₁ s hs
  have hEt : E ≤ (B * lam ^ 2) * E := by
    have hh := setIntegral_mono_on hi (integrableOn_const (by simp : volume Width ≠ ⊤)) measurableSet_Icc hV
    simpa only [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      ENNReal.toReal_one, one_smul] using hh
  have hE₀ : E = 0 := by
    by_contra hn
    have he : 0 < E := lt_of_le_of_ne hEE (Ne.symm hn)
    exact (not_lt_of_ge hEt) (mul_lt_of_lt_one_left he hBlam)
  have hvzero := hV t ht
  rw [hE₀, mul_zero] at hvzero
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (v t)])

end JainFirst.Pairwise
