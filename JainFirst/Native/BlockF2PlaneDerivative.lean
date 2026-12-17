module

public import TauCeti.Analysis.Complex.Wirtinger.CalderonZygmund
public import TauCeti.Analysis.Sobolev.GraphStep.Density

/-!
# Whole-plane derivative coercivity on the weak Sobolev graph

The compactly supported smooth Calderón–Zygmund inequality extends to any
whole-plane `Lᵖ` weak derivative, including the piecewise smooth functions
obtained by completing a boundary reflection.
-/

public noncomputable section

open Complex MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal NNReal

namespace JainFirst.Native.Slice.Block

/-- The conjugate Wirtinger reading of a real derivative on the complex plane. -/
def planeDbarRead (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    (ℂ →L[ℝ] F) →L[ℝ] F :=
  (2 : ℝ)⁻¹ • (ContinuousLinearMap.apply ℝ F 1 +
    ((I • ContinuousLinearMap.id ℂ F).restrictScalars ℝ).comp
      (ContinuousLinearMap.apply ℝ F I))

@[simp]
theorem planeDbarRead_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (D : ℂ →L[ℝ] F) :
    planeDbarRead F D = (2 : ℝ)⁻¹ • (D 1 + I • D I) := by
  simp [planeDbarRead]

private theorem conjWirtingerDeriv_apply_one_eq_planeDbarRead
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (u : ℂ → F) (z : ℂ) :
    conjWirtingerDeriv u z 1 = planeDbarRead F (fderiv ℝ u z) := by
  rw [conjWirtingerDeriv_apply, smul_eq_mul, mul_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv,
    Complex.coe_smul, planeDbarRead_apply]

private abbrev planeMeasure : Measure ℂ :=
  volume.restrict ((⊤ : Opens ℂ) : Set ℂ)

private theorem planeMeasure_eq : planeMeasure = volume := by simp [planeMeasure]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private abbrev planeGraphBase (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] := ContinuousLinearMap.id ℝ (Lp F p planeMeasure)

set_option maxHeartbeats 800000 in
private theorem weakPlaneGraph_estimate (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ x : WeakDerivStep volume ⊤ p (planeGraphBase F p),
      ‖WeakDerivStep.weakFDeriv (planeGraphBase F p) x‖ₑ ≤ (C : ℝ≥0∞) *
        ‖(planeDbarRead F).compLpL p planeMeasure
          (WeakDerivStep.weakFDeriv (planeGraphBase F p) x)‖ₑ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_fderiv_le_eLpNorm_conjWirtingerDeriv_of_hasCompactSupport
    (F := F) hp hp_top
  let A := WeakDerivStep.weakFDerivL (planeGraphBase F p)
  let B := ((planeDbarRead F).compLpL p planeMeasure).comp A
  have hclosed : IsClosed {x | ‖A x‖ₑ ≤ (C : ℝ≥0∞) * ‖B x‖ₑ} :=
    isClosed_le A.continuous.eNorm
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp B.continuous.eNorm)
  have hdense := WeakDerivStep.dense_setOf_exists_contDiff_hasCompactSupport
    (mu := (volume : Measure ℂ)) (F := F) hp_top
  refine ⟨C, fun x ↦ ?_⟩
  simp only [← WeakDerivStep.weakFDerivL_apply]
  change ‖A x‖ₑ ≤ (C : ℝ≥0∞) * ‖B x‖ₑ
  refine closure_minimal ?_ hclosed (hdense x)
  rintro y ⟨φ, hφ, hc, hy⟩
  have hweak := WeakDerivStep.hasWeakFDerivOn_base_prev (planeGraphBase F p) y
  have hφd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hA : (A y : ℂ → ℂ →L[ℝ] F) =ᵐ[planeMeasure] fderiv ℝ φ := by
    simpa only [A, WeakDerivStep.weakFDerivL_apply] using
      (hweak.congr_ae hy).ae_eq_fderiv (hφd.locallyIntegrable.locallyIntegrableOn _)
        (fun z _ ↦ hφ.differentiable (by simp) z)
  have hB : (B y : ℂ → F) =ᵐ[planeMeasure] fun z ↦ conjWirtingerDeriv φ z 1 := by
    filter_upwards [(planeDbarRead F).coeFn_compLpL (A y), hA] with z hz hAz
    change B y z = _ at hz
    rw [hz, hAz, conjWirtingerDeriv_apply_one_eq_planeDbarRead]
  change ‖A y‖ₑ ≤ (C : ℝ≥0∞) * ‖B y‖ₑ
  rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae hA, eLpNorm_congr_ae hB]
  simpa only [planeMeasure_eq] using hC φ hφ hc

/-- Whole-plane Calderón–Zygmund inequality for a field and its weak derivative in `Lᵖ`,
where `1 < p < ∞` and the target is a finite-dimensional complex Hilbert space. -/
theorem exists_eLpNorm_weakFDeriv_le_mul_planeDbar
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (u : ℂ → F) (D : ℂ → ℂ →L[ℝ] F),
      MemLp u p volume → MemLp D p volume → HasWeakFDerivOn volume ⊤ u D →
      eLpNorm D p volume ≤ (C : ℝ≥0∞) * eLpNorm (fun z ↦ planeDbarRead F (D z)) p volume := by
  obtain ⟨C, hC⟩ := weakPlaneGraph_estimate (F := F) hp hp_top
  refine ⟨C, fun u D hu hD hw ↦ ?_⟩
  have hu' : MemLp u p planeMeasure := planeMeasure_eq ▸ hu
  have hD' : MemLp D p planeMeasure := planeMeasure_eq ▸ hD
  let uL := hu'.toLp u
  let DL := hD'.toLp D
  have hDu : HasWeakFDerivOn volume ⊤ (uL : ℂ → F) (DL : ℂ → ℂ →L[ℝ] F) :=
    (hw.congr_ae hu'.coeFn_toLp.symm).congr_ae_deriv hD'.coeFn_toLp.symm
  let x := WeakDerivStep.mk (planeGraphBase F p) uL DL hDu
  have hx : WeakDerivStep.weakFDeriv (planeGraphBase F p) x = DL :=
    WeakDerivStep.weakFDeriv_mk (mu := (volume : Measure ℂ)) (Omega := (⊤ : Opens ℂ))
      (planeGraphBase F p) uL DL hDu
  have h := hC x
  rw [hx] at h
  have hDbar : ((planeDbarRead F).compLpL p planeMeasure DL : ℂ → F) =ᵐ[planeMeasure]
      fun z ↦ planeDbarRead F (D z) := by
    filter_upwards [(planeDbarRead F).coeFn_compLpL DL, hD'.coeFn_toLp] with z hz hDLz
    exact hz.trans (congrArg (planeDbarRead F) hDLz)
  rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae hD'.coeFn_toLp, eLpNorm_congr_ae hDbar] at h
  simpa only [planeMeasure_eq] using h

end JainFirst.Native.Slice.Block
