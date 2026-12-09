module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! A linear coefficient supported on a finite-measure compact set acts
continuously into the given (L^p) space with its original measure. -/

open Filter Function MeasureTheory Set
open scoped ENNReal

public noncomputable section

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false

variable {α D B : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : Set α}

set_option maxHeartbeats 1300000 in
/-- Extend a bounded continuous-on-compact linear coefficient by zero in the
literal completed target. The result reads back the original representative a.e. -/
theorem exists_compactSupportedLpAction
    (hK : IsCompact K) (hKm : MeasurableSet K) (hKμ : μ K < ∞)
    (a : D → α → B) (hCont : ∀ f, ContinuousOn (a f) K)
    (hAdd : ∀ f g z, z ∈ K → a (f+g) z = a f z + a g z)
    (hSmul : ∀ (t : ℝ) f z, z ∈ K → a (t • f) z = t • a f z)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ f z, z ∈ K → ‖a f z‖ ≤ C * ‖f‖) :
    ∃ T : D →L[ℝ] Lp B p μ, ∀ f, ⇑(T f) =ᵐ[μ] K.indicator (a f) := by
  classical
  let b (f : D) := K.indicator (a f)
  let u : Lp ℝ p μ := indicatorConstLp p hKm hKμ.ne 1
  have hMeas (f : D) : AEStronglyMeasurable (b f) μ :=
    (aestronglyMeasurable_indicator_iff hKm).2 ((hCont f).aestronglyMeasurable_of_isCompact hK hKm)
  have hBound' (f : D) (z : α) :
      ‖b f z‖ ≤ ‖K.indicator (fun _ ↦ C * ‖f‖) z‖ := by
    by_cases hz : z ∈ K
    · simpa only [b,indicator_of_mem hz,Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))]
        using hBound f z hz
    · simp only [b,indicator_of_notMem hz,norm_zero,le_refl]
  have hMem (f : D) : MemLp (b f) p μ :=
    (memLp_indicator_const p hKm.nullMeasurableSet (C * ‖f‖) (Or.inr hKμ.ne)).mono
      (hMeas f) (Eventually.of_forall (hBound' f))
  let c (f : D) : Lp B p μ := (hMem f).toLp (b f)
  have hRead (f : D) : ⇑(c f) =ᵐ[μ] b f := (hMem f).coeFn_toLp
  have hU : ⇑u =ᵐ[μ] K.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
  let L : D →ₗ[ℝ] Lp B p μ :=
    { toFun := c
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [hRead (f+g),hRead f,hRead g,Lp.coeFn_add (c f) (c g)] with z hz hzf hzg hzAdd
        rw [hz,hzAdd,Pi.add_apply,hzf,hzg]
        by_cases hKz : z ∈ K
        · simp only [b,indicator_of_mem hKz,hAdd f g z hKz]
        · simp only [b,indicator_of_notMem hKz,zero_add]
      map_smul' := fun t f ↦ by
        apply Lp.ext
        filter_upwards [hRead (t • f),hRead f,Lp.coeFn_smul t (c f)] with z hz hzf hzSmul
        change c (t • f) z = (t • c f) z
        rw [hz,hzSmul,Pi.smul_apply,hzf]
        by_cases hKz : z ∈ K
        · simp only [b,indicator_of_mem hKz,hSmul t f z hKz]
        · simp only [b,indicator_of_notMem hKz,smul_zero] }
  have hOp (f : D) : ‖L f‖ ≤ (C * ‖u‖) * ‖f‖ := by
    have h : ‖c f‖ ≤ ‖(C * ‖f‖) • u‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hRead f,Lp.coeFn_smul (C * ‖f‖) u,hU] with z hz hzSmul hzU
      rw [hz,hzSmul,Pi.smul_apply,hzU]
      by_cases hzK : z ∈ K
      · simp only [indicator_of_mem hzK,smul_eq_mul,mul_one]
        exact (hBound' f z).trans_eq (by rw [indicator_of_mem hzK])
      · simp only [b,indicator_of_notMem hzK,smul_zero,norm_zero,le_refl]
    change ‖c f‖ ≤ _
    refine h.trans_eq ?_
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))]
    ring
  exact ⟨L.mkContinuous (C * ‖u‖) hOp,hRead⟩

end JainFirst.Floer.V5.Native

