module

public import JainFirst.StripGluingSobolev
public import TauCeti.Analysis.Sobolev.Trace.Estimate
public import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.MeasureTheory.Function.Lp.AeMem
import TauCeti.MeasureTheory.Function.Lp.Norm
import all JainFirst.StripGluingSobolev

/-!
# Fourth-power traces on the transverse strip completion

The native exponent is four. The finite-interval trace estimate applied to the
squared norm gives a fourth-power estimate for both edges of the strip. It
extends to the existing completed strip domain, with operator norm at most two.
Closed real boundary planes contain the completed traces almost everywhere.

This construction uses the actual smooth boundary test sections and their jet
norm. No trace or extension theorem is a premise of the completed construction.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal Topology

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (F₀ F₁ : Submodule ℝ V)

private theorem fourth_trace_slice_inner {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {ξ : ℝ × ℝ → W} (hξ : ContDiff ℝ 1 ξ) (s : ℝ) :
    ‖ξ (s, 0)‖ ^ 4 + ‖ξ (s, 1)‖ ^ 4 ≤
      ∫ t in Icc (0 : ℝ) 1, 7 * ‖jet ξ (s, t)‖ ^ 4 := by
  let g : ℝ → ℝ := fun t ↦ ‖ξ (s, t)‖ ^ 2
  have hg : ContDiff ℝ 1 (fun t : ℝ ↦ ξ (s, t)) :=
    hξ.comp (contDiff_const.prodMk contDiff_id)
  have hd (t : ℝ) : deriv g t =
      2 * inner ℝ (ξ (s, t)) (fderiv ℝ ξ (s, t) (0, 1)) :=
    (hasDerivAt_slice_right (hξ.differentiable one_ne_zero (s, t))).norm_sq.deriv
  have h := norm_sq_add_norm_sq_le_integral_norm_sq_add_norm_deriv_sq
    (g := g) (fun t _ ↦ (hg.norm_sq (𝕜 := ℝ)).contDiffAt) zero_lt_one
  change ‖g 0‖ ^ 2 + ‖g 1‖ ^ 2 ≤ _ at h
  simp only [g, Real.norm_eq_abs, abs_pow, abs_norm, ← pow_mul] at h
  norm_num only [div_one, sub_zero, Nat.reduceMul] at h
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at h
  refine h.trans (setIntegral_mono_on ?_ ?_ measurableSet_Icc fun t _ ↦ ?_)
  · have hdc : Continuous (deriv g) :=
      (hg.norm_sq (𝕜 := ℝ)).continuous_deriv le_rfl
    exact Continuous.integrableOn_Icc (μ := volume) (by fun_prop)
  · exact ((continuous_jet hξ).comp
      (continuous_const.prodMk continuous_id) |>.norm.pow 4 |>.const_mul 7).integrableOn_Icc
  · rw [hd, sq_abs]
    have hv := norm_le_norm_jet ξ (s, t)
    have hw := norm_fderiv_zero_one_le_norm_jet ξ (s, t)
    have hi : |inner ℝ (ξ (s, t)) (fderiv ℝ ξ (s, t) (0, 1))| ≤
        ‖jet ξ (s, t)‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans (by
        simpa only [pow_two] using mul_le_mul hv hw (norm_nonneg _) (norm_nonneg _))
    have hsq := sq_le_sq₀ (abs_nonneg _) (sq_nonneg ‖jet ξ (s, t)‖) |>.2 hi
    have hv4 := pow_le_pow_left₀ (norm_nonneg _) hv 4
    simp only [sq_abs] at hsq
    nlinarith [sq_nonneg ‖jet ξ (s, t)‖]

private theorem fourth_trace_slice {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) (s : ℝ) :
    ‖ξ (s, 0)‖ ^ 4 + ‖ξ (s, 1)‖ ^ 4 ≤
      ∫ t in Icc (0 : ℝ) 1, 14 * ‖jet ξ (s, t)‖ ^ 4 := by
  have hpoint (c : ℝ) (hc : c = 0 ∨ c = 1) :
      ‖ξ (s, c)‖ ^ 4 ≤ ∫ t in Icc (0 : ℝ) 1, 7 * ‖jet ξ (s, t)‖ ^ 4 := by
    obtain ⟨f, hf, hfv⟩ := exists_dual_vector'' ℝ (ξ (s, c))
    have hcomp : ContDiff ℝ 1 (f ∘ ξ) := f.contDiff.comp hξ
    have h := fourth_trace_slice_inner hcomp s
    have hjet (z : ℝ × ℝ) : ‖jet (f ∘ ξ) z‖ ≤ ‖jet ξ z‖ := by
      have hd := f.fderiv_comp_left (hξ.differentiable one_ne_zero z)
      simp only [jet_apply, hd, ContinuousLinearMap.comp_apply, Function.comp_apply,
        Prod.norm_def]
      have hbound (v : V) : ‖f v‖ ≤ ‖v‖ :=
        (f.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hf)
      exact max_le_max (hbound _) (max_le_max (hbound _) (hbound _))
    have hmono : (∫ t in Icc (0 : ℝ) 1, 7 * ‖jet (f ∘ ξ) (s, t)‖ ^ 4) ≤
        ∫ t in Icc (0 : ℝ) 1, 7 * ‖jet ξ (s, t)‖ ^ 4 := by
      apply setIntegral_mono_on
        (Continuous.integrableOn_Icc (μ := volume) (by
          exact ((continuous_jet hcomp).comp
            (continuous_const.prodMk continuous_id) |>.norm.pow 4).const_mul 7))
        (Continuous.integrableOn_Icc (μ := volume) (by
          exact ((continuous_jet hξ).comp
            (continuous_const.prodMk continuous_id) |>.norm.pow 4).const_mul 7))
        measurableSet_Icc
      intro t _
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hjet (s, t)) 4) (by norm_num)
    have hvalue : ‖(f ∘ ξ) (s, c)‖ ^ 4 ≤
        ‖(f ∘ ξ) (s, 0)‖ ^ 4 + ‖(f ∘ ξ) (s, 1)‖ ^ 4 := by
      rcases hc with rfl | rfl
      · exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) 4)
      · exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) 4)
    have he : ‖(f ∘ ξ) (s, c)‖ = ‖ξ (s, c)‖ := by
      simp [Function.comp_apply, hfv]
    rw [he] at hvalue
    exact hvalue.trans (h.trans hmono)
  have h₀ := hpoint 0 (Or.inl rfl)
  have h₁ := hpoint 1 (Or.inr rfl)
  rw [integral_const_mul] at h₀ h₁ ⊢
  linarith

private def traceFourTest : testSection F₀ F₁ →ₗ[ℝ]
    Lp V 4 (volume : Measure ℝ) × Lp V 4 (volume : Measure ℝ) where
  toFun ξ := ((memLp_slice ξ.2 0).toLp _, (memLp_slice ξ.2 1).toLp _)
  map_add' ξ η := by
    apply Prod.ext <;> simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add,
      ← MemLp.toLp_add] <;> apply MemLp.toLp_congr <;> exact ae_of_all _ fun _ ↦ rfl
  map_smul' c ξ := by
    apply Prod.ext <;> simp only [SetLike.val_smul, RingHom.id_apply, Prod.smul_fst,
      Prod.smul_snd, ← MemLp.toLp_const_smul] <;>
      apply MemLp.toLp_congr <;> exact ae_of_all _ fun _ ↦ rfl

private theorem integral_norm_four {α W : Type*} [MeasurableSpace α]
    [NormedAddCommGroup W] {μ : Measure α} (f : Lp W 4 μ) :
    ∫ x, ‖f x‖ ^ 4 ∂μ = ‖f‖ ^ 4 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    Lp.integral_norm_rpow_eq_norm_rpow (by norm_num) (by norm_num) f

private theorem integral_norm_four_toLp {α W : Type*} [MeasurableSpace α]
    [NormedAddCommGroup W] {μ : Measure α} {f : α → W} (hf : MemLp f 4 μ) :
    ∫ x, ‖f x‖ ^ 4 ∂μ = ‖hf.toLp f‖ ^ 4 := by
  rw [← integral_norm_four]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ h ↦ by simp only [h])

private theorem norm_traceFourTest_le (ξ : testSection F₀ F₁) :
    ‖traceFourTest F₀ F₁ ξ‖ ≤ 2 * ‖StripGluing.Sobolev.toW1p F₀ F₁ 4 ξ‖ := by
  have hj := StripGluing.Sobolev.memLp_testJet F₀ F₁ 4 ξ
  have h₀ := memLp_slice ξ.2 0 (p := 4)
  have h₁ := memLp_slice ξ.2 1 (p := 4)
  have hi : Integrable (fun z ↦ 14 * ‖jet (ξ : ℝ × ℝ → V) z‖ ^ 4) stripMeasure :=
    (hj.integrable_norm_pow (by norm_num)).const_mul 14
  have hfour : ‖h₀.toLp _‖ ^ 4 + ‖h₁.toLp _‖ ^ 4 ≤
      14 * ‖StripGluing.Sobolev.toW1p F₀ F₁ 4 ξ‖ ^ 4 := by
    rw [← integral_norm_four_toLp h₀, ← integral_norm_four_toLp h₁,
      ← integral_add (h₀.integrable_norm_pow (by norm_num))
        (h₁.integrable_norm_pow (by norm_num))]
    change _ ≤ 14 * ‖StripGluing.Sobolev.testJet F₀ F₁ 4 ξ‖ ^ 4
    rw [StripGluing.Sobolev.testJet_apply, ← integral_norm_four_toLp hj,
      ← integral_const_mul]
    rw [stripMeasure_eq_prod] at hi ⊢
    rw [integral_prod _ hi]
    exact integral_mono ((h₀.integrable_norm_pow (by norm_num)).add
      (h₁.integrable_norm_pow (by norm_num))) hi.integral_prod_left
      (fourth_trace_slice (contDiff_one_of_mem_testSection ξ.2))
  have hle (a : ℝ) (ha : 0 ≤ a)
      (h : a ^ 4 ≤ 14 * ‖StripGluing.Sobolev.toW1p F₀ F₁ 4 ξ‖ ^ 4) :
      a ≤ 2 * ‖StripGluing.Sobolev.toW1p F₀ F₁ 4 ξ‖ := by
    apply (pow_le_pow_iff_left₀ ha (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1
    nlinarith [pow_nonneg (norm_nonneg
      (StripGluing.Sobolev.toW1p F₀ F₁ 4 ξ)) 4]
  change max ‖h₀.toLp _‖ ‖h₁.toLp _‖ ≤ _
  exact max_le (hle _ (norm_nonneg _) (by nlinarith [pow_nonneg (norm_nonneg (h₁.toLp _)) 4]))
    (hle _ (norm_nonneg _) (by nlinarith [pow_nonneg (norm_nonneg (h₀.toLp _)) 4]))

variable [CompleteSpace V]

/-- The two `L⁴` edge traces of the existing completed strip Sobolev domain. -/
def stripTraceFour : StripGluing.Sobolev.W1p F₀ F₁ 4 →L[ℝ]
    Lp V 4 (volume : Measure ℝ) × Lp V 4 (volume : Measure ℝ) :=
  (traceFourTest F₀ F₁).extendOfNorm (StripGluing.Sobolev.toW1p F₀ F₁ 4)

/-- The completed trace agrees with both actual boundary restrictions on smooth sections. -/
theorem stripTraceFour_toW1p (ξ : testSection F₀ F₁) :
    stripTraceFour F₀ F₁ (StripGluing.Sobolev.toW1p F₀ F₁ 4 ξ) =
      ((memLp_slice ξ.2 0 (p := 4)).toLp _,
        (memLp_slice ξ.2 1 (p := 4)).toLp _) :=
  LinearMap.extendOfNorm_eq (f := traceFourTest F₀ F₁)
    (e := StripGluing.Sobolev.toW1p F₀ F₁ 4)
    (StripGluing.Sobolev.denseRange_toW1p F₀ F₁ 4) ⟨2, norm_traceFourTest_le F₀ F₁⟩ ξ

/-- The fourth-power trace has a uniform bound independent of longitudinal position. -/
theorem norm_stripTraceFour_le (x : StripGluing.Sobolev.W1p F₀ F₁ 4) :
    ‖stripTraceFour F₀ F₁ x‖ ≤ 2 * ‖x‖ :=
  LinearMap.norm_extendOfNorm_apply_le (f := traceFourTest F₀ F₁)
    (e := StripGluing.Sobolev.toW1p F₀ F₁ 4)
    (StripGluing.Sobolev.denseRange_toW1p F₀ F₁ 4) 2 (norm_traceFourTest_le F₀ F₁) x

/-- The lower trace of every completed section satisfies its closed real boundary condition. -/
theorem ae_stripTraceFour_fst_mem (hF₀ : IsClosed (F₀ : Set V))
    (x : StripGluing.Sobolev.W1p F₀ F₁ 4) :
    ∀ᵐ s, (stripTraceFour F₀ F₁ x).1 s ∈ F₀ := by
  refine (StripGluing.Sobolev.denseRange_toW1p F₀ F₁ 4).induction_on x
    ((Lp.isClosed_setOf_ae_mem hF₀).preimage
      (continuous_fst.comp (stripTraceFour F₀ F₁).continuous)) ?_
  intro ξ
  rw [stripTraceFour_toW1p]
  filter_upwards [(memLp_slice ξ.2 0 (p := 4)).coeFn_toLp] with s hs
  rw [hs]
  exact (mem_testSection_iff.1 ξ.2).2.1 s

/-- The upper trace of every completed section satisfies its closed real boundary condition. -/
theorem ae_stripTraceFour_snd_mem (hF₁ : IsClosed (F₁ : Set V))
    (x : StripGluing.Sobolev.W1p F₀ F₁ 4) :
    ∀ᵐ s, (stripTraceFour F₀ F₁ x).2 s ∈ F₁ := by
  refine (StripGluing.Sobolev.denseRange_toW1p F₀ F₁ 4).induction_on x
    ((Lp.isClosed_setOf_ae_mem hF₁).preimage
      (continuous_snd.comp (stripTraceFour F₀ F₁).continuous)) ?_
  intro ξ
  rw [stripTraceFour_toW1p]
  filter_upwards [(memLp_slice ξ.2 1 (p := 4)).coeFn_toLp] with s hs
  rw [hs]
  exact (mem_testSection_iff.1 ξ.2).2.2.1 s

end JainFirst.Floer.V5.Native
