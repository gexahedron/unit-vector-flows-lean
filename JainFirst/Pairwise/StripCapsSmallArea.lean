module

public import JainFirst.StripCapsChart
import all JainFirst.StripCapsChart
import all JainFirst.StripCapsRadial
import all JainFirst.StripEndEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Small cap areas from small values and bounded slice energy

Endpoint flattening preserves the radial action exactly. Consequently the
actual smooth radial caps have area bounded by their radius times one plus
the squared-speed integral of the original slice. Uniform derivative decay,
a spectral gap, and transverse boundary planes are unnecessary for this
estimate. The same estimate transports through a Darboux chart.
-/

public noncomputable section

open Filter Manifold MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace JainFirst

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "T" => Icc (0 : ℝ) 1

/-- The radial action may be computed with the derivative within the closed
interval. Endpoint derivative conventions do not affect its integral. -/
theorem stripSliceAction_eq_integral_derivWithin (σ : SymplecticForm V)
    {v : ℝ → V} :
    stripSliceAction σ v = (1 / 2) * ∫ t in T, σ (v t) (derivWithin v T t) := by
  unfold stripSliceAction
  congr 1
  rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

variable [FiniteDimensional ℝ V]

/-- Flattening the two endpoints changes neither the radial action nor the
area of the radial cap. -/
theorem stripSliceAction_stripCapReparam (σ : SymplecticForm V)
    {v : ℝ → V} (hv : ContDiffOn ℝ 1 v T) :
    stripSliceAction σ (stripCapReparam v) = stripSliceAction σ v := by
  let B := σ.toBilinForm.toContinuousBilinearMap
  let g : ℝ → ℝ := fun t ↦ B (v t) (derivWithin v T t)
  have hg : ContinuousOn g T :=
    ((continuousOn_const (c := B)).clm_apply hv.continuousOn).clm_apply
      (hv.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
  have hχ (t : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
    (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero t).hasDerivAt
  have hsub : Real.smoothTransition '' uIcc (0 : ℝ) 1 ⊆ T := by
    rintro _ ⟨t, _, rfl⟩
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hchange := intervalIntegral.integral_comp_mul_deriv'
    (a := (0 : ℝ)) (b := 1) (g := g) (fun t _ ↦ hχ t)
    (Real.smoothTransition.contDiff.continuous_deriv (n := 1) le_rfl).continuousOn
    (hg.mono hsub)
  have heq (t : ℝ) : σ (stripCapReparam v t) (deriv (stripCapReparam v) t) =
      (g ∘ Real.smoothTransition) t * deriv Real.smoothTransition t := by
    rw [(hasDerivAt_stripCapReparam hv t).deriv]
    change B (v (Real.smoothTransition t))
      (deriv Real.smoothTransition t • derivWithin v T (Real.smoothTransition t)) = _
    simp [g, map_smul, smul_eq_mul, mul_comm]
  rw [stripSliceAction_eq_integral_derivWithin σ (v := v)]
  unfold stripSliceAction
  simp_rw [heq]
  congr 1
  have h := hchange
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one] at h
  simpa only [intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, g, B, LinearMap.toContinuousBilinearMap_apply] using h

/-- A radius bound and the squared-speed integral bound the radial action.
No bound on the pointwise derivative is required. -/
theorem abs_stripSliceAction_le_radius_mul_speedSq (σ : SymplecticForm V)
    {v : ℝ → V} (hv : ContDiffOn ℝ 1 v T) {r : ℝ} (hr : 0 ≤ r)
    (hval : ∀ t ∈ T, ‖v t‖ ≤ r) :
    |stripSliceAction σ v| ≤ (‖σ.toBilinForm.toContinuousBilinearMap‖ / 4) * r *
      (1 + ∫ t in T, ‖derivWithin v T t‖ ^ 2) := by
  let B := σ.toBilinForm.toContinuousBilinearMap
  have hder := hv.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hf : IntegrableOn (fun t ↦ B (v t) (derivWithin v T t)) T :=
    (((continuousOn_const (c := B)).clm_apply hv.continuousOn).clm_apply hder).integrableOn_Icc
  have hg : IntegrableOn (fun t ↦ (‖B‖ * r / 2) * (1 + ‖derivWithin v T t‖ ^ 2)) T :=
    ((continuousOn_const.add (hder.norm.pow 2)).const_mul _).integrableOn_Icc
  have hpoint (t : ℝ) (ht : t ∈ T) :
      ‖B (v t) (derivWithin v T t)‖ ≤ (‖B‖ * r / 2) * (1 + ‖derivWithin v T t‖ ^ 2) := by
    have hb := (B.le_opNorm₂ (v t) (derivWithin v T t)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hval t ht) (norm_nonneg B)) (norm_nonneg _))
    have hsq := sq_nonneg (‖derivWithin v T t‖ - 1)
    have hm := mul_nonneg (mul_nonneg (norm_nonneg B) hr) hsq
    nlinarith only [hb, hm]
  have hI := setIntegral_mono_on hf.norm hg measurableSet_Icc hpoint
  have hq : IntegrableOn (fun t ↦ ‖derivWithin v T t‖ ^ 2) T :=
    (hder.norm.pow 2).integrableOn_Icc
  rw [integral_const_mul, integral_add (f := fun _ : ℝ ↦ (1 : ℝ))
    (g := fun t ↦ ‖derivWithin v T t‖ ^ 2) (integrableOn_const (by simp)) hq] at hI
  simp only [integral_const, Measure.restrict_apply_univ, Measure.real,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, mul_one] at hI
  rw [stripSliceAction_eq_integral_derivWithin σ, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hnorm := norm_integral_le_integral_norm
    (f := fun t ↦ B (v t) (derivWithin v T t)) (μ := volume.restrict T)
  change (1 / 2) * |∫ t in T, B (v t) (derivWithin v T t)| ≤ _
  rw [← Real.norm_eq_abs]
  have h := mul_le_mul_of_nonneg_left (hnorm.trans hI) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simpa only [B] using h.trans_eq (by ring)


/-- The existing smooth radial cap satisfies a radius-times-slice-energy bound. -/
theorem abs_integral_stripCapRadial_le_radius_mul_speedSq
    (σ : SymplecticForm V) {v : ℝ → V} (hv : ContDiffOn ℝ 2 v T)
    {r : ℝ} (hr : 0 ≤ r) (hval : ∀ t ∈ T, ‖v t‖ ≤ r) :
    |∫ z in T ×ˢ T, stripAreaDensity σ (stripCapRadial v) z| ≤
      (‖σ.toBilinForm.toContinuousBilinearMap‖ / 4) * r *
        (1 + ∫ t in T, ‖derivWithin v T t‖ ^ 2) := by
  rw [integral_stripCapRadial_eq_stripSliceAction hv,
    stripSliceAction_stripCapReparam σ (hv.of_le (by norm_num))]
  exact abs_stripSliceAction_le_radius_mul_speedSq σ (hv.of_le (by norm_num)) hr hval

/-- Small values and a bounded squared-speed integral make the actual radial
cap areas tend to zero along an arbitrary filter. -/
theorem tendsto_integral_stripCapRadial_zero_of_radius_speedSq
    {α : Type*} {l : Filter α} {σ : SymplecticForm V}
    {v : α → ℝ → V} {r : α → ℝ} {C : ℝ}
    (hv : ∀ᶠ i in l, ContDiffOn ℝ 2 (v i) T)
    (hr : ∀ᶠ i in l, 0 ≤ r i) (hlim : Tendsto r l (𝓝 0))
    (hval : ∀ᶠ i in l, ∀ t ∈ T, ‖v i t‖ ≤ r i)
    (hbound : ∀ᶠ i in l, (∫ t in T, ‖derivWithin (v i) T t‖ ^ 2) ≤ C) :
    Tendsto (fun i ↦ ∫ z in T ×ˢ T, stripAreaDensity σ (stripCapRadial (v i)) z)
      l (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun i ↦
    (‖σ.toBilinForm.toContinuousBilinearMap‖ / 4) * r i * (1 + C))
  · filter_upwards [hv, hr, hval, hbound] with i hvi hri hvali hbi
    rw [Real.norm_eq_abs]
    exact (abs_integral_stripCapRadial_le_radius_mul_speedSq σ hvi hri hvali).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hbi) (by positivity))
  · simpa only [mul_zero, zero_mul] using (hlim.const_mul
      (‖σ.toBilinForm.toContinuousBilinearMap‖ / 4)).mul_const (1 + C)


section Chart

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "S" => Set.prod (univ : Set ℝ) T

/-- The area estimate applies to the actual manifold cap in a Darboux chart. -/
theorem abs_integral_stripChartCap_le_radius_mul_speedSq
    {form : SmoothTwoForm I M} {σ : SymplecticForm V}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (hform : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σ (mfderiv I 𝓘(ℝ, V) ψ y v) (mfderiv I 𝓘(ℝ, V) ψ y w))
    {u : ℝ × ℝ → M} {a r R : ℝ} (hu : ContMDiffOn P I 2 u S)
    (hψ : ∀ t ∈ T, u (a, t) ∈ ψ.source)
    (hball : Metric.ball (0 : V) R ⊆ ψ.target)
    (hr : 0 ≤ r) (hrR : r < R)
    (hval : ∀ t ∈ T, ‖ψ (u (a, t))‖ ≤ r) :
    |∫ z in unitSquare, planeAreaDensity form.val (stripChartCap ψ u a) z| ≤
      (‖σ.toBilinForm.toContinuousBilinearMap‖ / 4) * r *
        (1 + ∫ t in T, ‖derivWithin (stripCapSlice ψ u a) T t‖ ^ 2) := by
  rw [integral_planeAreaDensity_stripChartCap ψ hform
    (hu.of_le (by norm_num)) hψ hball (fun t ht ↦ (hval t ht).trans_lt hrR)]
  exact abs_integral_stripCapRadial_le_radius_mul_speedSq σ
    (contDiffOn_stripCapSlice (by norm_num) ψ hu hψ) hr hval

/-- Uniformly small chart values and a bounded squared-speed integral imply
that the areas of the actual manifold caps tend to zero. -/
theorem tendsto_integral_stripChartCap_zero_of_radius_speedSq
    {α : Type*} {l : Filter α} {a ε : α → ℝ} {C : ℝ}
    {form : SmoothTwoForm I M} {σ : SymplecticForm V}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (hcentre : (0 : V) ∈ ψ.target)
    (hform : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σ (mfderiv I 𝓘(ℝ, V) ψ y v) (mfderiv I 𝓘(ℝ, V) ψ y w))
    {u : ℝ × ℝ → M} (hu : ContMDiffOn P I 2 u S)
    (hlim : Tendsto ε l (𝓝 0))
    (hcoord : ∀ᶠ i in l, ∀ t ∈ T,
      u (a i, t) ∈ ψ.source ∧ ‖ψ (u (a i, t))‖ ≤ ε i)
    (hbound : ∀ᶠ i in l,
      (∫ t in T, ‖derivWithin (stripCapSlice ψ u (a i)) T t‖ ^ 2) ≤ C) :
    Tendsto (fun i ↦ ∫ z in unitSquare,
      planeAreaDensity form.val (stripChartCap ψ u (a i)) z) l (𝓝 0) := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (ψ.open_target.mem_nhds hcentre)
  have heq : (fun i ↦ ∫ z in unitSquare,
      planeAreaDensity form.val (stripChartCap ψ u (a i)) z) =ᶠ[l]
      (fun i ↦ ∫ z in T ×ˢ T,
        stripAreaDensity σ (stripCapRadial (stripCapSlice ψ u (a i))) z) := by
    filter_upwards [hcoord, hlim.eventually (gt_mem_nhds hR)] with i hi hiR
    exact integral_planeAreaDensity_stripChartCap ψ hform (hu.of_le (by norm_num))
      (fun t ht ↦ (hi t ht).1) hball (fun t ht ↦ ((hi t ht).2).trans_lt hiR)
  apply (tendsto_congr' heq).mpr
  apply tendsto_integral_stripCapRadial_zero_of_radius_speedSq
    (r := ε) (C := C) _ _ hlim _ hbound
  · filter_upwards [hcoord] with i hi
    exact contDiffOn_stripCapSlice (by norm_num) ψ hu (fun t ht ↦ (hi t ht).1)
  · filter_upwards [hcoord] with i hi
    exact (norm_nonneg _).trans (hi 0 ⟨le_rfl, zero_le_one⟩).2
  · filter_upwards [hcoord] with i hi
    exact fun t ht ↦ (hi t ht).2

end Chart

end JainFirst
