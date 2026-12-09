module

public import JainFirst.Native.CompactnessEnergy
public import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
import all JainFirst.Native.CompactnessEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Curvature bounds and no curvature loss on compact targets

The Hamiltonian coefficients of actual polygon data extend smoothly by zero from their
compact interior support. Joint curvature regularity and compactness of the target give
a map-independent bound. Dominated convergence then proves preservation of signed and
absolute curvature integrals under convergence off any countable source set. Shrinking
source regions carry no curvature, uniformly over arbitrary maps.

These statements apply to compact monotone targets and `(S²)^N`; neither monotonicity nor
Morse data is needed. The proof generalizes `Floer/V5/Native/Compactness2Curvature.lean`.
All constants are for a fixed marked domain and its actual perturbation. Uniform control
over degenerating domain families and extraction of a stable building remain open.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace JainFirst.NativeCompactness

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : Floer.PolygonDomain n} {form : SmoothTwoForm I M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem coefficient_extension {f : ℂ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (uncurry f) (d.surface ×ˢ univ))
    {C : Set ℂ} (hC : IsCompact C) (hCsub : C ⊆ Floer.openDisc)
    (hzero : ∀ z ∈ Floer.openDisc, z ∉ C → ∀ p, f z p = 0) :
    ∃ q : ℂ → M → ℝ, ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (uncurry q) ∧
      (∀ z ∈ Floer.openDisc, q z = f z) ∧ ∀ z ∉ C, q z = 0 := by
  classical
  let q := fun z p ↦ if z ∈ Floer.openDisc then f z p else 0
  have hqzero : ∀ z ∉ C, q z = 0 := by
    intro z hz
    funext p
    by_cases hu : z ∈ Floer.openDisc
    · simpa only [q, ite_eq_left hu, Pi.zero_apply] using hzero z hu hz p
    · simp only [q, ite_eq_right hu, Pi.zero_apply]
  refine ⟨q, ?_, fun z hz ↦ funext fun _ ↦ ite_eq_left hz, hqzero⟩
  rintro ⟨z, p⟩
  by_cases hz : z ∈ Floer.openDisc
  · have hU : Floer.openDisc ×ˢ (univ : Set M) ∈ 𝓝 (z, p) :=
      (isOpen_ball.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩
    have hsub : Floer.openDisc ×ˢ (univ : Set M) ⊆ d.surface ×ˢ univ :=
      prod_mono (openDisc_subset_surface d) Subset.rfl
    exact ((hf.mono hsub).contMDiffAt hU).congr_of_eventuallyEq
      (eventually_of_mem hU fun a ha ↦ ite_eq_left ha.1)
  · have hzC : z ∉ C := fun hc ↦ hz (hCsub hc)
    have hU : Cᶜ ×ˢ (univ : Set M) ∈ 𝓝 (z, p) :=
      (hC.isClosed.isOpen_compl.prod isOpen_univ).mem_nhds ⟨hzC, mem_univ _⟩
    exact contMDiffAt_const.congr_of_eventuallyEq
      (eventually_of_mem hU fun a ha ↦ congrFun (hqzero a.1 ha.1) a.2)

omit [FiniteDimensional ℝ E] in
private theorem curvature_realCoordinates {s t : ℂ → M → ℝ}
    (hs : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (uncurry s))
    (ht : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (uncurry t)) (z : ℂ) (p : M) :
    form.hamiltonianCurvature (fun r ↦ s (Complex.equivRealProdCLM.symm r))
        (fun r ↦ t (Complex.equivRealProdCLM.symm r)) (Complex.equivRealProdCLM z) p =
      fderiv ℝ (fun w ↦ t w p) z 1 - fderiv ℝ (fun w ↦ s w p) z Complex.I -
        form.eval₂ p (form.hamiltonianVectorField (s z) p)
          (form.hamiltonianVectorField (t z) p) := by
  have hd (f : ℂ → M → ℝ)
      (hf : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (uncurry f)) :
      DifferentiableAt ℝ (fun w ↦ f w p) z := by
    have hf' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (fun w ↦ f w p) :=
      hf.comp (contMDiff_id.prodMk (contMDiff_const (c := p)))
    exact (hf'.mdifferentiable (by simp) z).differentiableAt
  rw [SmoothTwoForm.hamiltonianCurvature_def]
  have hs' := (hd s hs).hasFDerivAt.comp (Complex.equivRealProdCLM z)
    Complex.equivRealProdCLM.symm.hasFDerivAt
  have ht' := (hd t ht).hasFDerivAt.comp (Complex.equivRealProdCLM z)
    Complex.equivRealProdCLM.symm.hasFDerivAt
  simp only [ContinuousLinearEquiv.symm_apply_apply, Function.comp_def] at hs' ht' ⊢
  rw [hs'.fderiv, ht'.fderiv]
  simp only [ContinuousLinearMap.comp_apply, SmoothTwoForm.poissonBracket_def,
    stdComplexLineReal, stdComplexLineImag]
  rfl

private theorem continuous_extended_curvature (hω : form.IsNondegenerate)
    {s t : ℂ → M → ℝ}
    (hs : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (uncurry s))
    (ht : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (uncurry t)) :
    Continuous (fun a : ℂ × M ↦ form.hamiltonianCurvature
      (fun r ↦ s (Complex.equivRealProdCLM.symm r))
      (fun r ↦ t (Complex.equivRealProdCLM.symm r)) (Complex.equivRealProdCLM a.1) a.2) := by
  have hcoord : ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)).prod I)
      (𝓘(ℝ, ℂ).prod I) ∞ (fun a : (ℝ × (ℝ × ℝ)) × M ↦
        (Complex.equivRealProdCLM.symm a.1.2, a.2)) :=
    (Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
      contMDiff_fst.snd).prodMk contMDiff_snd
  have hc := (hω.contMDiff_hamiltonianCurvature_family (J := 𝓘(ℝ)) (n := 0) (by simp)
    (Ks := fun _ r ↦ s (Complex.equivRealProdCLM.symm r))
    (Kt := fun _ r ↦ t (Complex.equivRealProdCLM.symm r))
    ((hs.comp hcoord).of_le (by simp)) ((ht.comp hcoord).of_le (by simp))).continuous
  exact hc.comp (((continuous_const (y := (0 : ℝ))).prodMk
    (Complex.equivRealProdCLM.continuous.comp continuous_fst)).prodMk continuous_snd)

/-- Compact interior support gives a continuous extension of the literal curvature. -/
theorem exists_continuous_curvature_extension (D : Floer.PolygonData d form)
    (hω : form.IsNondegenerate) (hK : InteriorSupport D) :
    ∃ R : ℂ × M → ℝ, Continuous R ∧
      ∀ z ∈ Floer.openDisc, ∀ p, R (z, p) = curvature D z p := by
  obtain ⟨C, hC, hCsub, hzero⟩ := hK
  obtain ⟨s, hs, hsEq, -⟩ := coefficient_extension D.smoothReal hC hCsub
    (fun z hz hc p ↦ (hzero z hz hc p).1)
  obtain ⟨t, ht, htEq, -⟩ := coefficient_extension D.smoothImag hC hCsub
    (fun z hz hc p ↦ (hzero z hz hc p).2)
  refine ⟨_, continuous_extended_curvature hω hs ht, fun z hz p ↦ ?_⟩
  rw [curvature_realCoordinates hs ht, curvature]
  have hsG : (fun w ↦ s w p) =ᶠ[𝓝 z] fun w ↦ D.hamiltonianReal w p :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ congrFun (hsEq w hw) p
  have htG : (fun w ↦ t w p) =ᶠ[𝓝 z] fun w ↦ D.hamiltonianImag w p :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ congrFun (htEq w hw) p
  rw [hsG.fderiv_eq, htG.fderiv_eq, hsEq z hz, htEq z hz]

variable [CompactSpace M]

/-- Compactness of the target gives one curvature bound for all maps on a fixed domain. -/
theorem exists_curvature_bound (D : Floer.PolygonData d form)
    (hω : form.IsNondegenerate) (hK : InteriorSupport D) :
    ∃ B > (0 : ℝ), ∀ z ∈ Floer.openDisc, ∀ p, |curvature D z p| ≤ B := by
  obtain ⟨R, hR, hEq⟩ := exists_continuous_curvature_extension D hω hK
  have hcompact := (isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_univ : IsCompact (univ : Set M))
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hR.continuousOn
  refine ⟨max B 0 + 1, by positivity, fun z hz p ↦ ?_⟩
  rw [← hEq z hz p, ← Real.norm_eq_abs]
  exact (hB (z, p) ⟨ball_subset_closedBall hz, mem_univ _⟩).trans
    ((le_max_left B 0).trans (le_add_of_nonneg_right zero_le_one))

/-- The curvature integral is defined for any continuous map, independently of its PDE. -/
theorem curvature_integrable (D : Floer.PolygonData d form)
    (hω : form.IsNondegenerate) (hK : InteriorSupport D) {u : ℂ → M}
    (hu : ContinuousOn u Floer.openDisc) :
    IntegrableOn (fun z ↦ curvature D z (u z)) Floer.openDisc := by
  obtain ⟨R, hR, hEq⟩ := exists_continuous_curvature_extension D hω hK
  obtain ⟨B, -, hB⟩ := exists_curvature_bound D hω hK
  have hc : ContinuousOn (fun z ↦ curvature D z (u z)) Floer.openDisc :=
    (hR.comp_continuousOn (continuousOn_id.prodMk hu)).congr
      (fun z hz ↦ (hEq z hz (u z)).symm)
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict Floer.openDisc) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (isBounded_ball.measure_lt_top : volume Floer.openDisc < ⊤)⟩
  exact (integrable_const B).mono' (hc.aestronglyMeasurable isOpen_ball.measurableSet)
    (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun z hz ↦ by
      simpa only [Real.norm_eq_abs] using hB z hz (u z))

/-- Signed and absolute curvature converge whenever the maps converge almost everywhere. -/
theorem curvature_integrals_tendsto (D : Floer.PolygonData d form)
    (hω : form.IsNondegenerate) (hK : InteriorSupport D)
    {u : ℕ → ℂ → M} {v : ℂ → M} (hu : ∀ k, ContinuousOn (u k) Floer.openDisc)
    (hlim : ∀ᵐ z ∂(volume : Measure ℂ).restrict Floer.openDisc,
      Tendsto (fun k ↦ u k z) atTop (𝓝 (v z))) :
    Tendsto (fun k ↦ ∫ z in Floer.openDisc, curvature D z (u k z)) atTop
      (𝓝 (∫ z in Floer.openDisc, curvature D z (v z))) ∧
    Tendsto (fun k ↦ ∫ z in Floer.openDisc, |curvature D z (u k z)|) atTop
      (𝓝 (∫ z in Floer.openDisc, |curvature D z (v z)|)) := by
  obtain ⟨R, hR, hEq⟩ := exists_continuous_curvature_extension D hω hK
  obtain ⟨B, -, hB⟩ := exists_curvature_bound D hω hK
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict Floer.openDisc) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (isBounded_ball.measure_lt_top : volume Floer.openDisc < ⊤)⟩
  have hpoint : ∀ᵐ z ∂(volume : Measure ℂ).restrict Floer.openDisc,
      Tendsto (fun k ↦ curvature D z (u k z)) atTop (𝓝 (curvature D z (v z))) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hlim] with z hz hzu
    have ht := (hR.tendsto (z, v z)).comp (tendsto_const_nhds.prodMk_nhds hzu)
    simpa only [Function.comp_def, hEq z hz] using ht
  have hmeas k := (curvature_integrable D hω hK (hu k)).aestronglyMeasurable
  have hbound k : ∀ᵐ z ∂(volume : Measure ℂ).restrict Floer.openDisc,
      ‖curvature D z (u k z)‖ ≤ B :=
    ae_restrict_of_forall_mem isOpen_ball.measurableSet fun z hz ↦ by
      simpa only [Real.norm_eq_abs] using hB z hz (u k z)
  refine ⟨tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    hmeas (integrable_const B) hbound hpoint, ?_⟩
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    (fun k ↦ (hmeas k).norm) (integrable_const B)
  · intro k
    simpa only [Real.norm_eq_abs, abs_abs] using hbound k
  · simpa only [Real.norm_eq_abs] using hpoint.mono fun _ ht ↦ ht.norm

/-- A countable concentration set causes no loss of signed or absolute K-curvature. -/
theorem curvature_integrals_tendsto_off_countable (D : Floer.PolygonData d form)
    (hω : form.IsNondegenerate) (hK : InteriorSupport D)
    {u : ℕ → ℂ → M} {v : ℂ → M} (hu : ∀ k, ContinuousOn (u k) Floer.openDisc)
    {Z : Set ℂ} (hZ : Z.Countable)
    (hlim : ∀ z ∈ Floer.openDisc, z ∉ Z → Tendsto (fun k ↦ u k z) atTop (𝓝 (v z))) :
    Tendsto (fun k ↦ ∫ z in Floer.openDisc, curvature D z (u k z)) atTop
      (𝓝 (∫ z in Floer.openDisc, curvature D z (v z))) ∧
    Tendsto (fun k ↦ ∫ z in Floer.openDisc, |curvature D z (u k z)|) atTop
      (𝓝 (∫ z in Floer.openDisc, |curvature D z (v z)|)) := by
  apply curvature_integrals_tendsto D hω hK hu
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
    (hZ.ae_notMem (volume : Measure ℂ)).filter_mono
      (ae_mono Measure.restrict_le_self)] with z hz hzZ
  exact hlim z hz hzZ

/-- Shrinking source regions carry no signed or absolute curvature, uniformly over maps. -/
theorem curvature_small_sets (D : Floer.PolygonData d form)
    (hω : form.IsNondegenerate) (hK : InteriorSupport D)
    (u : ℕ → ℂ → M) (S : ℕ → Set ℂ) (hS : ∀ k, S k ⊆ Floer.openDisc)
    (hvol : Tendsto (fun k ↦ volume.real (S k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ z in S k, curvature D z (u k z)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ∫ z in S k, |curvature D z (u k z)|) atTop (𝓝 0) := by
  obtain ⟨B, -, hB⟩ := exists_curvature_bound D hω hK
  have hfinite k : volume (S k) < ⊤ :=
    (measure_mono (hS k)).trans_lt isBounded_ball.measure_lt_top
  have hbound : Tendsto (fun k ↦ B * volume.real (S k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hvol.const_mul B
  constructor
  · apply squeeze_zero_norm _ hbound
    intro k
    exact norm_setIntegral_le_of_norm_le_const (hfinite k) fun z hz ↦ by
      simpa only [Real.norm_eq_abs] using hB z (hS k hz) (u k z)
  · apply squeeze_zero_norm _ hbound
    intro k
    exact norm_setIntegral_le_of_norm_le_const (hfinite k) fun z hz ↦ by
      simpa only [Real.norm_eq_abs, abs_abs] using hB z (hS k hz) (u k z)

/-- A fixed marked domain has a uniform absolute-curvature allowance for every map. -/
theorem exists_curvature_cost_bound (D : Floer.PolygonData d form)
    (hω : form.IsNondegenerate) (hK : InteriorSupport D) :
    ∃ C > (0 : ℝ), ∀ u : ℂ → M,
      (∫ z in Floer.openDisc, |curvature D z (u z)|) ≤ C := by
  obtain ⟨B, hB, hbound⟩ := exists_curvature_bound D hω hK
  refine ⟨B * (volume.real Floer.openDisc + 1), by positivity, fun u ↦ ?_⟩
  have hb := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℂ))
    (f := fun z ↦ |curvature D z (u z)|) isBounded_ball.measure_lt_top
    (fun z hz ↦ by simpa only [Real.norm_eq_abs, abs_abs] using hbound z hz (u z))
  have hnonneg : 0 ≤ ∫ z in Floer.openDisc, |curvature D z (u z)| :=
    integral_nonneg fun _ ↦ abs_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg] at hb
  exact hb.trans (by nlinarith)

/-- A bound on actual symplectic area gives a uniform energy bound for all polygons
on a fixed domain. The curvature allowance is derived from the geometric data. -/
theorem exists_energy_bound_of_area_bound (D : Floer.PolygonData d form)
    (hω : form.IsNondegenerate) (hK : InteriorSupport D) (A : ℝ)
    {L : Fin (n + 1) → Set M} {chord : Fin (n + 1) → C(Floer.ChordInterval, M)} :
    ∃ C > (0 : ℝ), ∀ u : Floer.Polygon D L chord,
      (∫ z in Floer.openDisc, areaDensity form u.toFun z) ≤ A →
        0 ≤ u.energy ∧ u.energy ≤ A + C := by
  obtain ⟨C, hC, hcost⟩ := exists_curvature_cost_bound D hω hK
  refine ⟨C, hC, fun u hu ↦ ⟨polygon_energy_nonneg D u, ?_⟩⟩
  have hidentity := (polygon_energy_identity D hω hK u).2.2
  have hR := abs_integral_le_integral_abs (f := fun z ↦ curvature D z (u.toFun z))
    (μ := (volume : Measure ℂ).restrict Floer.openDisc)
  have hcost' := hcost u.toFun
  linarith [neg_le_abs (∫ z in Floer.openDisc, curvature D z (u.toFun z))]

end JainFirst.NativeCompactness
