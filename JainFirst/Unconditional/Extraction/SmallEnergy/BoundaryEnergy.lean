module

public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryChart
public import JainFirst.Unconditional.Extraction.SmallEnergy.ChartTransfer
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Small energy, boundary: energy and derivative comparisons on half-discs

Two comparisons used by the chart-free boundary estimate (McDuff–Salamon, *J-holomorphic curves*,
2nd ed., Lemma 4.3.1 (ii), with the chart argument of §4.2–4.3):

* `setIntegral_halfDisc_le`: the graph energy `∫ (1 + ‖∂ₛw‖²)` of a coordinate expression on a
  half-disc of `ℂ` is bounded by its area and the intrinsic energy over a relative square of
  `ℝ × ℝ` containing it, once `1 + ‖∂ₛw‖² ≤ A e + B` holds at the interior points (the edge is a
  null set);
* `exists_uniform_norm_fderivWithin_comp_sq_le_chart`: the ambient derivative within the
  half-plane is bounded by the chart derivative, at every point including the edge, from the
  coordinate Floer equation within the half-plane (`chartEquation_within`).
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter Function MeasureTheory Metric Real Set Topology TauCeti
open scoped Manifold OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

section Measure

/-- The real axis of `ℂ` is a null set. -/
theorem volume_setOf_im_eq_zero : volume {y : ℂ | y.im = 0} = 0 := by
  have h : {y : ℂ | y.im = 0} = measurableEquivRealProd ⁻¹' (univ ×ˢ {(0 : ℝ)}) := by
    ext y; simp [measurableEquivRealProd]
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- The edge of `ℝ × ℝ` is a null set. -/
theorem volume_setOf_snd_eq_zero : volume {y : ℝ × ℝ | y.2 = 0} = 0 := by
  have h : {y : ℝ × ℝ | y.2 = 0} = univ ×ˢ {(0 : ℝ)} := by ext y; simp
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- **Graph energy on a half-disc from the intrinsic energy.** If `g ≤ A (f ∘ equivRealProdCLM) + B`
at the interior points of a half-disc `H ∩ B_r(ζ)` of `ℂ` mapped into a measurable set `T ⊆ ℝ × ℝ`,
`f` is integrable on `T` and nonnegative off the edge, then
`∫_{H ∩ B_r(ζ)} g ≤ B π r² + A ∫_T f`. -/
theorem setIntegral_halfDisc_le {T : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {g : ℂ → ℝ} {ζ : ℂ}
    {r A B : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : MeasurableSet T)
    (hsub : ∀ y ∈ {y : ℂ | 0 ≤ y.im} ∩ ball ζ r, equivRealProdCLM y ∈ T)
    (hf : IntegrableOn f T) (hf0 : ∀ y ∈ T, y.2 ≠ 0 → 0 ≤ f y)
    (hg : IntegrableOn g ({y : ℂ | 0 ≤ y.im} ∩ ball ζ r))
    (hpt : ∀ y ∈ {y : ℂ | 0 ≤ y.im} ∩ ball ζ r, 0 < y.im →
      g y ≤ A * f (equivRealProdCLM y) + B) :
    ∫ y in {y : ℂ | 0 ≤ y.im} ∩ ball ζ r, g y ≤ B * (π * r ^ 2) + A * ∫ z in T, f z := by
  set S : Set ℂ := {y : ℂ | 0 ≤ y.im} ∩ ball ζ r with hS_def
  have hSm : MeasurableSet S :=
    (isClosed_le continuous_const continuous_im).measurableSet.inter measurableSet_ball
  have hemb := (equivRealProdCLM : ℂ ≃L[ℝ] ℝ × ℝ).toHomeomorph.measurableEmbedding
  have hfe : IntegrableOn (fun y : ℂ ↦ f (equivRealProdCLM y)) (equivRealProdCLM ⁻¹' T) :=
    (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage hemb).2 hf
  have hfeS : IntegrableOn (fun y : ℂ ↦ f (equivRealProdCLM y)) S :=
    hfe.mono_set fun y hy ↦ hsub y hy
  have hnull : ∀ᵐ y : ℂ, y.im ≠ 0 := by
    rw [ae_iff]
    simpa using volume_setOf_im_eq_zero
  have h1 : ∫ y in S, g y ≤ ∫ y in S, (A * f (equivRealProdCLM y) + B) := by
    refine setIntegral_mono_on_ae hg ((hfeS.const_mul A).add (integrableOn_const ?_)) hSm ?_
    · exact (measure_mono (inter_subset_right)).trans_lt measure_ball_lt_top |>.ne
    · filter_upwards [hnull] with y hy0 hy
      exact hpt y hy (lt_of_le_of_ne hy.1 (Ne.symm hy0))
  have h2 : ∫ y in S, (A * f (equivRealProdCLM y) + B) =
      A * (∫ y in S, f (equivRealProdCLM y)) + B * volume.real S := by
    rw [integral_add (hfeS.const_mul A) (integrableOn_const (by
      exact (measure_mono (inter_subset_right)).trans_lt measure_ball_lt_top |>.ne)),
      integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (volume.real S)]
  have h3 : volume.real S ≤ π * r ^ 2 := by
    rw [← Complex.volume_real_ball ζ hr]
    exact measureReal_mono inter_subset_right measure_ball_lt_top.ne
  have h4 : ∫ y in S, f (equivRealProdCLM y) ≤ ∫ y in equivRealProdCLM ⁻¹' T, f (equivRealProdCLM y) := by
    refine setIntegral_mono_set hfe ?_ (Eventually.of_forall fun y hy ↦ hsub y hy)
    rw [EventuallyLE, ae_restrict_iff' (hT.preimage equivRealProdCLM.continuous.measurable)]
    filter_upwards [hnull] with y hy0 hy
    exact hf0 _ hy (by simpa using hy0)
  have h5 : ∫ y in equivRealProdCLM ⁻¹' T, f (equivRealProdCLM y) = ∫ z in T, f z :=
    Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb hemb f T
  calc ∫ y in S, g y ≤ A * (∫ y in S, f (equivRealProdCLM y)) + B * volume.real S :=
        h1.trans h2.le
    _ ≤ A * (∫ z in T, f z) + B * (π * r ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (h4.trans h5.le) hA)
          (mul_le_mul_of_nonneg_left h3 hB)
    _ = B * (π * r ^ 2) + A * ∫ z in T, f z := by ring

end Measure


section Transfer

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Ambient derivative from chart derivative within the half-plane**, uniformly along a family:
`‖d(ι ∘ u)(y)‖² ≤ A ‖∂ₛ(ψ ∘ u)(y)‖² + B` with derivatives within `H`, at every point `y` (also
on the edge) where the coordinate Floer equation within `H` holds with chart data bounded on
`D × K`. -/
theorem exists_uniform_norm_fderivWithin_comp_sq_le_chart [I.Boundaryless] {ι : M → F}
    (hι : ContMDiff I 𝓘(ℝ, F) 1 ι) (α : M)
    {Ĵ : OnePoint ℕ → (ℝ × ℝ) × E → E →L[ℝ] E} {Xs Xt : OnePoint ℕ → (ℝ × ℝ) × E → E}
    {D : Set (ℝ × ℝ)} {K : Set E} (hD : IsCompact D) (hK : IsCompact K)
    (hKα : K ⊆ (extChartAt I α).target)
    (hJ : ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦ Ĵ q.1 q.2) (univ ×ˢ (D ×ˢ K)))
    (hXs : ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦ Xs q.1 q.2) (univ ×ˢ (D ×ˢ K)))
    (hXt : ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦ Xt q.1 q.2) (univ ×ˢ (D ×ˢ K))) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℝ × ℝ → M⦄ ⦃V : Set (ℝ × ℝ)⦄ ⦃y : ℝ × ℝ⦄,
      IsOpen V → y ∈ V ∩ upperHalf → y ∈ D →
      MapsTo u (V ∩ upperHalf) (extChartAt I α).source → extChartAt I α (u y) ∈ K →
      DifferentiableWithinAt ℝ (extChartAt I α ∘ u) upperHalf y →
      fderivWithin ℝ (extChartAt I α ∘ u) upperHalf y stdComplexLineImag -
          Xt p (y, extChartAt I α (u y)) =
        Ĵ p (y, extChartAt I α (u y))
          (fderivWithin ℝ (extChartAt I α ∘ u) upperHalf y stdComplexLineReal -
            Xs p (y, extChartAt I α (u y))) →
      ‖fderivWithin ℝ (ι ∘ u) upperHalf y‖ ^ 2 ≤
        A * ‖fderivWithin ℝ (extChartAt I α ∘ u) upperHalf y stdComplexLineReal‖ ^ 2 + B := by
  set ψ := extChartAt I α
  have hDK : IsCompact (univ ×ˢ (D ×ˢ K) : Set (OnePoint ℕ × ((ℝ × ℝ) × E))) :=
    isCompact_univ.prod (hD.prod hK)
  obtain ⟨bJ, hbJ⟩ := hDK.exists_bound_of_continuousOn hJ
  obtain ⟨bs, hbs⟩ := hDK.exists_bound_of_continuousOn hXs
  obtain ⟨bt, hbt⟩ := hDK.exists_bound_of_continuousOn hXt
  set G : E → F := ι ∘ ψ.symm
  have hG : ContDiffOn ℝ 1 G ψ.target := by
    have h := hι.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := I) (n := 1) α)
    exact contMDiffOn_iff_contDiffOn.1 h
  have hGc : ContinuousOn (fderiv ℝ G) ψ.target :=
    hG.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target α) le_rfl
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn (hGc.mono hKα)
  set c := |L| * (1 + |bJ|)
  set c' := |L| * (|bt| + |bJ| * |bs|)
  refine ⟨2 * c ^ 2, by positivity, 2 * c' ^ 2, by positivity,
    fun p u V y hV hy hyD hmaps hyK hv h ↦ ?_⟩
  have hp : (p, (y, ψ (u y))) ∈ (univ ×ˢ (D ×ˢ K) : Set (OnePoint ℕ × ((ℝ × ℝ) × E))) :=
    ⟨mem_univ _, hyD, hyK⟩
  have hGd : DifferentiableAt ℝ G (ψ (u y)) :=
    (hG.differentiableOn one_ne_zero).differentiableAt
      ((isOpen_extChartAt_target α).mem_nhds (ψ.map_source (hmaps hy)))
  have heq : ι ∘ u =ᶠ[𝓝[upperHalf] y] G ∘ (ψ ∘ u) := by
    have hmem : V ∩ upperHalf ∈ 𝓝[upperHalf] y := by
      rw [inter_comm]; exact inter_mem_nhdsWithin _ (hV.mem_nhds hy.1)
    filter_upwards [hmem] with z hz
    simp only [Function.comp_apply, G, ψ.left_inv (hmaps hz)]
  have hderiv : fderivWithin ℝ (ι ∘ u) upperHalf y =
      (fderiv ℝ G (ψ (u y))).comp (fderivWithin ℝ (ψ ∘ u) upperHalf y) := by
    rw [heq.fderivWithin_eq (by simp only [Function.comp_apply, G, ψ.left_inv (hmaps hy)])]
    exact fderiv_comp_fderivWithin y hGd hv (uniqueDiffOn_upperHalf y hy.2)
  set T := fderivWithin ℝ (ψ ∘ u) upperHalf y
  have hT2 : T stdComplexLineImag = Xt p (y, ψ (u y)) +
      Ĵ p (y, ψ (u y)) (T stdComplexLineReal - Xs p (y, ψ (u y))) := by
    rw [← h]; abel
  have hJb : ‖Ĵ p (y, ψ (u y))‖ ≤ |bJ| := (hbJ _ hp).trans (le_abs_self _)
  have hsb : ‖Xs p (y, ψ (u y))‖ ≤ |bs| := (hbs _ hp).trans (le_abs_self _)
  have htb : ‖Xt p (y, ψ (u y))‖ ≤ |bt| := (hbt _ hp).trans (le_abs_self _)
  have hT2b : ‖T stdComplexLineImag‖ ≤ |bt| + |bJ| * (‖T stdComplexLineReal‖ + |bs|) := by
    rw [hT2]
    refine (norm_add_le _ _).trans (add_le_add htb ?_)
    refine (le_opNorm _ _).trans (mul_le_mul hJb ((norm_sub_le _ _).trans (add_le_add_right hsb _))
      (norm_nonneg _) (abs_nonneg _))
  have hTb : ‖T‖ ≤ (1 + |bJ|) * ‖T stdComplexLineReal‖ + (|bt| + |bJ| * |bs|) := by
    have := opNorm_le_add_stdComplexLine T
    nlinarith
  have hGb : ‖fderiv ℝ G (ψ (u y))‖ ≤ |L| := (hL _ hyK).trans (le_abs_self _)
  have hmain : ‖fderivWithin ℝ (ι ∘ u) upperHalf y‖ ≤ c * ‖T stdComplexLineReal‖ + c' := by
    rw [hderiv]
    refine (opNorm_comp_le _ _).trans ((mul_le_mul hGb hTb (norm_nonneg _) (abs_nonneg _)).trans ?_)
    simp only [c, c']
    ring_nf
    rfl
  have h0 : 0 ≤ ‖fderivWithin ℝ (ι ∘ u) upperHalf y‖ := norm_nonneg _
  have hc0 : 0 ≤ c := by positivity
  have hc'0 : 0 ≤ c' := by positivity
  nlinarith [sq_nonneg (c * ‖T stdComplexLineReal‖ - c'), norm_nonneg (T stdComplexLineReal)]

end Transfer

end JainFirst.Unconditional.Extraction.SmallEnergy
