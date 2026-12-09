module

public import JainFirst.StripEnergyClass
public import JainFirst.StripIntersection
import all JainFirst.StripEnergyClass
import JainFirst.StripEndsbEstimate
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Convergence of finite-energy unperturbed strips

A fixed-width window has vanishing symplectic area as its center tends to either end.
The small-energy derivative estimate on the closed band makes the vertical slices
shrink uniformly. The transverse intersection then gives a unique limit at each end.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst

local notation "S" => Set.prod (Set.univ : Set ℝ) (Set.Icc (0 : ℝ) 1)
local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "C" => 𝓘(ℝ, ℂ)

private theorem uniqueDiffOn_strip : UniqueDiffOn ℝ S :=
  uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one

private theorem complexUnitStrip_eq : complexUnitStrip = equivRealProdCLM ⁻¹' S := by
  ext z
  exact ⟨fun hz ↦ ⟨mem_univ _, hz⟩, fun hz ↦ hz.2⟩

private theorem mapsTo_complexUnitStrip_toRealProd :
    MapsTo equivRealProdCLM complexUnitStrip S := by
  rw [complexUnitStrip_eq]
  exact mapsTo_preimage _ _

private theorem uniqueDiffOn_complexStrip : UniqueDiffOn ℝ complexUnitStrip := by
  rw [complexUnitStrip_eq]
  exact equivRealProdCLM.uniqueDiffOn_preimage_iff.mpr uniqueDiffOn_strip

section Smooth

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} {hω : form.IsNondegenerate}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem strip_CR {u : ℝ × ℝ → M}
    (hu : IsPseudoholomorphicOn (SmoothAlmostComplexStructure.product ℝ) J u S)
    {z : ℝ × ℝ} (hz : z ∈ S) :
    mfderivWithin P I u S z (0, 1) = J (u z) (mfderivWithin P I u S z (1, 0)) := by
  have hCR := (hu.isPseudoholomorphicWithinAt hz).mfderivWithin_apply_commute
    (uniqueDiffOn_strip.uniqueMDiffOn z hz) (1, 0)
  simpa only [SmoothAlmostComplexStructure.product_apply, neg_zero] using hCR

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem strip_density_nonneg {u : ℝ × ℝ → M} (hJ : form.Tames J)
    (hu : IsPseudoholomorphicOn (SmoothAlmostComplexStructure.product ℝ) J u S)
    {z : ℝ × ℝ} (hz : z ∈ S) :
    0 ≤ stripSymplecticAreaDensity form u z := by
  rw [stripSymplecticAreaDensity, ← SmoothBundleForm.eval₂_apply, strip_CR hu hz]
  by_cases h : mfderivWithin P I u S z (1, 0) = 0
  · simp [h]
  · exact ((SmoothTwoForm.tames_iff.mp hJ) _ _ h).le

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [IsManifold I ∞ M] in
private theorem mfderivWithin_strip_complex {u : ℝ × ℝ → M}
    (hu : ContMDiffOn P I 3 u S) {z : ℂ} (hz : z ∈ complexUnitStrip) :
    mfderivWithin C I (u ∘ equivRealProdCLM) complexUnitStrip z =
      (mfderivWithin P I u S (equivRealProdCLM z)).comp (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) := by
  have huniq := uniqueDiffOn_complexStrip.uniqueMDiffOn z hz
  have hq := mapsTo_complexUnitStrip_toRealProd
  have hd : HasMFDerivWithinAt C P equivRealProdCLM complexUnitStrip z
      (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) :=
    (hasMFDerivAt_iff_hasFDerivAt.mpr equivRealProdCLM.hasFDerivAt).hasMFDerivWithinAt
  rw [mfderivWithin_comp z (hu.mdifferentiableOn (by norm_num) _ (hq hz))
    hd.mdifferentiableWithinAt hq huniq, hd.mfderivWithin huniq]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem strip_density_complex {u : ℝ × ℝ → M}
    (hu : ContMDiffOn P I 3 u S) {z : ℂ} (hz : z ∈ complexUnitStrip) :
    boundaryAreaDensity form (u ∘ equivRealProdCLM) complexUnitStrip z =
      stripSymplecticAreaDensity form u (equivRealProdCLM z) := by
  rw [boundaryAreaDensity, stripSymplecticAreaDensity, mfderivWithin_strip_complex hu hz,
    SmoothBundleForm.eval₂_apply]
  rfl

private theorem abs_re_sub_le_dist (z w : ℂ) : |z.re - w.re| ≤ dist z w := by
  simpa only [Complex.sub_re, dist_eq_norm] using Complex.abs_re_le_norm (z - w)

variable {F₀ F₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  {i₀ : N₀ → M} {i₁ : N₁ → M}

/-- Small symplectic area on a window of horizontal radius one bounds the squared
derivative through a smooth embedding on the full central vertical slice. The two constants
work for all strips with the same target, form, complex structure and boundary embeddings. -/
theorem exists_strip_smallEnergy_derivative_bound
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : M → W}
    (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hJ : form.Tames J)
    (hL₀ : hω.IsLagrangianEmbedding I₀ i₀) (hL₁ : hω.IsLagrangianEmbedding I₁ i₁) :
    ∃ δ > 0, ∃ K > 0, ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiffOn P I 3 u S →
      IsPseudoholomorphicOn (SmoothAlmostComplexStructure.product ℝ) J u S →
      (∀ s, u (s, 0) ∈ range i₀) → (∀ s, u (s, 1) ∈ range i₁) →
      IntegrableOn (stripSymplecticAreaDensity form u) S →
      ∀ s : ℝ, let A := ∫ z in Icc (s - 1) (s + 1) ×ˢ Icc (0 : ℝ) 1,
        stripSymplecticAreaDensity form u z
      A < δ → ∀ t ∈ Icc (0 : ℝ) 1, ‖fderivWithin ℝ (e ∘ u) S (s, t)‖ ^ 2 ≤ K * A := by
  obtain ⟨δ, hδ, B, hB, hmean⟩ :=
    exists_complexStrip_smallEnergy_derivative_bound hemb he hJ hL₀ hL₁
  let b := 1 + ‖equivRealProdCLM.symm.toContinuousLinearMap‖
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨δ, hδ, b ^ 2 * B, by positivity, ?_⟩
  intro u hu hhol hu₀ hu₁ hInt s A hsmall t ht
  let v := u ∘ equivRealProdCLM
  have hq := mapsTo_complexUnitStrip_toRealProd
  have hsm : ContMDiffOn C I 3 v complexUnitStrip :=
    hu.comp equivRealProdCLM.contDiff.contMDiff.contMDiffOn hq
  have hCR (z : ℂ) (hz : z ∈ complexUnitStrip) :
      mfderivWithin C I v complexUnitStrip z Complex.I =
        J (v z) (mfderivWithin C I v complexUnitStrip z (1 : ℂ)) := by
    dsimp only [v]
    rw [mfderivWithin_strip_complex hu hz]
    exact strip_CR hhol (hq hz)
  have hv₀ (z : ℂ) (hz : z.im = 0) : v z ∈ range i₀ := by
    change u (z.re, z.im) ∈ range i₀
    rw [hz]
    exact hu₀ _
  have hv₁ (z : ℂ) (hz : z.im = 1) : v z ∈ range i₁ := by
    change u (z.re, z.im) ∈ range i₁
    rw [hz]
    exact hu₁ _
  let z := equivRealProdCLM.symm (s, t)
  have hz : z ∈ complexUnitStrip := by
    rw [complexUnitStrip_eq]
    change equivRealProdCLM (equivRealProdCLM.symm (s, t)) ∈ S
    rw [equivRealProdCLM.apply_symm_apply]
    exact ⟨mem_univ _, ht⟩
  let Ω := complexUnitStrip ∩ closedBall z (1 / 4)
  let Q := Icc (s - 1) (s + 1) ×ˢ Icc (0 : ℝ) 1
  have hQS : Q ⊆ S := prod_mono (subset_univ _) le_rfl
  have hQ : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hpre : equivRealProdCLM ⁻¹' Q ⊆ complexUnitStrip := fun _ hw ↦
    complexUnitStrip_eq.symm ▸ hQS hw
  have hsub : Ω ⊆ equivRealProdCLM ⁻¹' Q := by
    intro w hw
    have h := abs_le.mp ((abs_re_sub_le_dist w z).trans (mem_closedBall.mp hw.2))
    have hzre : z.re = s := rfl
    change w.re ∈ Icc (s - 1) (s + 1) ∧ w.im ∈ Icc (0 : ℝ) 1
    exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, hw.1⟩
  let a := boundaryAreaDensity form v complexUnitStrip
  let d := stripSymplecticAreaDensity form u
  have hmp : MeasurePreserving equivRealProdCLM := Complex.volume_preserving_equiv_real_prod
  have hmeas : MeasurableEmbedding equivRealProdCLM :=
    equivRealProdCLM.toHomeomorph.measurableEmbedding
  have hpreQ : MeasurableSet (equivRealProdCLM ⁻¹' Q) := hQ.preimage hmp.measurable
  have hdens : EqOn a (d ∘ equivRealProdCLM) (equivRealProdCLM ⁻¹' Q) :=
    fun _ hw ↦ strip_density_complex hu (hpre hw)
  have hi : IntegrableOn a (equivRealProdCLM ⁻¹' Q) :=
    ((hmp.integrableOn_comp_preimage hmeas).mpr (hInt.mono_set hQS)).congr_fun hdens.symm hpreQ
  have hnonneg (w : ℂ) (hw : w ∈ equivRealProdCLM ⁻¹' Q) : 0 ≤ a w := by
    rw [hdens hw]
    exact strip_density_nonneg hJ hhol (hQS hw)
  have hle : (∫ w in Ω, a w) ≤ A := calc
    _ ≤ ∫ w in equivRealProdCLM ⁻¹' Q, a w := setIntegral_mono_set hi
      (ae_restrict_of_forall_mem hpreQ hnonneg) (Eventually.of_forall hsub)
    _ = A := (setIntegral_congr_fun hpreQ hdens).trans (hmp.setIntegral_preimage_emb hmeas _ _)
  have hm := hmean hsm hCR hv₀ hv₁ z hz (hi.mono_set hsub) (hle.trans_lt hsmall)
  have hf : ContDiffOn ℝ 1 (e ∘ u) S :=
    contMDiffOn_iff_contDiffOn.mp ((he.of_le (by simp)).comp_contMDiffOn
      (hu.of_le (by norm_num)))
  have hchain : fderivWithin ℝ (e ∘ v) complexUnitStrip z =
      (fderivWithin ℝ (e ∘ u) S (s, t)).comp (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) := by
    change fderivWithin ℝ ((e ∘ u) ∘ equivRealProdCLM) complexUnitStrip z = _
    rw [fderivWithin_comp z (hf.differentiableOn_one _ (hq hz))
      equivRealProdCLM.differentiableAt.differentiableWithinAt hq (uniqueDiffOn_complexStrip z hz),
      equivRealProdCLM.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_complexStrip z hz),
      equivRealProdCLM.apply_symm_apply]
  have hchain' : fderivWithin ℝ (e ∘ u) S (s, t) =
      (fderivWithin ℝ (e ∘ v) complexUnitStrip z).comp
        equivRealProdCLM.symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    rw [hchain]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  have hbound : ‖fderivWithin ℝ (e ∘ u) S (s, t)‖ ≤
      b * ‖fderivWithin ℝ (e ∘ v) complexUnitStrip z‖ := by
    rw [hchain']
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left (by dsimp [b]; linarith) (norm_nonneg _)
  calc
    _ ≤ (b * ‖fderivWithin ℝ (e ∘ v) complexUnitStrip z‖) ^ 2 := by gcongr
    _ ≤ b ^ 2 * B * A := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hle hB.le))
        (sq_nonneg _)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem tendsto_strip_windowArea_zero {u : ℝ × ℝ → M} (hJ : form.Tames J)
    (hu : IsPseudoholomorphicOn (SmoothAlmostComplexStructure.product ℝ) J u S)
    (hInt : IntegrableOn (stripSymplecticAreaDensity form u) S) :
    let A := fun s : ℝ ↦ ∫ z in Icc (s - 1) (s + 1) ×ˢ Icc (0 : ℝ) 1,
      stripSymplecticAreaDensity form u z
    Tendsto A atTop (𝓝 0) ∧ Tendsto A atBot (𝓝 0) := by
  let d := stripSymplecticAreaDensity form u
  intro A
  have hpos (s : ℝ) : 0 ≤ A s := setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc)
    fun _ hz ↦ strip_density_nonneg hJ hu ⟨mem_univ _, hz.2⟩
  have hle {T : Set ℝ} (hT : MeasurableSet T) {s : ℝ}
      (hsub : Icc (s - 1) (s + 1) ⊆ T) : A s ≤ ∫ z in T ×ˢ Icc (0 : ℝ) 1, d z :=
    setIntegral_mono_set (hInt.mono_set (prod_mono (subset_univ _) le_rfl))
      (ae_restrict_of_forall_mem (hT.prod measurableSet_Icc)
        (fun _ hz ↦ strip_density_nonneg hJ hu ⟨mem_univ _, hz.2⟩))
      (Eventually.of_forall (prod_mono hsub le_rfl))
  have hTop : Tendsto (fun s : ℝ ↦ s - 1) atTop atTop := by
    refine tendsto_atTop.mpr fun a ↦ ?_
    filter_upwards [eventually_ge_atTop (a + 1)] with s hs
    linarith
  have hBot : Tendsto (fun s : ℝ ↦ s + 1) atBot atBot := by
    refine tendsto_atBot.mpr fun a ↦ ?_
    filter_upwards [eventually_le_atBot (a - 1)] with s hs
    linarith
  obtain ⟨hp, hm⟩ := tendsto_stripTailIntegrals_zero hInt
  exact ⟨squeeze_zero hpos (fun _ ↦ hle measurableSet_Ici Icc_subset_Ici_self) (hp.comp hTop),
    squeeze_zero hpos (fun _ ↦ hle measurableSet_Iic Icc_subset_Iic_self) (hm.comp hBot)⟩

end Smooth

section Metric

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} {hω : form.IsNondegenerate}

variable {F₀ F₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  {i₀ : N₀ → M} {i₁ : N₁ → M}

/-- The distance of every point of a vertical slice to its lower endpoint tends to zero
uniformly at each end of a finite-energy unperturbed strip with compact Lagrangian boundary. -/
theorem strip_sliceWidth_atTop_atBot_of_finiteEnergy {u : ℝ × ℝ → M}
    (hJ : form.Tames J) (hL₀ : hω.IsLagrangianEmbedding I₀ i₀)
    (hL₁ : hω.IsLagrangianEmbedding I₁ i₁) (hsm : ContMDiffOn P I 3 u S)
    (hu : IsPseudoholomorphicOn (SmoothAlmostComplexStructure.product ℝ) J u S)
    (hu₀ : ∀ s, u (s, 0) ∈ range i₀) (hu₁ : ∀ s, u (s, 1) ∈ range i₁)
    (hfin : stripMetricEnergy form J u ≠ ⊤) :
    (∀ ε > 0, ∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (u (s, t)) (u (s, 0)) < ε) ∧
    (∀ ε > 0, ∀ᶠ s : ℝ in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (u (s, t)) (u (s, 0)) < ε) := by
  obtain ⟨n, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  let f := e ∘ u
  let e' := hemb.isEmbedding.toHomeomorph
  let : CompactSpace (range e) := isCompact_iff_compactSpace.mp
    (isCompact_range he.continuous)
  have hInv : UniformContinuous e'.symm :=
    CompactSpace.uniformContinuous_of_continuous e'.symm.continuous
  have hInt := (integrableOn_stripSymplecticAreaDensity_and_energy_eq
    hJ (hsm.of_le (by norm_num)) (fun _ hz ↦ hu.isPseudoholomorphicWithinAt hz) hfin).1
  obtain ⟨δ, hδ, K, hK, hmean⟩ :=
    exists_strip_smallEnergy_derivative_bound hemb.isEmbedding he hJ hL₀ hL₁
  let A := fun s : ℝ ↦ ∫ z in Icc (s - 1) (s + 1) ×ˢ Icc (0 : ℝ) 1,
    stripSymplecticAreaDensity form u z
  have hf : ContDiffOn ℝ 1 f S :=
    contMDiffOn_iff_contDiffOn.mp ((he.of_le (by simp)).comp_contMDiffOn
      (hsm.of_le (by norm_num)))
  have hwidth (l : Filter ℝ) (hlim : Tendsto A l (𝓝 0)) :
      ∀ ε > 0, ∀ᶠ s : ℝ in l, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (u (s, t)) (u (s, 0)) < ε := by
    intro ε hε
    obtain ⟨η, hη, hback⟩ := Metric.uniformContinuous_iff.mp hInv ε hε
    let b := η / 2
    have hb : 0 < b := half_pos hη
    have hbd : 0 < b ^ 2 / K := div_pos (sq_pos_of_pos hb) hK
    filter_upwards [hlim.eventually (gt_mem_nhds hδ), hlim.eventually (gt_mem_nhds hbd)]
      with s hs hsmall t ht
    have hAb : K * A s ≤ b ^ 2 := by
      rw [mul_comm]
      exact ((lt_div_iff₀ hK).mp hsmall).le
    have hgrad (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
        ‖fderivWithin ℝ f S (s, r)‖ ≤ b :=
      (sq_le_sq₀ (norm_nonneg _) hb.le).mp
        ((hmean hsm hu hu₀ hu₁ hInt s hs r hr).trans hAb)
    let T := ({s} : Set ℝ) ×ˢ Icc (0 : ℝ) 1
    have hTS : T ⊆ S := prod_mono (subset_univ _) le_rfl
    have hT : Convex ℝ T := (convex_singleton s).prod (convex_Icc _ _)
    have hDeriv (w : ℝ × ℝ) (hw : w ∈ T) :
        HasFDerivWithinAt f (fderivWithin ℝ f S w) T w :=
      ((hf.differentiableOn_one w (hTS hw)).hasFDerivWithinAt).mono hTS
    have hNorm (w : ℝ × ℝ) (hw : w ∈ T) : ‖fderivWithin ℝ f S w‖ ≤ b := by
      have hw₁ : w.1 = s := hw.1
      simpa only [← hw₁] using hgrad w.2 hw.2
    have hzero : (s, 0) ∈ T := ⟨rfl, left_mem_Icc.mpr zero_le_one⟩
    have htT : (s, t) ∈ T := ⟨rfl, ht⟩
    have hdist : dist (f (s, t)) (f (s, 0)) < η := by
      rw [dist_eq_norm]
      refine (hT.norm_image_sub_le_of_norm_hasFDerivWithin_le hDeriv hNorm hzero htT).trans_lt ?_
      have hn : ‖(s, t) - (s, (0 : ℝ))‖ = t := by
        simp [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg ht.1, max_eq_right ht.1]
      rw [hn]
      have h := mul_le_mul_of_nonneg_left ht.2 hb.le
      dsimp [b] at *
      linarith
    have hdist' : dist (e' (u (s, t))) (e' (u (s, 0))) < η := hdist
    simpa only [e'.symm_apply_apply] using hback hdist'
  obtain ⟨hp, hm⟩ := tendsto_strip_windowArea_zero hJ hu hInt
  exact ⟨hwidth atTop hp, hwidth atBot hm⟩

/-- A smooth finite-energy unperturbed strip with transverse compact Lagrangian boundary
conditions has a uniform limit in their intersection at each end. -/
theorem exists_strip_tendstoUniformlyOn_ends_of_finiteEnergy {u : ℝ × ℝ → M}
    (hJ : form.Tames J) (hL₀ : hω.IsLagrangianEmbedding I₀ i₀)
    (hL₁ : hω.IsLagrangianEmbedding I₁ i₁)
    (htrans : ∀ p q, i₀ p = i₁ q →
      IsCompl (LinearMap.range (mfderiv I₀ I i₀ p).toLinearMap)
        (LinearMap.range (mfderiv I₁ I i₁ q).toLinearMap))
    (hsm : ContMDiffOn P I 3 u S)
    (hu : IsPseudoholomorphicOn (SmoothAlmostComplexStructure.product ℝ) J u S)
    (hu₀ : ∀ s, u (s, 0) ∈ range i₀) (hu₁ : ∀ s, u (s, 1) ∈ range i₁)
    (hfin : stripMetricEnergy form J u ≠ ⊤) :
    ∃ xMinus ∈ range i₀ ∩ range i₁, ∃ xPlus ∈ range i₀ ∩ range i₁,
      TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ xMinus) atBot (Icc (0 : ℝ) 1) ∧
      TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ xPlus) atTop (Icc (0 : ℝ) 1) := by
  have hdisc := isDiscrete_range_inter_of_transverse_embeddings
    hL₀.isSmoothEmbedding hL₁.isSmoothEmbedding htrans
  have hc₀ := isCompact_range hL₀.isEmbedding.continuous
  have hc₁ := (isCompact_range hL₁.isEmbedding.continuous).isClosed
  have hline : Continuous (fun s : ℝ ↦ u (s, 0)) :=
    hsm.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      (fun _ ↦ ⟨mem_univ _, left_mem_Icc.mpr zero_le_one⟩)
  obtain ⟨hp, hm⟩ := strip_sliceWidth_atTop_atBot_of_finiteEnergy hJ hL₀ hL₁ hsm hu hu₀ hu₁ hfin
  obtain ⟨xMinus, hxMinus, hMinus⟩ :=
    exists_strip_tendstoUniformlyOn_atBot_of_sliceWidth hc₀ hc₁ hdisc hline hu₀ hu₁ hm
  obtain ⟨xPlus, hxPlus, hPlus⟩ :=
    exists_strip_tendstoUniformlyOn_atTop_of_sliceWidth hc₀ hc₁ hdisc hline hu₀ hu₁ hp
  exact ⟨xMinus, hxMinus, xPlus, hxPlus, hMinus, hPlus⟩

end Metric

end JainFirst
