module

public import JainFirst.Unconditional.Extraction.SmallEnergy.ChartFree

/-!
# Small energy, interior: the chart-free estimate for the energy density

Clause SE-I of the node `small-energy` on a compact target (McDuff–Salamon Lemma 4.3.1 (i),
§8.1, Remark 4.3.2): for Floer data converging in `C²` in every chart (`ChartDataConverge`) there
are `δ > 0` and `C ≥ 0` such that every solution on a square `B_r(z₀) ⊆ D` with
`r² + ∫_{B_r(z₀)} e(u) < δ` satisfies both
`r² ‖d(ι ∘ u)(z₀)‖² ≤ C (r² + ∫ e(u))` and `r² e(u)(z₀) ≤ C (r² + ∫ e(u))`
(`exists_uniform_smallEnergy_interior`). The derivative bound is
`exists_uniform_sq_mul_norm_fderiv_comp_le`; applied on the half-size squares about the points of
`B_{r/2}(z₀)` it bounds `‖d(ι ∘ u)‖` there by a multiple of `1 / r`, so a square about `z₀` of
radius a fixed multiple of `r` has image inside one chart window, where the chart estimate
`exists_uniform_sq_mul_floerEnergyDensity_le` bounds the density at the centre.
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set Topology TauCeti
open scoped Manifold OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [I.Boundaryless] [CompactSpace M] {ω : SmoothTwoForm I M}

/-- **Clause SE-I: chart-free interior small-energy estimate** for the derivative and the energy
density, uniformly along data converging in `C²` (McDuff–Salamon Lemma 4.3.1 (i), §8.1,
Remark 4.3.2). The constants depend only on the compact target, the embedding `ι`, the compact
window `D` and the convergent family of chart data. -/
theorem exists_uniform_smallEnergy_interior (hω : ω.IsNondegenerate) {ι : M → F}
    (hι : ContMDiff I 𝓘(ℝ, F) 1 ι) (hιe : IsEmbedding ι)
    {J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : OnePoint ℕ → ℝ × ℝ → M → ℝ} {U D : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hD : IsCompact D) (hDU : D ⊆ U) (hdata : ChartDataConverge ω J Ks Kt U D)
    (hJt : ∀ p, ∀ z ∈ D, ∀ x : M, (hω.symplecticFormAt x).Tames (J p z x)) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℝ × ℝ → M⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃r : ℝ⦄, 0 < r →
      ball z₀ r ⊆ D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ r) →
      (∀ y ∈ ball z₀ r, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p y (u y))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      IntegrableOn (ω.floerEnergyDensity (Ks p) (Kt p) u) (ball z₀ r) →
      r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity (Ks p) (Kt p) u y < δ →
      r ^ 2 * ‖fderiv ℝ (ι ∘ u) z₀‖ ^ 2 ≤
          C * (r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity (Ks p) (Kt p) u y) ∧
        r ^ 2 * ω.floerEnergyDensity (Ks p) (Kt p) u z₀ ≤
          C * (r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity (Ks p) (Kt p) u y) := by
  classical
  obtain ⟨δ₁, hδ₁, K, hK0, hder⟩ :=
    exists_uniform_sq_mul_norm_fderiv_comp_le hω hι hιe hU hD hDU hdata hJt
  -- Chart windows, chart estimates, a finite cover and its Lebesgue number.
  choose ρ hρ hρK using fun α : M ↦ exists_closedBall_subset_extChartAt_target (I := I) α
  set Kw : M → Set E := fun α ↦ closedBall (extChartAt I α α) (ρ α) with hKw
  set V : M → Set M := fun α ↦
    (extChartAt I α).source ∩ extChartAt I α ⁻¹' ball (extChartAt I α α) (ρ α) with hV
  have hVo : ∀ α : M, IsOpen (V α) := fun α ↦ isOpen_extChartAt_preimage' α isOpen_ball
  have hVα : ∀ α : M, α ∈ V α := fun α ↦ ⟨mem_extChartAt_source α, mem_ball_self (hρ α)⟩
  have hVK : ∀ α : M, V α ⊆ (extChartAt I α).source ∩ extChartAt I α ⁻¹' Kw α :=
    fun α _ hx ↦ ⟨hx.1, ball_subset_closedBall hx.2⟩
  have hW : ∀ α : M, IsOpen (U ×ˢ (extChartAt I α).target) :=
    fun α ↦ hU.prod (isOpen_extChartAt_target α)
  have hDKW : ∀ α : M, D ×ˢ Kw α ⊆ U ×ˢ (extChartAt I α).target :=
    fun α ↦ prod_mono hDU (hρK α)
  have hmv := fun α : M ↦ exists_uniform_sq_mul_floerEnergyDensity_le hω α (hW α)
    (hdata α).1 (hdata α).2.1 (hdata α).2.2.1 hD (isCompact_closedBall _ _) (hρK α) (hDKW α)
    (fun q hq ↦ (hdata α).2.2.2.1 q ⟨hq.1, hρK α hq.2⟩)
    (fun q hq ↦ (hdata α).2.2.2.2.1 q ⟨hq.1, hρK α hq.2⟩)
    (fun q hq ↦ (hdata α).2.2.2.2.2 q ⟨hq.1, hρK α hq.2⟩)
    (fun p z hz _ _ ↦ hJt p z hz _)
  choose δα hδα Cα hCα hmvα using hmv
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun x _ ↦ mem_iUnion.2 ⟨x, hVα x⟩)
  choose O hOo hOV using fun α ↦ hιe.isInducing.isOpen_iff.1 (hVo α)
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric (s := range ι)
    (c := fun α : S ↦ O α) (isCompact_range hι.continuous) (fun _ ↦ hOo _) (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨α, hαS, hx⟩ := mem_iUnion₂.1 (hS (mem_univ x))
      exact mem_iUnion.2 ⟨⟨α, hαS⟩, by rw [← hOV] at hx; exact hx⟩)
  have hleb' : ∀ x : M, ∃ α ∈ S, ∀ y : M, dist (ι y) (ι x) < η → y ∈ V α := by
    intro x
    obtain ⟨⟨α, hαS⟩, hball⟩ := hleb (ι x) ⟨x, rfl⟩
    exact ⟨α, hαS, fun y hy ↦ by rw [← hOV]; exact hball hy⟩
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ := exists_pos_le_of_finset S δα (fun α _ ↦ hδα α)
  obtain ⟨K₂, hK₂, hK₂ge⟩ := exists_nonneg_ge_of_finset S Cα
  -- The scale of the second square.
  set β := 2 * Real.sqrt (K * δ₁) + 1 with hβ
  have hβ0 : 0 < β := by positivity
  set c := min (1 / 4 : ℝ) (η / (4 * β)) with hc
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  have hc4 : c ≤ 1 / 4 := min_le_left _ _
  have hcβ : c * β ≤ η / 4 := by
    have h := min_le_right (1 / 4 : ℝ) (η / (4 * β))
    rw [← hc, le_div_iff₀ (by positivity)] at h
    linarith
  set δ := min δ₁ δ₀ with hδ
  refine ⟨δ, lt_min hδ₁ hδ₀, max K (K₂ / c ^ 2), by positivity, ?_⟩
  intro p u z₀ r hr hrD hu hfl hint hE
  set e := ω.floerEnergyDensity (Ks p) (Kt p) u
  set En := ∫ y in ball z₀ r, e y
  have he0 : ∀ y ∈ ball z₀ r, 0 ≤ e y := fun y hy ↦
    SmoothTwoForm.floerEnergyDensity_nonneg hω (hJt p y (hrD hy) (u y)) (hfl y hy)
  have hE0 : 0 ≤ En := setIntegral_nonneg measurableSet_ball he0
  have hEδ : r ^ 2 + En < δ := hE
  have hI : 0 ≤ r ^ 2 + En := by positivity
  have hderz := hder hr hrD hu hfl hint (hEδ.trans_le (min_le_left _ _))
  refine ⟨hderz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hI), ?_⟩
  -- The derivative bound on the half-size squares.
  have hhalf : ∀ y ∈ ball z₀ (r / 2), r * ‖fderiv ℝ (ι ∘ u) y‖ ≤ β := by
    intro y hy
    have hsub : ball y (r / 2) ⊆ ball z₀ r := fun w hw ↦ by
      rw [mem_ball] at hw hy ⊢
      linarith [dist_triangle w y z₀]
    have hEy : ∫ w in ball y (r / 2), e w ≤ En :=
      setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_ball he0)
        hsub.eventuallySubset
    have hsm : (r / 2) ^ 2 + ∫ w in ball y (r / 2), e w < δ₁ := by
      have : (r / 2) ^ 2 ≤ r ^ 2 := by nlinarith
      exact lt_of_le_of_lt (by linarith) (hEδ.trans_le (min_le_left _ _))
    have h := hder (p := p) (half_pos hr) (hsub.trans hrD) (hu.mono hsub)
      (fun w hw ↦ hfl w (hsub hw)) (hint.mono_set hsub) hsm
    have h2 : (r * ‖fderiv ℝ (ι ∘ u) y‖) ^ 2 ≤ 4 * K * δ₁ := by
      have hb : K * ((r / 2) ^ 2 + ∫ w in ball y (r / 2), e w) ≤ K * δ₁ :=
        mul_le_mul_of_nonneg_left hsm.le hK0
      nlinarith
    have hsq : Real.sqrt ((r * ‖fderiv ℝ (ι ∘ u) y‖) ^ 2) ≤ Real.sqrt (4 * K * δ₁) :=
      Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq (by positivity)] at hsq
    have h4 : Real.sqrt (4 * K * δ₁) = 2 * Real.sqrt (K * δ₁) := by
      rw [show 4 * K * δ₁ = 2 ^ 2 * (K * δ₁) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hβ]
    linarith
  -- The second square has image inside one chart window.
  set a := c * r with ha_def
  have ha : 0 < a := by positivity
  have har : a ≤ r / 4 := by rw [ha_def]; nlinarith
  have hcl : closedBall z₀ a ⊆ ball z₀ (r / 2) := closedBall_subset_ball (by linarith)
  have hcl' : closedBall z₀ a ⊆ ball z₀ r := hcl.trans (ball_subset_ball (by linarith))
  have hιu : ContDiffOn ℝ 1 (ι ∘ u) (ball z₀ r) :=
    contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn (hu.of_le (by norm_num)))
  obtain ⟨α, hαS, hαV⟩ := hleb' (u z₀)
  have hclose : ∀ y ∈ closedBall z₀ a, dist (ι (u y)) (ι (u z₀)) < η := by
    intro y hy
    have hdiff : ∀ w ∈ closedBall z₀ a, DifferentiableAt ℝ (ι ∘ u) w := fun w hw ↦
      (hιu.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds (hcl' hw))
    have hbd : ∀ w ∈ closedBall z₀ a, ‖fderiv ℝ (ι ∘ u) w‖ ≤ β / r := fun w hw ↦ by
      rw [le_div_iff₀ hr, mul_comm]
      exact hhalf w (hcl hw)
    have h := (convex_closedBall z₀ a).norm_image_sub_le_of_norm_fderiv_le hdiff hbd
      (mem_closedBall_self ha.le) hy
    rw [dist_eq_norm]
    have hy' : ‖y - z₀‖ ≤ a := by rw [← dist_eq_norm]; exact hy
    calc ‖ι (u y) - ι (u z₀)‖ = ‖(ι ∘ u) y - (ι ∘ u) z₀‖ := rfl
      _ ≤ β / r * ‖y - z₀‖ := h
      _ ≤ β / r * a := by gcongr
      _ = c * β := by rw [ha_def]; field_simp
      _ < η := by linarith
  have hmaps : MapsTo u (closedBall z₀ a) (V α) := fun y hy ↦ hαV (u y) (hclose y hy)
  have hball_sub : ball z₀ a ⊆ ball z₀ r := ball_subset_closedBall.trans hcl'
  set O' := ball z₀ r ∩ u ⁻¹' (extChartAt I α).source
  have hO' : IsOpen O' :=
    hu.continuousOn.isOpen_inter_preimage isOpen_ball (isOpen_extChartAt_source α)
  have hψu : ContDiffOn ℝ 3 (extChartAt I α ∘ u) O' :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (n := 3)).comp
      (hu.mono inter_subset_left) fun y hy ↦ by
        rw [mem_preimage, ← extChartAt_source I]; exact hy.2)
  have hclO : closedBall z₀ a ⊆ O' := fun y hy ↦ ⟨hcl' hy, (hmaps hy).1⟩
  have hcd : ContinuousOn (fun y ↦ fderiv ℝ (extChartAt I α ∘ u) y stdComplexLineReal)
      (closedBall z₀ a) :=
    ((hψu.continuousOn_fderiv_of_isOpen hO' (by norm_num)).clm_apply continuousOn_const).mono hclO
  have hEsub : ∫ y in ball z₀ a, e y ≤ En :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_ball he0)
      hball_sub.eventuallySubset
  have ha2 : a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ha.le (by linarith) 2
  have hsmall : a ^ 2 + ∫ y in ball z₀ a, e y < δα α :=
    lt_of_le_of_lt (by linarith) (hEδ.trans_le ((min_le_right _ _).trans (hδ₀le α hαS)))
  obtain ⟨hdens, -⟩ := hmvα α (p := p) ha.le (hball_sub.trans hrD) (hu.mono hball_sub) hcd
    (fun y hy ↦ hfl y (hball_sub hy)) (fun y hy ↦ hVK α (hmaps (ball_subset_closedBall hy)))
    (hint.mono_set hball_sub) hsmall
  -- Return to the original scale.
  have hz0 : 0 ≤ e z₀ := he0 z₀ (mem_ball_self hr)
  have hCa : Cα α ≤ K₂ := hK₂ge α hαS
  have h1 : c ^ 2 * (r ^ 2 * e z₀) ≤ K₂ * (r ^ 2 + En) := by
    calc c ^ 2 * (r ^ 2 * e z₀) = a ^ 2 * e z₀ := by rw [ha_def]; ring
      _ ≤ Cα α * (a ^ 2 + ∫ y in ball z₀ a, e y) := hdens
      _ ≤ K₂ * (r ^ 2 + En) := mul_le_mul hCa (by linarith)
          (add_nonneg (sq_nonneg a) (setIntegral_nonneg measurableSet_ball
            fun y hy ↦ he0 y (hball_sub hy))) hK₂
  have hc2 : 0 < c ^ 2 := by positivity
  calc r ^ 2 * e z₀ ≤ K₂ / c ^ 2 * (r ^ 2 + En) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc2]
        linarith
    _ ≤ max K (K₂ / c ^ 2) * (r ^ 2 + En) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hI

end JainFirst.Unconditional.Extraction.SmallEnergy
