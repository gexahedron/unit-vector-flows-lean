module

public import JainFirst.Unconditional.Extraction.SmallEnergy.ChartTransfer
public import TauCeti.Analysis.Hofer

/-!
# Small energy, interior: the chart-free mean-value inequality on a compact target

McDuff–Salamon Lemma 4.3.1 (i) (with §8.1 and Remark 4.3.2) on a compact manifold `M`, for
Floer solutions `(du - X_K)^{0,1} = 0` with data converging in `C²` in every chart
(`ChartDataConverge`), and no assumption on the image of the disc: there are `δ > 0` and `C ≥ 0`
such that every solution on a square `B_r(z₀) ⊆ D` with `r² + ∫_{B_r(z₀)} e(u) < δ` satisfies
`r² ‖d(ι ∘ u)(z₀)‖² ≤ C (r² + ∫ e(u))` (`exists_uniform_sq_mul_norm_fderiv_comp_le`) for a
`C¹` embedding `ι` of `M` into a normed space.

The image hypothesis of the chart estimate is removed as in McDuff–Salamon §4.2–4.3: Hofer's
lemma (`TauCeti.hofer_of_continuousOn_closedBall`) selects a point `x'` and a scale on which
`‖d(ι ∘ u)‖` is at most twice its value at `x'`; on a disc of radius `a ≤ η / (4 ‖d(ι∘u)(x')‖)`
the image has diameter below the Lebesgue number `η` of a finite cover of `ι(M)` by chart
windows, and the chart estimate there either bounds the derivative at the original centre or
contradicts the smallness of the energy.
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set Topology TauCeti
open scoped Manifold OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The domain-dependent data `J p`, `Ks p`, `Kt p` read in every chart of `M` are `C²` on
`U × target` and converge in `C²` (as `p → ∞` in `OnePoint ℕ`) at every point of `D × target`. -/
def ChartDataConverge (ω : SmoothTwoForm I M)
    (J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (Ks Kt : OnePoint ℕ → ℝ × ℝ → M → ℝ) (U D : Set (ℝ × ℝ)) : Prop :=
  ∀ α : M,
    (∀ p, ContDiffOn ℝ 2 (TauCeti.Floer.almostComplexInChartAt I α (J p))
      (U ×ˢ (extChartAt I α).target)) ∧
    (∀ p, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (Ks p))
      (U ×ˢ (extChartAt I α).target)) ∧
    (∀ p, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (Kt p))
      (U ×ˢ (extChartAt I α).target)) ∧
    (∀ q ∈ D ×ˢ (extChartAt I α).target, TendstoContDiffAt ℝ 2
      (fun m : ℕ ↦ TauCeti.Floer.almostComplexInChartAt I α (J m))
      (TauCeti.Floer.almostComplexInChartAt I α (J ∞)) atTop q) ∧
    (∀ q ∈ D ×ˢ (extChartAt I α).target, TendstoContDiffAt ℝ 2
      (fun m : ℕ ↦ ω.hamiltonianVectorFieldInChartAt α (Ks m))
      (ω.hamiltonianVectorFieldInChartAt α (Ks ∞)) atTop q) ∧
    (∀ q ∈ D ×ˢ (extChartAt I α).target, TendstoContDiffAt ℝ 2
      (fun m : ℕ ↦ ω.hamiltonianVectorFieldInChartAt α (Kt m))
      (ω.hamiltonianVectorFieldInChartAt α (Kt ∞)) atTop q)

omit [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M] in
/-- Joint continuity of a family converging in `C²` on a window inside an open set of `C²`
regularity. -/
theorem continuousOn_onePoint_window {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : OnePoint ℕ → (ℝ × ℝ) × E → Y} {W S : Set ((ℝ × ℝ) × E)} (hW : IsOpen W)
    (hG : ∀ p, ContDiffOn ℝ 2 (G p) W) (hS : S ⊆ W)
    (hGc : ∀ q ∈ S, TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ G m) (G ∞) atTop q) :
    ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦ G q.1 q.2) (univ ×ˢ S) :=
  continuousOn_onePoint_apply (fun p _ hq ↦ (hG p).contDiffAt (hW.mem_nhds (hS hq))) hGc

variable [I.Boundaryless] [CompactSpace M] {ω : SmoothTwoForm I M}

/-- **Chart-free small-energy derivative estimate** (McDuff–Salamon Lemma 4.3.1 (i), §8.1,
Remark 4.3.2). -/
theorem exists_uniform_sq_mul_norm_fderiv_comp_le (hω : ω.IsNondegenerate) {ι : M → F}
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
        C * (r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity (Ks p) (Kt p) u y) := by
  classical
  -- Chart windows.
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
  -- The chart estimate at every chart.
  have hmv := fun α : M ↦ exists_uniform_sq_mul_floerEnergyDensity_le hω α (hW α)
    (hdata α).1 (hdata α).2.1 (hdata α).2.2.1 hD (isCompact_closedBall _ _) (hρK α) (hDKW α)
    (fun q hq ↦ (hdata α).2.2.2.1 q ⟨hq.1, hρK α hq.2⟩)
    (fun q hq ↦ (hdata α).2.2.2.2.1 q ⟨hq.1, hρK α hq.2⟩)
    (fun q hq ↦ (hdata α).2.2.2.2.2 q ⟨hq.1, hρK α hq.2⟩)
    (fun p z hz _ _ ↦ hJt p z hz _)
  choose δα hδα Cα hCα hmvα using hmv
  -- The ambient derivative is controlled by the chart derivative.
  have htr := fun α : M ↦ exists_uniform_norm_fderiv_comp_sq_le_chart (ω := ω) hι α hD
    (isCompact_closedBall _ _) (hρK α)
    (continuousOn_onePoint_window (hW α) (hdata α).1 (hDKW α)
      fun q hq ↦ (hdata α).2.2.2.1 q ⟨hq.1, hρK α hq.2⟩)
    (continuousOn_onePoint_window (hW α) (hdata α).2.1 (hDKW α)
      fun q hq ↦ (hdata α).2.2.2.2.1 q ⟨hq.1, hρK α hq.2⟩)
    (continuousOn_onePoint_window (hW α) (hdata α).2.2.1 (hDKW α)
      fun q hq ↦ (hdata α).2.2.2.2.2 q ⟨hq.1, hρK α hq.2⟩)
  choose Aα hAα Bα hBα htrα using htr
  -- A finite cover and its Lebesgue number in the ambient space.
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
  obtain ⟨K₁, hK₁, hK₁ge⟩ := exists_nonneg_ge_of_finset S (fun α ↦ Aα α * Cα α + Bα α)
  set δ := min δ₀ (η ^ 2 / (16 * (K₁ + 1))) with hδ
  refine ⟨δ, lt_min hδ₀ (by positivity), 16 * K₁, by positivity, ?_⟩
  intro p u z₀ r hr hrD hu hfl hint hE
  set e := ω.floerEnergyDensity (Ks p) (Kt p) u
  set En := ∫ y in ball z₀ r, e y
  have he0 : ∀ y ∈ ball z₀ r, 0 ≤ e y := fun y hy ↦
    SmoothTwoForm.floerEnergyDensity_nonneg hω (hJt p y (hrD hy) (u y)) (hfl y hy)
  have hE0 : 0 ≤ En := setIntegral_nonneg measurableSet_ball he0
  have hEδ : r ^ 2 + En < δ := hE
  -- Regularity of the ambient map.
  have hιu : ContDiffOn ℝ 1 (ι ∘ u) (ball z₀ r) :=
    contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn (hu.of_le (by norm_num)))
  set ϕ : ℝ × ℝ → ℝ := fun y ↦ ‖fderiv ℝ (ι ∘ u) y‖ with hϕ
  have hϕc : ContinuousOn ϕ (ball z₀ r) :=
    (hιu.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).norm
  -- Hofer's lemma on the closed ball of radius `3r/4`.
  set ε := r / 4 with hε_def
  have hε : 0 < ε := by positivity
  have h3 : closedBall z₀ (3 * ε) ⊆ ball z₀ r := closedBall_subset_ball (by linarith)
  obtain ⟨ε', hε', x', hε'ε, hx', hϕx, hmax⟩ :=
    hofer_of_continuousOn_closedBall z₀ hε (hϕc.mono h3) (fun y _ ↦ norm_nonneg _)
  have hsub : closedBall x' ε' ⊆ ball z₀ r := fun y hy ↦ by
    rw [mem_closedBall] at hy
    rw [mem_ball]
    have := dist_triangle y x' z₀
    linarith
  have hϕle : ∀ y ∈ closedBall x' ε', ϕ y ≤ 2 * ϕ x' :=
    fun y hy ↦ hmax y (by rw [dist_comm]; exact hy)
  have hϕ0 : 0 ≤ ϕ z₀ := norm_nonneg _
  change r ^ 2 * ϕ z₀ ^ 2 ≤ 16 * K₁ * (r ^ 2 + En)
  rcases (norm_nonneg (fderiv ℝ (ι ∘ u) x')).eq_or_lt with h0 | hpos
  · have hz : ϕ z₀ = 0 := by
      have : ε * ϕ z₀ ≤ 0 := by
        have h1 : ε' * ϕ x' = 0 := by simp [hϕ, ← h0]
        linarith
      nlinarith
    rw [hz]
    have : 0 ≤ 16 * K₁ * (r ^ 2 + En) := by positivity
    simpa using this
  set Mx := ϕ x' with hMx
  set a := min ε' (η / (4 * Mx)) with ha_def
  have ha : 0 < a := lt_min hε' (by positivity)
  have haε' : a ≤ ε' := min_le_left _ _
  have haη : a * (4 * Mx) ≤ η := by
    have := min_le_right ε' (η / (4 * Mx))
    rwa [← ha_def, le_div_iff₀ (by positivity)] at this
  have hcl : closedBall x' a ⊆ closedBall x' ε' := closedBall_subset_closedBall haε'
  -- On the closed ball of radius `a` the ambient image stays within `η / 2`.
  obtain ⟨α, hαS, hαV⟩ := hleb' (u x')
  have hclose : ∀ y ∈ closedBall x' a, dist (ι (u y)) (ι (u x')) < η := by
    intro y hy
    have hdiff : ∀ w ∈ closedBall x' a, DifferentiableAt ℝ (ι ∘ u) w := fun w hw ↦
      (hιu.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds (hsub (hcl hw)))
    have hbd : ∀ w ∈ closedBall x' a, ‖fderiv ℝ (ι ∘ u) w‖ ≤ 2 * Mx :=
      fun w hw ↦ hϕle w (hcl hw)
    have h := (convex_closedBall x' a).norm_image_sub_le_of_norm_fderiv_le hdiff hbd
      (mem_closedBall_self ha.le) hy
    rw [dist_eq_norm]
    have hy' : ‖y - x'‖ ≤ a := by rw [← dist_eq_norm]; exact hy
    calc ‖ι (u y) - ι (u x')‖ = ‖(ι ∘ u) y - (ι ∘ u) x'‖ := rfl
      _ ≤ 2 * Mx * ‖y - x'‖ := h
      _ ≤ 2 * Mx * a := by gcongr
      _ < η := by nlinarith
  have hmaps : MapsTo u (closedBall x' a) (V α) := fun y hy ↦ hαV (u y) (hclose y hy)
  have hball_sub : ball x' a ⊆ ball z₀ r := ball_subset_closedBall.trans (hcl.trans hsub)
  have hx'b : x' ∈ ball z₀ r := hsub (mem_closedBall_self hε'.le)
  -- Continuity of the chart derivative on the closed ball.
  set O' := ball z₀ r ∩ u ⁻¹' (extChartAt I α).source
  have hO' : IsOpen O' :=
    hu.continuousOn.isOpen_inter_preimage isOpen_ball (isOpen_extChartAt_source α)
  have hψu : ContDiffOn ℝ 3 (extChartAt I α ∘ u) O' :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (n := 3)).comp
      (hu.mono inter_subset_left) fun y hy ↦ by
        rw [mem_preimage, ← extChartAt_source I]; exact hy.2)
  have hclO : closedBall x' a ⊆ O' := fun y hy ↦ ⟨hsub (hcl hy), (hmaps hy).1⟩
  have hcd : ContinuousOn (fun y ↦ fderiv ℝ (extChartAt I α ∘ u) y stdComplexLineReal)
      (closedBall x' a) :=
    ((hψu.continuousOn_fderiv_of_isOpen hO' (by norm_num)).clm_apply continuousOn_const).mono hclO
  -- The chart estimate on the small ball.
  have hEsub : ∫ y in ball x' a, e y ≤ En :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_ball he0)
      hball_sub.eventuallySubset
  have har : a ≤ r := haε'.trans (hε'ε.trans (by linarith))
  have ha2 : a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ha.le har 2
  have hsmall : a ^ 2 + ∫ y in ball x' a, e y < δα α :=
    lt_of_le_of_lt (by linarith) (hEδ.trans_le ((min_le_left _ _).trans (hδ₀le α hαS)))
  obtain ⟨-, hder⟩ := hmvα α (p := p) ha.le (hball_sub.trans hrD) (hu.mono hball_sub) hcd
    (fun y hy ↦ hfl y (hball_sub hy)) (fun y hy ↦ hVK α (hmaps (ball_subset_closedBall hy)))
    (hint.mono_set hball_sub) hsmall
  have hx'V := hVK α (hmaps (mem_closedBall_self ha.le))
  have htrx := htrα α (p := p) (hrD hx'b) hx'V.1 hx'V.2
    ((hu.mdifferentiableOn (by norm_num)).mdifferentiableAt (isOpen_ball.mem_nhds hx'b))
    (hfl x' hx'b)
  -- `a² Mx² ≤ K₁ (r² + E)`.
  set g := ‖fderiv ℝ (extChartAt I α ∘ u) x' stdComplexLineReal‖ ^ 2
  have hK : Aα α * Cα α + Bα α ≤ K₁ := hK₁ge α hαS
  have key : a ^ 2 * Mx ^ 2 ≤ K₁ * (r ^ 2 + En) := by
    have h1 : a ^ 2 * Mx ^ 2 ≤ Aα α * (a ^ 2 * g) + Bα α * a ^ 2 := by
      have := mul_le_mul_of_nonneg_left htrx (sq_nonneg a)
      nlinarith
    have hIa : 0 ≤ ∫ y in ball x' a, e y := setIntegral_nonneg measurableSet_ball
      fun y hy ↦ he0 y (hball_sub hy)
    have h2 : Aα α * (a ^ 2 * g) ≤ Aα α * Cα α * (a ^ 2 + ∫ y in ball x' a, e y) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hder (hAα α)
    have h3 : a ^ 2 + ∫ y in ball x' a, e y ≤ r ^ 2 + En := by linarith
    have hAC : 0 ≤ Aα α * Cα α := mul_nonneg (hAα α) (hCα α)
    calc a ^ 2 * Mx ^ 2 ≤ Aα α * Cα α * (a ^ 2 + ∫ y in ball x' a, e y) + Bα α * a ^ 2 := by
          linarith
      _ ≤ (Aα α * Cα α + Bα α) * (r ^ 2 + En) := by
          nlinarith [mul_le_mul_of_nonneg_left h3 hAC, mul_le_mul_of_nonneg_left ha2 (hBα α),
            mul_nonneg (hBα α) hE0]
      _ ≤ K₁ * (r ^ 2 + En) := mul_le_mul_of_nonneg_right hK (by positivity)
  have hM0 : Mx ≠ 0 := hpos.ne'
  by_cases hcase : ε' ≤ η / (4 * Mx)
  · have haeq : a = ε' := min_eq_left hcase
    have h1 : ε * ϕ z₀ ≤ a * Mx := by rw [haeq]; exact hϕx
    have h2 : (ε * ϕ z₀) ^ 2 ≤ (a * Mx) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have hr4 : r = 4 * ε := by rw [hε_def]; ring
    calc r ^ 2 * ϕ z₀ ^ 2 = 16 * (ε * ϕ z₀) ^ 2 := by rw [hr4]; ring
      _ ≤ 16 * (a * Mx) ^ 2 := by gcongr
      _ = 16 * (a ^ 2 * Mx ^ 2) := by ring
      _ ≤ 16 * (K₁ * (r ^ 2 + En)) := by gcongr
      _ = 16 * K₁ * (r ^ 2 + En) := by ring
  · exfalso
    have haeq : a = η / (4 * Mx) := min_eq_right (le_of_not_ge hcase)
    have haM : a * Mx = η / 4 := by rw [haeq, ← div_div, div_mul_cancel₀ _ hM0]
    have h1 : η ^ 2 / 16 ≤ K₁ * (r ^ 2 + En) := by
      have h' : (a * Mx) ^ 2 = η ^ 2 / 16 := by rw [haM]; ring
      calc η ^ 2 / 16 = a ^ 2 * Mx ^ 2 := by rw [← h']; ring
        _ ≤ K₁ * (r ^ 2 + En) := key
    have hδ2 : r ^ 2 + En < η ^ 2 / (16 * (K₁ + 1)) := hEδ.trans_le (min_le_right _ _)
    have h3 : K₁ * (r ^ 2 + En) ≤ K₁ * (η ^ 2 / (16 * (K₁ + 1))) :=
      mul_le_mul_of_nonneg_left hδ2.le hK₁
    have h4 : K₁ * (η ^ 2 / (16 * (K₁ + 1))) = η ^ 2 / 16 - η ^ 2 / (16 * (K₁ + 1)) := by
      field_simp
      ring
    have h5 : 0 < η ^ 2 / (16 * (K₁ + 1)) := by positivity
    linarith

end JainFirst.Unconditional.Extraction.SmallEnergy
