module

public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryLocalDensity

/-!
# Small energy, boundary: the chart-free estimate for the derivative and the density

McDuff–Salamon, *J-holomorphic curves*, 2nd ed., Lemma 4.3.1 (ii) with §8.1 and Remark 4.3.2,
chart-free on a compact target and without image hypothesis (Frauenfelder–Zehmisch, arXiv
1403.6139v2, §2.2: relative half-balls `B_r(z) ∩ H`): for data with chart representatives on a
half-plane window (`HalfChartDataConverge`), the boundary structure `J₀` and zero tangential
perturbation on the edge, and a compact embedded Lagrangian, there are `δ > 0`, `C ≥ 0` such that
for the members near `∞` every solution on a relative square `B_r(z₀) ∩ H ⊆ D`, `C³` up to the
edge, with edge values on the Lagrangian and `r² + ∫_{B_r(z₀) ∩ H} e < δ`, satisfies
`r² ‖d(ι ∘ u)(z₀)‖² ≤ C (r² + ∫ e)` and `r² e_H(u)(z₀) ≤ C (r² + ∫ e)`, derivatives within `H`
(`exists_uniform_smallEnergy_boundary`). Here `e_H` is `floerEnergyDensityWithin`, which equals
the Floer energy density off the edge and is the meaningful density at edge points.

The derivative clause is `exists_uniform_sq_mul_norm_fderivWithin_comp_le_boundary`. Applied on
the half-size relative squares about the points of `B_{r/2}(z₀) ∩ H` it bounds
`‖d(ι ∘ u)‖` there by a multiple of `1 / r`, so a relative ball about `z₀` of radius a fixed
multiple `a = c r` has image in one interior chart window or one boundary window; there the local
density bounds `exists_interior_local_density_bound` and `exists_boundary_local_density_bound`
apply (the same second step as `exists_uniform_smallEnergy_interior` for clause SE-I).
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter Function MeasureTheory Metric Real Set Topology TauCeti
open scoped Manifold OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

variable {E H M F H' N Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' (⊤ : ℕ∞) N] [CompactSpace N]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ω : SmoothTwoForm I M}

/-- **Clause SE-B: chart-free boundary small-energy estimate** for the derivative and the energy
density within `H` (McDuff–Salamon Lemma 4.3.1 (ii), §8.1, Remark 4.3.2; Frauenfelder–Zehmisch
§2.2), uniformly for the members near `∞` of a family with chart representatives. -/
theorem exists_uniform_smallEnergy_boundary (hω : ω.IsNondegenerate) {ι : M → Y}
    (hι : ContMDiff I 𝓘(ℝ, Y) 1 ι) (hιe : Topology.IsEmbedding ι)
    {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Tames J₀)
    {i : N → M} (hL : hω.IsLagrangianEmbedding I' i)
    {J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : OnePoint ℕ → ℝ × ℝ → M → ℝ} {U D : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hD : IsCompact D) (hDU : D ⊆ U) (hDH : D ⊆ upperHalf)
    (hdata : HalfChartDataConverge ω J Ks Kt U)
    (hJt : ∀ p, ∀ z ∈ D, ∀ x : M, (hω.symplecticFormAt x).Tames (J p z x))
    (hJb : ∀ p, ∀ z ∈ U, z.2 = 0 → ∀ x, J p z x = J₀.almostComplexStructureAt x)
    (hKb : ∀ p, ∀ z ∈ U, z.2 = 0 → ∀ x, Ks p z x = 0) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ),
      ∀ ⦃u : ℝ × ℝ → M⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃r : ℝ⦄, 0 < r → z₀ ∈ upperHalf →
      ball z₀ r ∩ upperHalf ⊆ D →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ r ∩ upperHalf) →
      (∀ y ∈ ball z₀ r, 0 < y.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J p y (u y)) (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      (∀ y ∈ ball z₀ r, y.2 = 0 → u y ∈ range i) →
      IntegrableOn (ω.floerEnergyDensity (Ks p) (Kt p) u) (ball z₀ r ∩ upperHalf) →
      r ^ 2 + ∫ y in ball z₀ r ∩ upperHalf, ω.floerEnergyDensity (Ks p) (Kt p) u y < δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ u) upperHalf z₀‖ ^ 2 ≤
          C * (r ^ 2 + ∫ y in ball z₀ r ∩ upperHalf, ω.floerEnergyDensity (Ks p) (Kt p) u y) ∧
        r ^ 2 * floerEnergyDensityWithin ω (Ks p) (Kt p) u upperHalf z₀ ≤
          C * (r ^ 2 + ∫ y in ball z₀ r ∩ upperHalf, ω.floerEnergyDensity (Ks p) (Kt p) u y) := by
  classical
  obtain ⟨δ₁, hδ₁, K, hK0, hder⟩ := exists_uniform_sq_mul_norm_fderivWithin_comp_le_boundary
    hω hι hιe hJ₀ hL hU hD hDU hDH hdata hJt hJb hKb
  -- Interior windows and their Lebesgue number.
  choose V hV hαV δα hδα Kα hKα hlocα using fun α : M ↦
    exists_interior_local_density_bound hω hU hD hDU hDH hdata hJt α
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover V hV (fun x _ ↦ mem_iUnion.2 ⟨x, hαV x⟩)
  choose O hOo hOV using fun α ↦ hιe.isInducing.isOpen_iff.1 (hV α)
  obtain ⟨η₁, hη₁, hleb₁⟩ := lebesgue_number_lemma_of_metric (s := range ι)
    (c := fun α : S ↦ O α) (isCompact_range hι.continuous) (fun _ ↦ hOo _) (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨α, hαS, hx⟩ := mem_iUnion₂.1 (hS (mem_univ x))
      exact mem_iUnion.2 ⟨⟨α, hαS⟩, by rw [← hOV] at hx; exact hx⟩)
  have hleb₁' : ∀ x : M, ∃ α ∈ S, ∀ y : M, dist (ι y) (ι x) < η₁ → y ∈ V α := by
    intro x
    obtain ⟨⟨α, hαS⟩, hball⟩ := hleb₁ (ι x) ⟨x, rfl⟩
    exact ⟨α, hαS, fun y hy ↦ by rw [← hOV]; exact hball hy⟩
  -- Boundary windows.
  set B : Set (ℂ × N) := {q | equivRealProdCLM q.1 ∈ D ∧ q.1.im = 0} with hB_def
  have hBU : ∀ q ∈ B, equivRealProdCLM q.1 ∈ U := fun q hq ↦ hDU hq.1
  choose! Ob hOb hnOb εb hεb δb hδb Kb hKb hevb using fun q : ℂ × N ↦
    fun hq : q ∈ B ↦ exists_boundary_local_density_bound hω hJ₀ hL hU hD hDU hDH hdata hJt
      hJb hKb q.2 (hBU q hq) hq.2
  have hBc : IsCompact B := by
    have h1 : IsCompact (equivRealProdCLM ⁻¹' D ∩ {ζ : ℂ | ζ.im = 0}) :=
      ((equivRealProdCLM : ℂ ≃L[ℝ] ℝ × ℝ).toHomeomorph.isCompact_preimage.2 hD).inter_right
        (isClosed_eq continuous_im continuous_const)
    have : B = (equivRealProdCLM ⁻¹' D ∩ {ζ : ℂ | ζ.im = 0}) ×ˢ (univ : Set N) := by
      ext q; simp [hB_def]
    rw [this]; exact h1.prod isCompact_univ
  have hic : Continuous i := hL.isImmersion.contMDiff.continuous
  set κb : ℂ × N → ℂ × Y := fun q ↦ (q.1, ι (i q.2)) with hκb_def
  have hκc : Continuous κb := continuous_fst.prodMk (hι.continuous.comp (hic.comp continuous_snd))
  have hKbc : IsCompact (κb '' B) := hBc.image hκc
  have hOb' : ∀ q ∈ B, ∃ O' : Set Y, IsOpen O' ∧ ι ⁻¹' O' = Ob q := fun q hq ↦
    hιe.isInducing.isOpen_iff.1 (hOb q hq)
  choose! Ob' hOb'o hOb'V using hOb'
  set Wb : B → Set (ℂ × Y) := fun q ↦ ball q.1.1 (εb q.1) ×ˢ Ob' q.1 with hWb_def
  have hWbo : ∀ q : B, IsOpen (Wb q) := fun q ↦ isOpen_ball.prod (hOb'o q.1 q.2)
  have hcov : κb '' B ⊆ ⋃ q : B, Wb q := by
    rintro _ ⟨q, hq, rfl⟩
    refine mem_iUnion.2 ⟨⟨q, hq⟩, mem_ball_self (hεb q hq), ?_⟩
    change ι (i q.2) ∈ Ob' q
    rw [← mem_preimage, hOb'V q hq]
    exact hnOb q hq
  obtain ⟨T, hT⟩ := hKbc.elim_finite_subcover Wb hWbo hcov
  obtain ⟨lam, hlam, hlebb⟩ := lebesgue_number_lemma_of_metric (s := κb '' B)
    (c := fun q : T ↦ Wb q) hKbc (fun _ ↦ hWbo _) (by
      intro k hk
      obtain ⟨q, hqT, hk'⟩ := mem_iUnion₂.1 (hT hk)
      exact mem_iUnion.2 ⟨⟨q, hqT⟩, hk'⟩)
  -- Uniform constants.
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ := exists_pos_le_of_finset S δα (fun α _ ↦ hδα α)
  obtain ⟨δ₂, hδ₂, hδ₂le⟩ := exists_pos_le_of_finset T (fun q ↦ δb q.1)
    (fun q _ ↦ hδb q.1 q.2)
  obtain ⟨K₀, hK₀, hK₀ge⟩ := exists_nonneg_ge_of_finset S Kα
  obtain ⟨K₁, hK₁, hK₁ge⟩ := exists_nonneg_ge_of_finset T (fun q ↦ Kb q.1)
  set η := min η₁ (lam / 2) with hη_def
  have hη : 0 < η := lt_min hη₁ (half_pos hlam)
  set β := 2 * Real.sqrt (K * δ₁) + 1 with hβ
  have hβ0 : 0 < β := by positivity
  set c := min (1 / 4 : ℝ) (η / (4 * β)) with hc
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  have hc4 : c ≤ 1 / 4 := min_le_left _ _
  have hcβ : c * β ≤ η / 4 := by
    have h := min_le_right (1 / 4 : ℝ) (η / (4 * β))
    rw [← hc, le_div_iff₀ (by positivity)] at h
    linarith
  set δ := min (min δ₁ (min δ₀ δ₂)) ((lam / 8) ^ 2) with hδ_def
  have hδ : 0 < δ := lt_min (lt_min hδ₁ (lt_min hδ₀ hδ₂)) (by positivity)
  set K₂ := K₀ + K₁ with hK₂_def
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨δ, hδ, max K (K₂ / c ^ 2), by positivity, ?_⟩
  have hevT : ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ), ∀ q ∈ T, _ :=
    (Finset.eventually_all T).2 fun q _ ↦ hevb q.1 q.2
  filter_upwards [hder, hevT] with p hpder hp
  intro u z₀ r hr hz₀ hrD hu heq hbd hint hE
  set e := ω.floerEnergyDensity (Ks p) (Kt p) u with he_def
  set En := ∫ y in ball z₀ r ∩ upperHalf, e y with hEn_def
  have hf0 := floerEnergyDensity_nonneg_relSquare hω (hJt p) hrD heq
  have hmeas : MeasurableSet (ball z₀ r ∩ upperHalf) :=
    measurableSet_ball.inter (isClosed_le continuous_const continuous_snd).measurableSet
  have hE0 : 0 ≤ En := by
    have := setIntegral_le_relSquare (S := ∅) (empty_subset _) hmeas hint hf0
    simpa using this
  have hEδ : r ^ 2 + En < δ := hE
  have hI : 0 ≤ r ^ 2 + En := by positivity
  have hEδ₁ : r ^ 2 + En < δ₁ := hEδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hrlam : r < lam / 8 := by
    have h : r ^ 2 < (lam / 8) ^ 2 := by
      have := hEδ.trans_le (min_le_right _ _); nlinarith
    exact (pow_lt_pow_iff_left₀ hr.le (by positivity) (by norm_num)).1 h
  have hderz := hpder hr hz₀ hrD hu heq hbd hint hEδ₁
  refine ⟨hderz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hI), ?_⟩
  -- The derivative bound on the half-size relative squares.
  have hhalf : ∀ y ∈ ball z₀ (r / 2) ∩ upperHalf,
      r * ‖fderivWithin ℝ (ι ∘ u) upperHalf y‖ ≤ β := by
    intro y hy
    have hsub : ball y (r / 2) ⊆ ball z₀ r := fun w hw ↦ by
      rw [mem_ball] at hw ⊢
      have := mem_ball.1 hy.1
      linarith [dist_triangle w y z₀]
    have hsubH : ball y (r / 2) ∩ upperHalf ⊆ ball z₀ r ∩ upperHalf :=
      inter_subset_inter_left _ hsub
    have hEy : ∫ w in ball y (r / 2) ∩ upperHalf, e w ≤ En :=
      setIntegral_le_relSquare hsubH hmeas hint hf0
    have hsm : (r / 2) ^ 2 + ∫ w in ball y (r / 2) ∩ upperHalf, e w < δ₁ := by
      have : (r / 2) ^ 2 ≤ r ^ 2 := by nlinarith
      linarith
    have h := hpder (half_pos hr) hy.2 (hsubH.trans hrD) (hu.mono hsubH)
      (fun w hw hw2 ↦ heq w (hsub hw) hw2) (fun w hw hw2 ↦ hbd w (hsub hw) hw2)
      (hint.mono_set hsubH) hsm
    have h2 : (r * ‖fderivWithin ℝ (ι ∘ u) upperHalf y‖) ^ 2 ≤ 4 * K * δ₁ := by
      have hb : K * ((r / 2) ^ 2 + ∫ w in ball y (r / 2) ∩ upperHalf, e w) ≤ K * δ₁ :=
        mul_le_mul_of_nonneg_left hsm.le hK0
      nlinarith
    have hsq : Real.sqrt ((r * ‖fderivWithin ℝ (ι ∘ u) upperHalf y‖) ^ 2) ≤
        Real.sqrt (4 * K * δ₁) := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq (by positivity)] at hsq
    have h4 : Real.sqrt (4 * K * δ₁) = 2 * Real.sqrt (K * δ₁) := by
      rw [show 4 * K * δ₁ = 2 ^ 2 * (K * δ₁) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hβ]
    linarith
  -- The relative ball of radius `a = c r` about `z₀` has image near `ι (u z₀)`.
  set a := c * r with ha_def
  have ha : 0 < a := by positivity
  have har : a ≤ r / 4 := by rw [ha_def]; nlinarith
  have har' : a ≤ r := by linarith
  have hfC : ContDiffOn ℝ 1 (ι ∘ u) (ball z₀ r ∩ upperHalf) :=
    contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn (hu.of_le (by norm_num)))
  set s := upperHalf ∩ ball z₀ a with hs_def
  have hsr : s ⊆ ball z₀ r ∩ upperHalf := fun y hy ↦
    ⟨ball_subset_ball (by linarith) hy.2, hy.1⟩
  have hsh : s ⊆ ball z₀ (r / 2) ∩ upperHalf := fun y hy ↦
    ⟨ball_subset_ball (by linarith) hy.2, hy.1⟩
  have hsconv : Convex ℝ s :=
    (convex_halfSpace_ge (f := fun z : ℝ × ℝ ↦ z.2) (LinearMap.snd ℝ ℝ ℝ).isLinear 0).inter
      (convex_ball z₀ a)
  have hz₀s : z₀ ∈ s := ⟨hz₀, mem_ball_self ha⟩
  have himg : ∀ y ∈ ball z₀ a ∩ upperHalf, dist (ι (u y)) (ι (u z₀)) < η := by
    intro y hy
    have hys : y ∈ s := ⟨hy.2, hy.1⟩
    have hdiff : DifferentiableOn ℝ (ι ∘ u) s :=
      (hfC.differentiableOn one_ne_zero).mono hsr
    have hbd' : ∀ w ∈ s, ‖fderivWithin ℝ (ι ∘ u) s w‖ ≤ β / r := by
      intro w hw
      rw [hs_def, fderivWithin_inter (isOpen_ball.mem_nhds hw.2), le_div_iff₀ hr, mul_comm]
      exact hhalf w (hsh hw)
    have h := hsconv.norm_image_sub_le_of_norm_fderivWithin_le hdiff hbd' hz₀s hys
    rw [dist_eq_norm]
    have hy' : ‖y - z₀‖ < a := by rw [← dist_eq_norm]; exact hy.1
    calc ‖ι (u y) - ι (u z₀)‖ = ‖(ι ∘ u) y - (ι ∘ u) z₀‖ := rfl
      _ ≤ β / r * ‖y - z₀‖ := h
      _ ≤ β / r * a := by gcongr
      _ = c * β := by rw [ha_def]; field_simp
      _ < η := by linarith
  have hsub : ball z₀ a ∩ upperHalf ⊆ ball z₀ r :=
    inter_subset_left.trans (ball_subset_ball har')
  have hEsmall : ∀ α ∈ S, r ^ 2 + En < δα α := fun α hα ↦
    hEδ.trans_le (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans
      (hδ₀le α hα))
  -- The local density bound at `z₀` on the relative ball of radius `a`.
  have hloc : a ^ 2 * floerEnergyDensityWithin ω (Ks p) (Kt p) u upperHalf z₀ ≤
      K₂ * (r ^ 2 + En) := by
    by_cases hcase : a / 8 ≤ z₀.2
    · obtain ⟨α, hαS, hαVα⟩ := hleb₁' (u z₀)
      have h := hlocα α (p := p) ha har' hz₀ hcase hsub hrD hu heq hint
        (fun y hy ↦ hαVα _ ((himg y hy).trans_le (min_le_left _ _))) (hEsmall α hαS)
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hI)
      have := hK₀ge α hαS
      linarith
    · push Not at hcase
      set x'' : ℝ × ℝ := (z₀.1, 0) with hx''_def
      have hz₀2 : 0 ≤ z₀.2 := mem_upperHalf.1 hz₀
      have hx''d : dist x'' z₀ = z₀.2 := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp [x'', abs_of_nonneg hz₀2, hz₀2]
      have hx''b : x'' ∈ ball z₀ a ∩ upperHalf :=
        ⟨mem_ball.2 (by rw [hx''d]; linarith), mem_upperHalf.2 le_rfl⟩
      obtain ⟨n, hn⟩ := hbd x'' (hsub hx''b) rfl
      set q₀ : ℂ × N := (equivRealProdCLM.symm x'', n) with hq₀_def
      have hq₀B : q₀ ∈ B := by
        refine ⟨?_, ?_⟩
        · change equivRealProdCLM (equivRealProdCLM.symm x'') ∈ D
          rw [ContinuousLinearEquiv.apply_symm_apply]
          exact hrD ⟨hsub hx''b, hx''b.2⟩
        · simp [q₀, x'', equivRealProdCLM_symm_apply]
      obtain ⟨⟨q', hq'T⟩, hq'⟩ := hlebb (κb q₀) ⟨q₀, hq₀B, rfl⟩
      have hloc' : ∀ y ∈ ball z₀ a ∩ upperHalf,
          dist (equivRealProdCLM.symm y) q'.1.1 < εb q'.1 ∧ u y ∈ Ob q'.1 := by
        intro y hy
        have hy1 : dist (equivRealProdCLM.symm y) (equivRealProdCLM.symm x'') < lam := by
          refine (dist_equivRealProdCLM_symm_le y x'').trans_lt ?_
          have := dist_triangle y z₀ x''
          rw [dist_comm z₀ x'', hx''d] at this
          have h1 := mem_ball.1 hy.1
          linarith
        have hy2 : dist (ι (u y)) (ι (i n)) < lam := by
          rw [hn]
          have h1 := himg y hy
          have h2 := himg x'' hx''b
          have := dist_triangle (ι (u y)) (ι (u z₀)) (ι (u x''))
          rw [dist_comm (ι (u z₀)) (ι (u x''))] at this
          linarith [min_le_right η₁ (lam / 2)]
        have hmem : (equivRealProdCLM.symm y, ι (u y)) ∈ Wb q' := by
          apply hq'
          rw [mem_ball, Prod.dist_eq]
          exact max_lt hy1 hy2
        refine ⟨hmem.1, ?_⟩
        have h2 : ι (u y) ∈ Ob' q'.1 := hmem.2
        rw [← mem_preimage, hOb'V q'.1 q'.2] at h2
        exact h2
      have h := hp q' hq'T ha har' hz₀ hcase hsub hrD hu heq hbd hint hloc'
        (hEδ.trans_le (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans
          (hδ₂le q' hq'T)))
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hI)
      have := hK₁ge q' hq'T
      linarith
  -- Return to the original scale.
  have hc2 : 0 < c ^ 2 := by positivity
  have h1 : c ^ 2 * (r ^ 2 * floerEnergyDensityWithin ω (Ks p) (Kt p) u upperHalf z₀) ≤
      K₂ * (r ^ 2 + En) := by
    calc c ^ 2 * (r ^ 2 * floerEnergyDensityWithin ω (Ks p) (Kt p) u upperHalf z₀) =
        a ^ 2 * floerEnergyDensityWithin ω (Ks p) (Kt p) u upperHalf z₀ := by
          rw [ha_def]; ring
      _ ≤ K₂ * (r ^ 2 + En) := hloc
  calc r ^ 2 * floerEnergyDensityWithin ω (Ks p) (Kt p) u upperHalf z₀ ≤
      K₂ / c ^ 2 * (r ^ 2 + En) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc2]
        linarith
    _ ≤ max K (K₂ / c ^ 2) * (r ^ 2 + En) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hI

end JainFirst.Unconditional.Extraction.SmallEnergy
