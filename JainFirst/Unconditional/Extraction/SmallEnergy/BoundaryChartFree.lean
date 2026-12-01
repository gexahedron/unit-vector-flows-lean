module

public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryLocal

/-!
# Small energy, boundary: the chart-free derivative estimate on relative squares

McDuff–Salamon, *J-holomorphic curves*, 2nd ed., Lemma 4.3.1 (ii) with §8.1 and Remark 4.3.2,
chart-free on a compact target and without image hypothesis (Frauenfelder–Zehmisch, arXiv
1403.6139v2, §2.2: relative half-balls `B_r(z) ∩ H`): for data with chart representatives on a
half-plane window (`HalfChartDataConverge`), the boundary structure `J₀` and zero tangential
perturbation on the edge, and a compact embedded Lagrangian, there are `δ > 0`, `C ≥ 0` such that
for the members near `∞` every solution on a relative square `B_r(z₀) ∩ H ⊆ D`, `C³` up to the
edge, with edge values on the Lagrangian and `r² + ∫_{B_r(z₀) ∩ H} e < δ`, satisfies
`r² ‖d(ι ∘ u)(z₀)‖² ≤ C (r² + ∫_{B_r(z₀) ∩ H} e)`, derivatives within `H`
(`exists_uniform_sq_mul_norm_fderivWithin_comp_le_boundary`).

The proof covers `ι(M)` by interior chart windows and `(edge of D) × i(N)` by boundary windows
(`exists_interior_local_bound`, `exists_boundary_local_bound`), takes Lebesgue numbers of finite
subcovers, and concludes with the Hofer argument `sq_mul_sq_le_of_hofer_upperHalf`.
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter Function MeasureTheory Metric Real Set Topology TauCeti
open scoped Manifold OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

/-- The coordinate inverse `equivRealProdCLM.symm` at most doubles sup-distances. -/
theorem dist_equivRealProdCLM_symm_le (y x : ℝ × ℝ) :
    dist (equivRealProdCLM.symm y) (equivRealProdCLM.symm x) ≤ 2 * dist y x := by
  rw [dist_eq_norm, ← map_sub, equivRealProdCLM_symm_apply]
  have h1 : |(y - x).1| ≤ dist y x := by
    rw [Prod.dist_eq]; exact (le_max_left _ _).trans' (by rw [Real.dist_eq]; rfl)
  have h2 : |(y - x).2| ≤ dist y x := by
    rw [Prod.dist_eq]; exact (le_max_right _ _).trans' (by rw [Real.dist_eq]; rfl)
  calc ‖((y - x).1 : ℂ) + ((y - x).2 : ℂ) * Complex.I‖
      ≤ ‖((y - x).1 : ℂ)‖ + ‖((y - x).2 : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |(y - x).1| + |(y - x).2| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 2 * dist y x := by linarith

variable {E H M F H' N Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' (⊤ : ℕ∞) N] [CompactSpace N]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ω : SmoothTwoForm I M}

/-- **Chart-free boundary estimate for the derivative** (McDuff–Salamon Lemma 4.3.1 (ii), §8.1,
Remark 4.3.2; Frauenfelder–Zehmisch §2.2). -/
theorem exists_uniform_sq_mul_norm_fderivWithin_comp_le_boundary (hω : ω.IsNondegenerate)
    {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) 1 ι) (hιe : Topology.IsEmbedding ι)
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
        C * (r ^ 2 + ∫ y in ball z₀ r ∩ upperHalf, ω.floerEnergyDensity (Ks p) (Kt p) u y) := by
  classical
  -- Interior windows and their Lebesgue number.
  choose V hV hαV δα hδα Kα hKα hlocα using fun α : M ↦
    exists_interior_local_bound hω hι hU hD hDU hDH hdata hJt α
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
    fun hq : q ∈ B ↦ exists_boundary_local_bound hω hι hJ₀ hL hU hD hDU hDH hdata hJt hJb hKb
      q.2 (hBU q hq) hq.2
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
  obtain ⟨δ₁, hδ₁, hδ₁le⟩ := exists_pos_le_of_finset T (fun q ↦ δb q.1)
    (fun q _ ↦ hδb q.1 q.2)
  obtain ⟨K₀, hK₀, hK₀ge⟩ := exists_nonneg_ge_of_finset S Kα
  obtain ⟨K₁, hK₁, hK₁ge⟩ := exists_nonneg_ge_of_finset T (fun q ↦ Kb q.1)
  set K := K₀ + K₁ with hK_def
  have hK : 0 ≤ K := by positivity
  set η := min η₁ (lam / 2) with hη_def
  have hη : 0 < η := lt_min hη₁ (half_pos hlam)
  set δ := min (min δ₀ δ₁) (min (η ^ 2 / (16 * (K + 1))) ((lam / 8) ^ 2)) with hδ_def
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ, 16 * K, by positivity, ?_⟩
  have hevT : ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ), ∀ q ∈ T, _ :=
    (Finset.eventually_all T).2 fun q _ ↦ hevb q.1 q.2
  filter_upwards [hevT] with p hp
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
  have hrlam : r < lam / 8 := by
    have h : r ^ 2 < (lam / 8) ^ 2 := by
      have := hEδ.trans_le ((min_le_right _ _).trans (min_le_right _ _)); nlinarith
    exact (pow_lt_pow_iff_left₀ hr.le (by positivity) (by norm_num)).1 h
  have hfC : ContDiffOn ℝ 1 (ι ∘ u) (ball z₀ r ∩ upperHalf) :=
    contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn (hu.of_le (by norm_num)))
  refine sq_mul_sq_le_of_hofer_upperHalf hz₀ hr hη hK hE0
    (hEδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hfC ?_
  intro x' hx' a ha har hsub himg
  have har' : a ≤ r := by linarith
  have hEδα : ∀ α ∈ S, r ^ 2 + En < δα α := fun α hα ↦
    hEδ.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (hδ₀le α hα))
  by_cases hcase : a / 8 ≤ x'.2
  · obtain ⟨α, hαS, hαVα⟩ := hleb₁' (u x')
    have h := hlocα α (p := p) ha har' hx'.2 hcase hsub hrD hu heq hint
      (fun y hy ↦ hαVα _ ((himg y hy).trans_le (min_le_left _ _))) (hEδα α hαS)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have := hK₀ge α hαS
    linarith
  · push Not at hcase
    set x'' : ℝ × ℝ := (x'.1, 0) with hx''_def
    have hx''d : dist x'' x' = x'.2 := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hx'2 : 0 ≤ x'.2 := mem_upperHalf.1 hx'.2
      simp [x'', abs_of_nonneg hx'2, hx'2]
    have hx''b : x'' ∈ ball x' a ∩ upperHalf :=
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
    have hloc' : ∀ y ∈ ball x' a ∩ upperHalf,
        dist (equivRealProdCLM.symm y) q'.1.1 < εb q'.1 ∧ u y ∈ Ob q'.1 := by
      intro y hy
      have hy1 : dist (equivRealProdCLM.symm y) (equivRealProdCLM.symm x'') < lam := by
        refine (dist_equivRealProdCLM_symm_le y x'').trans_lt ?_
        have := dist_triangle y x' x''
        rw [dist_comm x' x'', hx''d] at this
        have h1 := mem_ball.1 hy.1
        linarith
      have hy2 : dist (ι (u y)) (ι (i n)) < lam := by
        rw [hn]
        have h1 := himg y hy
        have h2 := himg x'' hx''b
        have := dist_triangle (ι (u y)) (ι (u x')) (ι (u x''))
        rw [dist_comm (ι (u x')) (ι (u x''))] at this
        simp only [Function.comp_apply] at h1 h2
        linarith [min_le_right η₁ (lam / 2)]
      have hmem : (equivRealProdCLM.symm y, ι (u y)) ∈ Wb q' := by
        apply hq'
        rw [mem_ball, Prod.dist_eq]
        exact max_lt hy1 hy2
      refine ⟨hmem.1, ?_⟩
      have h2 : ι (u y) ∈ Ob' q'.1 := hmem.2
      rw [← mem_preimage, hOb'V q'.1 q'.2] at h2
      exact h2
    have h := hp q' hq'T ha har' hx'.2 hcase hsub hrD hu heq
      hbd hint hloc' (hEδ.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans
        (hδ₁le q' hq'T)))
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have := hK₁ge q' hq'T
    linarith

end JainFirst.Unconditional.Extraction.SmallEnergy
