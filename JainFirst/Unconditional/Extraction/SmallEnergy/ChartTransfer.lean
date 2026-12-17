module

public import JainFirst.Unconditional.Extraction.SmallEnergy.ChartFamily

/-!
# Small energy: from chart derivatives to an ambient derivative

Ingredients for the chart-free form of McDuff–Salamon Lemma 4.3.1 (i) on a compact target:
finite lower and upper bounds over finite sets of charts, a compact chart window around every
point, and the comparison `‖d(ι ∘ u)‖² ≤ A ‖∂ₛ(ψ ∘ u)‖² + B` of the ambient derivative of a Floer
solution with its chart derivative, uniformly along a convergent family of data
(`exists_uniform_norm_fderiv_comp_sq_le_chart`). The ambient map `ι` only needs to be `C¹`.
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter Metric Set Topology TauCeti
open scoped Manifold OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

/-- A positive lower bound for finitely many positive numbers. -/
theorem exists_pos_le_of_finset {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 < f i) : ∃ c > 0, ∀ i ∈ S, c ≤ f i := by
  by_cases hS : S.Nonempty
  · exact ⟨S.inf' hS f, (Finset.lt_inf'_iff hS).2 hf, fun _ hi ↦ Finset.inf'_le f hi⟩
  · exact ⟨1, one_pos, fun i hi ↦ (hS ⟨i, hi⟩).elim⟩

/-- A nonnegative upper bound for finitely many numbers. -/
theorem exists_nonneg_ge_of_finset {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    ∃ C ≥ 0, ∀ i ∈ S, f i ≤ C :=
  ⟨∑ i ∈ S, |f i|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun _ hi ↦
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |f i|) (fun _ _ ↦ abs_nonneg _) hi)⟩

/-- A linear map on `ℝ × ℝ` is bounded by the sum of its values on the coordinate vectors. -/
theorem opNorm_le_add_stdComplexLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ × ℝ →L[ℝ] E) : ‖T‖ ≤ ‖T stdComplexLineReal‖ + ‖T stdComplexLineImag‖ := by
  refine opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hw : w = w.1 • stdComplexLineReal + w.2 • stdComplexLineImag := by
    ext <;> simp [stdComplexLineReal_eq, stdComplexLineImag_eq]
  calc ‖T w‖ = ‖w.1 • T stdComplexLineReal + w.2 • T stdComplexLineImag‖ := by
        conv_lhs => rw [hw, map_add, map_smul, map_smul]
    _ ≤ ‖w.1‖ * ‖T stdComplexLineReal‖ + ‖w.2‖ * ‖T stdComplexLineImag‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, norm_smul])
    _ ≤ ‖w‖ * ‖T stdComplexLineReal‖ + ‖w‖ * ‖T stdComplexLineImag‖ := by
        gcongr
        · exact norm_fst_le w
        · exact norm_snd_le w
    _ = (‖T stdComplexLineReal‖ + ‖T stdComplexLineImag‖) * ‖w‖ := by ring

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M}

omit [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M] in
/-- A compact chart window: a closed ball about the chart image of `α` inside the chart target. -/
theorem exists_closedBall_subset_extChartAt_target [I.Boundaryless] (α : M) :
    ∃ ρ > 0, closedBall (extChartAt I α α) ρ ⊆ (extChartAt I α).target := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := I) α)
    (extChartAt I α α) (mem_extChartAt_target α)
  exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hball⟩

/-- **Ambient derivative from chart derivative**, uniformly along a convergent family. If `ι` is
`C¹` and the chart data at `α` are continuous jointly in the family index on `D × K`, there are
`A, B ≥ 0` with `‖d(ι ∘ u)(z)‖² ≤ A ‖∂ₛ(ψ ∘ u)(z)‖² + B` for every solution `u` at `z ∈ D` with
`ψ(u z) ∈ K`, `ψ = extChartAt I α`. -/
theorem exists_uniform_norm_fderiv_comp_sq_le_chart [I.Boundaryless] {ι : M → F}
    (hι : ContMDiff I 𝓘(ℝ, F) 1 ι) (α : M)
    {J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : OnePoint ℕ → ℝ × ℝ → M → ℝ} {D : Set (ℝ × ℝ)} {K : Set E}
    (hD : IsCompact D) (hK : IsCompact K) (hKα : K ⊆ (extChartAt I α).target)
    (hJ : ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦
      TauCeti.Floer.almostComplexInChartAt I α (J q.1) q.2) (univ ×ˢ (D ×ˢ K)))
    (hXs : ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦
      ω.hamiltonianVectorFieldInChartAt α (Ks q.1) q.2) (univ ×ˢ (D ×ˢ K)))
    (hXt : ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦
      ω.hamiltonianVectorFieldInChartAt α (Kt q.1) q.2) (univ ×ˢ (D ×ˢ K))) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄, z ∈ D →
      u z ∈ (extChartAt I α).source → extChartAt I α (u z) ∈ K →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p z (u z))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u z).toLinearMap →
      ‖fderiv ℝ (ι ∘ u) z‖ ^ 2 ≤
        A * ‖fderiv ℝ (extChartAt I α ∘ u) z stdComplexLineReal‖ ^ 2 + B := by
  set ψ := extChartAt I α
  have hDK : IsCompact (univ ×ˢ (D ×ˢ K) : Set (OnePoint ℕ × ((ℝ × ℝ) × E))) :=
    isCompact_univ.prod (hD.prod hK)
  obtain ⟨bJ, hbJ⟩ := hDK.exists_bound_of_continuousOn hJ
  obtain ⟨bs, hbs⟩ := hDK.exists_bound_of_continuousOn hXs
  obtain ⟨bt, hbt⟩ := hDK.exists_bound_of_continuousOn hXt
  -- The ambient map read in the chart.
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
    fun p u z hz hus huK hu h ↦ ?_⟩
  have hp : (p, (z, ψ (u z))) ∈ (univ ×ˢ (D ×ˢ K) : Set (OnePoint ℕ × ((ℝ × ℝ) × E))) :=
    ⟨mem_univ _, hz, huK⟩
  -- The coordinate expression and its derivative.
  have hψd : MDifferentiableAt I 𝓘(ℝ, E) ψ (u z) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (I := I)])
  have hv : DifferentiableAt ℝ (ψ ∘ u) z :=
    mdifferentiableAt_iff_differentiableAt.1 (hψd.comp z hu)
  have hGd : DifferentiableAt ℝ G (ψ (u z)) :=
    (hG.differentiableOn one_ne_zero).differentiableAt
      ((isOpen_extChartAt_target α).mem_nhds (ψ.map_source hus))
  have heq : ι ∘ u =ᶠ[𝓝 z] G ∘ (ψ ∘ u) := by
    filter_upwards [hu.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := I) α).mem_nhds hus)] with y hy
    simp only [Function.comp_apply, G, ψ.left_inv hy]
  have hderiv : fderiv ℝ (ι ∘ u) z = fderiv ℝ G (ψ (u z)) ∘L fderiv ℝ (ψ ∘ u) z := by
    rw [heq.fderiv_eq, fderiv_comp z hGd hv]
    rfl
  -- The Floer equation in the chart controls `∂ₜ` by `∂ₛ`.
  set T := fderiv ℝ (ψ ∘ u) z
  have hT2 : T stdComplexLineImag = ω.hamiltonianVectorFieldInChartAt α (Kt p) (z, ψ (u z)) +
      TauCeti.Floer.almostComplexInChartAt I α (J p) (z, ψ (u z))
        (T stdComplexLineReal - ω.hamiltonianVectorFieldInChartAt α (Ks p) (z, ψ (u z))) := by
    rw [← ω.fderiv_extChartAt_comp_stdComplexLineImag_sub hu hus h]
    abel
  have hJb : ‖TauCeti.Floer.almostComplexInChartAt I α (J p) (z, ψ (u z))‖ ≤ |bJ| :=
    (hbJ _ hp).trans (le_abs_self _)
  have hsb : ‖ω.hamiltonianVectorFieldInChartAt α (Ks p) (z, ψ (u z))‖ ≤ |bs| :=
    (hbs _ hp).trans (le_abs_self _)
  have htb : ‖ω.hamiltonianVectorFieldInChartAt α (Kt p) (z, ψ (u z))‖ ≤ |bt| :=
    (hbt _ hp).trans (le_abs_self _)
  have hT2b : ‖T stdComplexLineImag‖ ≤ |bt| + |bJ| * (‖T stdComplexLineReal‖ + |bs|) := by
    rw [hT2]
    refine (norm_add_le _ _).trans (add_le_add htb ?_)
    refine (le_opNorm _ _).trans (mul_le_mul hJb ((norm_sub_le _ _).trans (add_le_add_right hsb _))
      (norm_nonneg _) (abs_nonneg _))
  have hTb : ‖T‖ ≤ (1 + |bJ|) * ‖T stdComplexLineReal‖ + (|bt| + |bJ| * |bs|) := by
    have := opNorm_le_add_stdComplexLine T
    nlinarith
  have hGb : ‖fderiv ℝ G (ψ (u z))‖ ≤ |L| := (hL _ huK).trans (le_abs_self _)
  have hmain : ‖fderiv ℝ (ι ∘ u) z‖ ≤ c * ‖T stdComplexLineReal‖ + c' := by
    rw [hderiv]
    refine (opNorm_comp_le _ _).trans ((mul_le_mul hGb hTb (norm_nonneg _) (abs_nonneg _)).trans ?_)
    simp only [c, c']
    ring_nf
    rfl
  have h0 : 0 ≤ ‖fderiv ℝ (ι ∘ u) z‖ := norm_nonneg _
  have hc0 : 0 ≤ c := by positivity
  have hc'0 : 0 ≤ c' := by positivity
  nlinarith [sq_nonneg (c * ‖T stdComplexLineReal‖ - c'), norm_nonneg (T stdComplexLineReal)]

end JainFirst.Unconditional.Extraction.SmallEnergy
