module

public import JainFirst.Unconditional.Extraction.SmallEnergy.RealFamily
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Small energy, interior: the mean-value inequality in a chart, uniformly along convergent data

McDuff–Salamon Lemma 4.3.1 (i) with §8.1 and Remark 4.3.2, for Floer solutions
`(du - X_K)^{0,1} = 0` in a chart of a manifold, with the intrinsic Floer energy density
`e(u) = ω(∂ₛu - X_{K_s}, ∂ₜu - X_{K_t})`: if the structures and Hamiltonian vector fields read in the
chart at `α` form a sequence converging in `C²`, then there are `δ > 0` and `C ≥ 0` working for
every member such that a solution on a square `B_r(z₀)` with values in a compact chart window and
`r² + ∫_{B_r(z₀)} e(u) < δ` satisfies `r² e(u)(z₀) ≤ C (r² + ∫ e(u))` and
`r² ‖∂ₛ(ψ ∘ u)(z₀)‖² ≤ C (r² + ∫ e(u))`
(`exists_uniform_sq_mul_floerEnergyDensity_le`). For one datum this is TauCeti's
`SmoothTwoForm.IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_small_energy`;
the proof is the same, with all constants taken over the compact parameter space `OnePoint ℕ`.
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Real Set Topology TauCeti
open scoped Manifold OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

section Values

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The values of a sequence converging in `C^n`, together with its limit, are jointly
continuous on `OnePoint ℕ × K`. -/
theorem continuousOn_onePoint_apply {f : OnePoint ℕ → E → F} {K : Set E} {n : ℕ}
    (hf : ∀ p, ∀ x ∈ K, ContDiffAt ℝ n (f p) x)
    (hconv : ∀ x ∈ K, TendstoContDiffAt ℝ n (fun m : ℕ ↦ f m) (f ∞) atTop x) :
    ContinuousOn (fun q : OnePoint ℕ × E ↦ f q.1 q.2) (univ ×ˢ K) := by
  have h := continuousOn_onePoint_iteratedFDeriv (k := 0) (Nat.zero_le n) hf hconv
  refine ((continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn h).congr ?_
  intro q _
  simp

end Values

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

omit [FiniteDimensional ℝ E] in
/-- The Hamiltonian one-forms in a chart of convergent Hamiltonian vector fields converge. -/
theorem tendstoContDiffAt_hamiltonianOneFormInChartAt (α : M)
    {Ks Kt : OnePoint ℕ → ℝ × ℝ → M → ℝ} {W : Set ((ℝ × ℝ) × E)} (hW : IsOpen W)
    (hXs : ∀ p, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (Ks p)) W)
    (hXt : ∀ p, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (Kt p)) W)
    {q : (ℝ × ℝ) × E} (hq : q ∈ W)
    (hXsc : TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ ω.hamiltonianVectorFieldInChartAt α (Ks m))
      (ω.hamiltonianVectorFieldInChartAt α (Ks ∞)) atTop q)
    (hXtc : TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ ω.hamiltonianVectorFieldInChartAt α (Kt m))
      (ω.hamiltonianVectorFieldInChartAt α (Kt ∞)) atTop q) :
    TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ ω.hamiltonianOneFormInChartAt α (Ks m) (Kt m))
      (ω.hamiltonianOneFormInChartAt α (Ks ∞) (Kt ∞)) atTop q := by
  let Ψ : E × E → (ℝ × ℝ →L[ℝ] E) := fun a ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a.1 + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight a.2
  have hΨ : ContDiff ℝ 2 Ψ :=
    (contDiff_const.smulRight contDiff_fst).add (contDiff_const.smulRight contDiff_snd)
  have hev (K : OnePoint ℕ → ℝ × ℝ → M → ℝ)
      (hK : ∀ p, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (K p)) W) :
      ∀ᶠ y : ℕ × ((ℝ × ℝ) × E) in atTop ×ˢ 𝓝 q,
        ContDiffAt ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (K y.1)) y.2 := by
    filter_upwards [(hW.eventually_mem hq).prod_inr atTop] with y hy
    exact (hK y.1).contDiffAt (hW.mem_nhds hy)
  have hpair := hXsc.prodMk hXtc (hev Ks hXs) (hev Kt hXt)
    ((hXs ∞).contDiffAt (hW.mem_nhds hq)) ((hXt ∞).contDiffAt (hW.mem_nhds hq))
  have h : TendstoContDiffAt ℝ 2
      (fun m : ℕ ↦ Ψ ∘ fun y ↦ (ω.hamiltonianVectorFieldInChartAt α (Ks m) y,
        ω.hamiltonianVectorFieldInChartAt α (Kt m) y))
      (Ψ ∘ fun y ↦ (ω.hamiltonianVectorFieldInChartAt α (Ks ∞) y,
        ω.hamiltonianVectorFieldInChartAt α (Kt ∞) y)) atTop q :=
    TendstoContDiffAt.comp hΨ.contDiffAt.tendstoContDiffAt_const hpair
      (Eventually.of_forall fun _ ↦ hΨ.contDiffAt)
      (((hev Ks hXs).and (hev Kt hXt)).mono fun y hy ↦ hy.1.prodMk hy.2) hΨ.contDiffAt
      (((hXs ∞).contDiffAt (hW.mem_nhds hq)).prodMk ((hXt ∞).contDiffAt (hW.mem_nhds hq)))
  have hfun (Ks' Kt' : ℝ × ℝ → M → ℝ) : ω.hamiltonianOneFormInChartAt α Ks' Kt' =
      Ψ ∘ fun y ↦ (ω.hamiltonianVectorFieldInChartAt α Ks' y,
        ω.hamiltonianVectorFieldInChartAt α Kt' y) := by
    funext y
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [SmoothTwoForm.hamiltonianOneFormInChartAt_apply, Ψ]
  simp only [hfun]
  exact h

/-- Family version of TauCeti's
`SmoothTwoForm.IsNondegenerate.exists_forall_norm_fderiv_extChartAt_comp_sq_le`: the Floer energy
density bounds the derivative in a chart, with constants uniform over the family. -/
theorem exists_uniform_norm_fderiv_extChartAt_comp_sq_le
    (hω : ω.IsNondegenerate) (α : M)
    {J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : OnePoint ℕ → ℝ × ℝ → M → ℝ} {D : Set (ℝ × ℝ)} {K : Set E}
    (hD : IsCompact D) (hK : IsCompact K) (hKα : K ⊆ (extChartAt I α).target)
    (hJ : ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦
      TauCeti.Floer.almostComplexInChartAt I α (J q.1) q.2) (univ ×ˢ (D ×ˢ K)))
    (hX : ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦
      ω.hamiltonianVectorFieldInChartAt α (Ks q.1) q.2) (univ ×ˢ (D ×ˢ K)))
    (hJt : ∀ p, ∀ z ∈ D, ∀ y ∈ K, (hω.symplecticFormAt ((extChartAt I α).symm y)).Tames
      (J p z ((extChartAt I α).symm y))) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄, z ∈ D →
      u z ∈ (extChartAt I α).source → extChartAt I α (u z) ∈ K →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p z (u z))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u z).toLinearMap →
      ‖fderiv ℝ (extChartAt I α ∘ u) z stdComplexLineReal‖ ^ 2 ≤
        A * ω.floerEnergyDensity (Ks p) (Kt p) u z + B := by
  set e := extChartAt I α
  set T := trivializationAt E (TangentSpace I) α with hT
  have hDK : IsCompact (univ ×ˢ (D ×ˢ K) : Set (OnePoint ℕ × ((ℝ × ℝ) × E))) :=
    isCompact_univ.prod (hD.prod hK)
  have hbase {y : E} (hy : y ∈ e.target) : e.symm y ∈ T.baseSet := by
    simpa only [hT, TangentBundle.trivializationAt_baseSet, ← extChartAt_source I] using
      e.map_target hy
  set b : OnePoint ℕ × ((ℝ × ℝ) × E) → E →L[ℝ] E →L[ℝ] ℝ := fun q ↦
    ((compL ℝ E E ℝ).flip (TauCeti.Floer.almostComplexInChartAt I α (J q.1) q.2)).comp
      (ContinuousAlternatingMap.flatL ℝ E ℝ (RoughForm.inChartAt (ω : RoughForm I M ℝ 2) α q.2.2))
    with hb_def
  have hb_apply (q : OnePoint ℕ × ((ℝ × ℝ) × E)) (a : E) :
      b q a a = RoughForm.inChartAt (ω : RoughForm I M ℝ 2) α q.2.2
        ![a, TauCeti.Floer.almostComplexInChartAt I α (J q.1) q.2 a] := by
    simp only [hb_def, comp_apply, flip_apply, compL_apply,
      ContinuousAlternatingMap.flatL_apply_apply]
  have hbc : ContinuousOn b (univ ×ˢ (D ×ˢ K)) :=
    ((compL ℝ E E ℝ).flip.continuous.comp_continuousOn hJ).clm_comp
      ((ContinuousAlternatingMap.flatL ℝ E ℝ).continuous.comp_continuousOn
        ((ω.isSmoothForm.continuousOn_inChartAt α).comp (continuous_snd.comp continuous_snd).continuousOn
          fun q hq ↦ hKα hq.2.2))
  obtain ⟨c, hc, hcb⟩ := hDK.exists_pos_forall_mul_norm_sq_le hbc fun q hq a ha ↦ by
    rw [hb_apply, ω.inChartAt_apply_almostComplexInChartAt (hKα hq.2.2) q.2.1 a]
    have hy : q.2.2 ∈ e.target := hKα hq.2.2
    have hSa : T.symmL ℝ (e.symm q.2.2) a ≠ 0 := fun h0 ↦ ha <| by
      rw [← Bundle.Trivialization.continuousLinearMapAt_symmL (R := ℝ) _ (hbase hy) a, h0, map_zero]
    simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply] using
      hJt q.1 q.2.1 hq.2.1 q.2.2 hq.2.2 _ hSa
  obtain ⟨B, hB⟩ := hDK.exists_bound_of_continuousOn hX
  refine ⟨2 / c, by positivity, 2 * B ^ 2, by positivity, fun p u z hz hus huK hu h ↦ ?_⟩
  have hp : (p, (z, e (u z))) ∈ (univ ×ˢ (D ×ˢ K) : Set (OnePoint ℕ × ((ℝ × ℝ) × E))) :=
    ⟨mem_univ _, hz, huK⟩
  set Xs := ω.hamiltonianVectorFieldInChartAt α (Ks p) (z, e (u z))
  set a := fderiv ℝ (e ∘ u) z stdComplexLineReal - Xs
  have hea : b (p, (z, e (u z))) a a = ω.floerEnergyDensity (Ks p) (Kt p) u z := by
    rw [hb_apply, ω.floerEnergyDensity_eq_inChartAt hu hus h]
  have hca : c * ‖a‖ ^ 2 ≤ ω.floerEnergyDensity (Ks p) (Kt p) u z := hea ▸ hcb _ hp a
  have hXB : ‖Xs‖ ≤ B := by simpa using hB _ hp
  refine (norm_sq_le_of_mul_norm_sub_sq_le hc hca).trans ?_
  gcongr

/-- Family version of TauCeti's
`SmoothTwoForm.exists_forall_floerEnergyDensity_le_norm_fderiv_extChartAt_comp_sq`. -/
theorem exists_uniform_floerEnergyDensity_le_norm_fderiv_extChartAt_comp_sq
    (α : M) {J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : OnePoint ℕ → ℝ × ℝ → M → ℝ} {D : Set (ℝ × ℝ)} {K : Set E}
    (hD : IsCompact D) (hK : IsCompact K) (hKα : K ⊆ (extChartAt I α).target)
    (hJ : ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦
      TauCeti.Floer.almostComplexInChartAt I α (J q.1) q.2) (univ ×ˢ (D ×ˢ K)))
    (hX : ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦
      ω.hamiltonianVectorFieldInChartAt α (Ks q.1) q.2) (univ ×ˢ (D ×ˢ K))) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄, z ∈ D →
      u z ∈ (extChartAt I α).source → extChartAt I α (u z) ∈ K →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p z (u z))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u z).toLinearMap →
      ω.floerEnergyDensity (Ks p) (Kt p) u z ≤
        A * ‖fderiv ℝ (extChartAt I α ∘ u) z stdComplexLineReal‖ ^ 2 + B := by
  have hDK : IsCompact (univ ×ˢ (D ×ˢ K) : Set (OnePoint ℕ × ((ℝ × ℝ) × E))) :=
    isCompact_univ.prod (hD.prod hK)
  obtain ⟨β₁, hβ₁⟩ := hDK.exists_bound_of_continuousOn
    ((ω.isSmoothForm.continuousOn_inChartAt α).comp
      (continuous_snd.comp continuous_snd).continuousOn fun q hq ↦ hKα hq.2.2)
  obtain ⟨β₂, hβ₂⟩ := hDK.exists_bound_of_continuousOn hJ
  obtain ⟨β₃, hβ₃⟩ := hDK.exists_bound_of_continuousOn hX
  set c := max β₁ 0 * max 1 β₂ ^ 2 with hc
  refine ⟨2 * c, by positivity, 2 * c * β₃ ^ 2, by positivity, fun p u z hz hus huK hu h ↦ ?_⟩
  have hp : (p, (z, extChartAt I α (u z))) ∈
      (univ ×ˢ (D ×ˢ K) : Set (OnePoint ℕ × ((ℝ × ℝ) × E))) := ⟨mem_univ _, hz, huK⟩
  rw [ω.floerEnergyDensity_eq_inChartAt hu hus h]
  set a := fderiv ℝ (extChartAt I α ∘ u) z stdComplexLineReal -
    ω.hamiltonianVectorFieldInChartAt α (Ks p) (z, extChartAt I α (u z)) with ha
  set f := RoughForm.inChartAt (ω : RoughForm I M ℝ 2) α (extChartAt I α (u z))
  have hm : ‖![a, TauCeti.Floer.almostComplexInChartAt I α (J p) (z, extChartAt I α (u z)) a]‖ ≤
      max 1 β₂ * ‖a‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    fin_cases i
    · simpa using le_mul_of_one_le_left (norm_nonneg a) (le_max_left 1 β₂)
    · simpa using (le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((hβ₂ _ hp).trans (le_max_right _ _)) (norm_nonneg a))
  have hf : ‖f‖ ≤ max β₁ 0 := (hβ₁ _ hp).trans (le_max_left _ _)
  have hXb : ‖ω.hamiltonianVectorFieldInChartAt α (Ks p) (z, extChartAt I α (u z))‖ ≤ β₃ :=
    hβ₃ _ hp
  have ha2 : ‖a‖ ^ 2 ≤
      2 * ‖fderiv ℝ (extChartAt I α ∘ u) z stdComplexLineReal‖ ^ 2 + 2 * β₃ ^ 2 := by
    have h1 := (norm_sub_le (fderiv ℝ (extChartAt I α ∘ u) z stdComplexLineReal)
      (ω.hamiltonianVectorFieldInChartAt α (Ks p) (z, extChartAt I α (u z)))).trans
      (add_le_add_right hXb _)
    rw [← ha] at h1
    nlinarith [norm_nonneg a, norm_nonneg (fderiv ℝ (extChartAt I α ∘ u) z stdComplexLineReal),
      sq_nonneg (‖fderiv ℝ (extChartAt I α ∘ u) z stdComplexLineReal‖ - β₃)]
  calc f ![a, TauCeti.Floer.almostComplexInChartAt I α (J p) (z, extChartAt I α (u z)) a]
      ≤ ‖f ![a, TauCeti.Floer.almostComplexInChartAt I α (J p) (z, extChartAt I α (u z)) a]‖ :=
        Real.le_norm_self _
    _ ≤ ‖f‖ * (max 1 β₂ * ‖a‖) ^ 2 :=
        ContinuousAlternatingMap.le_opNorm_mul_pow_of_le f hm
    _ ≤ max β₁ 0 * (max 1 β₂ * ‖a‖) ^ 2 := by gcongr
    _ = c * ‖a‖ ^ 2 := by rw [hc]; ring
    _ ≤ c * (2 * ‖fderiv ℝ (extChartAt I α ∘ u) z stdComplexLineReal‖ ^ 2 + 2 * β₃ ^ 2) := by
        gcongr
    _ = 2 * c * ‖fderiv ℝ (extChartAt I α ∘ u) z stdComplexLineReal‖ ^ 2 + 2 * c * β₃ ^ 2 := by
        ring

/-- **The mean-value inequality in a chart, uniformly along convergent data** (McDuff–Salamon
Lemma 4.3.1 (i), §8.1, Remark 4.3.2). Let `ω` be nondegenerate and `α ∈ M`. Let the structures
`J p` and the Hamiltonian vector fields of `Ks p`, `Kt p`, read in the chart at `α`, be `C²` on a
common open set `W ⊆ (ℝ × ℝ) × E` containing `D × K` (`D` compact, `K` a compact set of chart
coordinates), converge in `C²` at every point of `D × K`, and let `J p` be tamed by `ω` there.
There are `δ > 0` and `C ≥ 0` such that, for every member `p`, every solution `u` on a square
`B_r(z₀) ⊆ D` (`C³`, `∂ₛ(ψ ∘ u)` continuous on the closed square, values in the chart window `K`)
with `r² + ∫_{B_r(z₀)} e(u) < δ` satisfies `r² e(u)(z₀) ≤ C (r² + ∫ e(u))` and
`r² ‖∂ₛ(ψ ∘ u)(z₀)‖² ≤ C (r² + ∫ e(u))`, `ψ = extChartAt I α`. -/
theorem exists_uniform_sq_mul_floerEnergyDensity_le
    (hω : ω.IsNondegenerate) (α : M)
    {J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : OnePoint ℕ → ℝ × ℝ → M → ℝ} {W : Set ((ℝ × ℝ) × E)} {D : Set (ℝ × ℝ)} {K : Set E}
    (hW : IsOpen W) (hJ : ∀ p, ContDiffOn ℝ 2 (TauCeti.Floer.almostComplexInChartAt I α (J p)) W)
    (hXs : ∀ p, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (Ks p)) W)
    (hXt : ∀ p, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (Kt p)) W)
    (hD : IsCompact D) (hK : IsCompact K) (hKα : K ⊆ (extChartAt I α).target)
    (hDKW : D ×ˢ K ⊆ W)
    (hJc : ∀ q ∈ D ×ˢ K, TendstoContDiffAt ℝ 2
      (fun m : ℕ ↦ TauCeti.Floer.almostComplexInChartAt I α (J m))
      (TauCeti.Floer.almostComplexInChartAt I α (J ∞)) atTop q)
    (hXsc : ∀ q ∈ D ×ˢ K, TendstoContDiffAt ℝ 2
      (fun m : ℕ ↦ ω.hamiltonianVectorFieldInChartAt α (Ks m))
      (ω.hamiltonianVectorFieldInChartAt α (Ks ∞)) atTop q)
    (hXtc : ∀ q ∈ D ×ˢ K, TendstoContDiffAt ℝ 2
      (fun m : ℕ ↦ ω.hamiltonianVectorFieldInChartAt α (Kt m))
      (ω.hamiltonianVectorFieldInChartAt α (Kt ∞)) atTop q)
    (hJt : ∀ p, ∀ z ∈ D, ∀ y ∈ K, (hω.symplecticFormAt ((extChartAt I α).symm y)).Tames
      (J p z ((extChartAt I α).symm y))) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℝ × ℝ → M⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃r : ℝ⦄, 0 ≤ r →
      ball z₀ r ⊆ D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ r) →
      ContinuousOn (fun y ↦ fderiv ℝ (extChartAt I α ∘ u) y stdComplexLineReal)
        (closedBall z₀ r) →
      (∀ y ∈ ball z₀ r, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p y (u y))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      MapsTo u (ball z₀ r) ((extChartAt I α).source ∩ extChartAt I α ⁻¹' K) →
      IntegrableOn (ω.floerEnergyDensity (Ks p) (Kt p) u) (ball z₀ r) →
      r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity (Ks p) (Kt p) u y < δ →
      r ^ 2 * ω.floerEnergyDensity (Ks p) (Kt p) u z₀ ≤
          C * (r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity (Ks p) (Kt p) u y) ∧
        r ^ 2 * ‖fderiv ℝ (extChartAt I α ∘ u) z₀ stdComplexLineReal‖ ^ 2 ≤
          C * (r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity (Ks p) (Kt p) u y) := by
  set e := extChartAt I α
  have hcJ (p : OnePoint ℕ) (q : (ℝ × ℝ) × E) (hq : q ∈ D ×ˢ K) :
      ContDiffAt ℝ 2 (TauCeti.Floer.almostComplexInChartAt I α (J p)) q :=
    (hJ p).contDiffAt (hW.mem_nhds (hDKW hq))
  have hcX (p : OnePoint ℕ) (q : (ℝ × ℝ) × E) (hq : q ∈ D ×ˢ K) :
      ContDiffAt ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (Ks p)) q :=
    (hXs p).contDiffAt (hW.mem_nhds (hDKW hq))
  obtain ⟨A, hA0, B, hB0, hpt⟩ := exists_uniform_norm_fderiv_extChartAt_comp_sq_le hω α hD hK hKα
    (continuousOn_onePoint_apply hcJ hJc) (continuousOn_onePoint_apply hcX hXsc) hJt
  obtain ⟨A', hA'0, B', hB'0, hrev⟩ :=
    exists_uniform_floerEnergyDensity_le_norm_fderiv_extChartAt_comp_sq α hD hK hKα
      (continuousOn_onePoint_apply hcJ hJc) (continuousOn_onePoint_apply hcX hXsc)
  obtain ⟨δ, hδ, C, hC0, hmean⟩ := exists_uniform_sq_mul_norm_fderiv_sq_le_of_tendstoContDiffAt
    (J := fun p ↦ TauCeti.Floer.almostComplexInChartAt I α (J p))
    (X := fun p ↦ ω.hamiltonianOneFormInChartAt α (Ks p) (Kt p)) hW hJ
    (fun p ↦ SmoothTwoForm.contDiffOn_hamiltonianOneFormInChartAt (hXs p) (hXt p)) hD hK hDKW hJc
    (fun q hq ↦ tendstoContDiffAt_hamiltonianOneFormInChartAt α hW hXs hXt (hDKW hq)
      (hXsc q hq) (hXtc q hq))
    (fun p z _ y hy v ↦ TauCeti.Floer.almostComplexInChartAt_apply_apply (hKα hy) z v)
  set κ := 1 + 4 * (A + B + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨δ / κ, div_pos hδ hκ0, A' * C * κ + B' + C * κ, by positivity,
    fun p u z₀ r hr hrD hu hu' hfl huK hint hE ↦ ?_⟩
  set f := ω.floerEnergyDensity (Ks p) (Kt p) u
  set g : ℝ × ℝ → ℝ := fun y ↦ ‖fderiv ℝ (e ∘ u) y stdComplexLineReal‖ ^ 2
  have hus {y : ℝ × ℝ} (hy : y ∈ ball z₀ r) : u y ∈ e.source := (huK hy).1
  have hdiff {y : ℝ × ℝ} (hy : y ∈ ball z₀ r) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u y :=
    (hu.mdifferentiableOn (by norm_num)).mdifferentiableAt (isOpen_ball.mem_nhds hy)
  obtain ⟨hcd, hcfl⟩ := ω.contDiffOn_extChartAt_comp_and_fderiv_stdComplexLineImag_sub isOpen_ball
    hu (fun _ hy ↦ hus hy) hfl
  have hf0 : ∀ y ∈ ball z₀ r, 0 ≤ f y := fun y hy ↦
    hω.floerEnergyDensity_nonneg_of_tames_inChartAt (hJt p) (hrD hy) (hus hy) (huK hy).2
      (hfl y hy)
  have hgf : ∀ y ∈ ball z₀ r, g y ≤ A * f y + B := fun y hy ↦
    hpt (hrD hy) (hus hy) (huK hy).2 (hdiff hy) (hfl y hy)
  have hIf0 : 0 ≤ ∫ y in ball z₀ r, f y := setIntegral_nonneg measurableSet_ball hf0
  have hIg := setIntegral_le_mul_measureReal_add_setIntegral_of_le measurableSet_ball
    measure_ball_lt_top.ne hA0 hB0 ((hu'.norm.pow 2).integrableOn_compact
      (isCompact_closedBall z₀ r) |>.mono_set ball_subset_closedBall) hint hf0 hgf
  rw [Real.volume_real_ball_prod z₀ hr] at hIg
  have hIgκ : r ^ 2 + ∫ y in ball z₀ r, g y ≤ κ * (r ^ 2 + ∫ y in ball z₀ r, f y) := by
    rw [hκ]
    linear_combination hIg + 4 * hIf0 + 3 * mul_nonneg hA0 hIf0 + 3 * mul_nonneg hB0 hIf0
  have hmv := hmean (p := p) hr hrD hcd hu' hcfl (fun y hy ↦ (huK hy).2) (hIgκ.trans_lt <| by
      calc κ * (r ^ 2 + ∫ y in ball z₀ r, f y) < κ * (δ / κ) := by gcongr
        _ = δ := mul_div_cancel₀ _ hκ0.ne')
  have hmv' : r ^ 2 * g z₀ ≤ C * κ * (r ^ 2 + ∫ y in ball z₀ r, f y) := by
    calc r ^ 2 * g z₀ ≤ C * (r ^ 2 + ∫ y in ball z₀ r, g y) := hmv
      _ ≤ C * (κ * (r ^ 2 + ∫ y in ball z₀ r, f y)) := by gcongr
      _ = C * κ * (r ^ 2 + ∫ y in ball z₀ r, f y) := by ring
  have hI : 0 ≤ r ^ 2 + ∫ y in ball z₀ r, f y := by positivity
  rcases hr.eq_or_lt with rfl | hr0
  · simp
  have hz₀ : z₀ ∈ ball z₀ r := mem_ball_self hr0
  have hfz : f z₀ ≤ A' * g z₀ + B' :=
    hrev (hrD hz₀) (hus hz₀) (huK hz₀).2 (hdiff hz₀) (hfl z₀ hz₀)
  constructor
  · calc r ^ 2 * f z₀ ≤ A' * (r ^ 2 * g z₀) + B' * r ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hfz (sq_nonneg r)]
      _ ≤ A' * (C * κ * (r ^ 2 + ∫ y in ball z₀ r, f y)) + B' * (r ^ 2 + ∫ y in ball z₀ r, f y) :=
          add_le_add (mul_le_mul_of_nonneg_left hmv' hA'0)
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hIf0) hB'0)
      _ ≤ (A' * C * κ + B' + C * κ) * (r ^ 2 + ∫ y in ball z₀ r, f y) := by
          nlinarith [mul_nonneg (mul_nonneg hC0 hκ0.le) hI]
  · calc r ^ 2 * g z₀ ≤ C * κ * (r ^ 2 + ∫ y in ball z₀ r, f y) := hmv'
      _ ≤ (A' * C * κ + B' + C * κ) * (r ^ 2 + ∫ y in ball z₀ r, f y) := by
          nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hA'0 hC0) hκ0.le) hI, mul_nonneg hB'0 hI]

end JainFirst.Unconditional.Extraction.SmallEnergy
