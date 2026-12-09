module

public import JainFirst.CompactnessG3dDiscEstimate
public import JainFirst.CompactnessG3dInterior

/-!
# Disc limits for convergent almost complex structures

The uniform relative-ball estimate supplies the energy input to the global subsequence
theorem. The interior derivative estimate applies in fixed target charts.
The remaining input is equicontinuity of the first derivatives at boundary
points off the concentration set, after the value limit has been extracted.
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst

local notation "𝔻" => closedBall (0 : ℂ) 1

variable {E H M F H' N W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem integrableOn_discAreaDensity (form : SmoothTwoForm I M) {u : ℂ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u 𝔻) : IntegrableOn (boundaryAreaDensity form u 𝔻) 𝔻 := by
  have huniq : UniqueDiffOn ℝ 𝔻 := uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, mem_ball_self one_pos⟩)
  let D := mfderivWithin 𝓘(ℝ, ℂ) I u 𝔻
  have hv (c : ℂ) : ContMDiffOn 𝓘(ℝ, ℂ) I.tangent 0
      (fun z ↦ TotalSpace.mk' E (u z) (D z c)) 𝔻 := by
    let v (z : ℂ) := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm (z, c)
    have hc : Continuous v := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
    exact contMDiffOn_zero_iff.2 ((hu.continuousOn_tangentMapWithin le_rfl huniq.uniqueMDiffOn).comp
      hc.continuousOn (fun _ hz ↦ hz : MapsTo v 𝔻 _))
  have h := ContMDiffOn.continuousAlternatingMap_bundle_apply
    (v := fun j ↦ ![fun z ↦ D z (1 : ℂ), fun z ↦ D z Complex.I] j)
    ((form.isSmoothForm.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)).contMDiff.comp_contMDiffOn
      (hu.of_le zero_le_one)) (fun j ↦ by fin_cases j <;> exact hv _)
  apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
  refine ((continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp_continuousOn
    (contMDiffOn_zero_iff.1 h)).congr fun z _ ↦ ?_
  rw [boundaryAreaDensity, SmoothBundleForm.eval₂_apply]
  exact congrArg (form.1 (u z)) (funext fun j ↦ by fin_cases j <;> rfl)

/-- A convergent tame family has a single positive concentration threshold for bounded-area
discs with boundary on a compact embedded Lagrangian. If bounded derivatives and convergence
of the values in the fixed embedding yield equicontinuity of the within derivatives at the
boundary points off the finite set, a subsequence converges in C¹ off that set. The limit
solves the limiting equation up to the boundary and retains the Lagrangian boundary condition. -/
theorem exists_C1_subseq_off_finset_of_varying_discs_of_boundary_derivative_equicontinuity
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {form : SmoothTwoForm I M} {J : OnePoint ℕ → SmoothAlmostComplexStructure I M}
    (hJ : ∀ p, form.Tames (J p))
    {hω : form.IsNondegenerate} {i : N → M} (hL : hω.IsLagrangianEmbedding I' i)
    (hconv : ∀ (x : M) z, z ∈ (extChartAt I x).target →
      TendstoContDiffAt ℝ 3 (fun p ↦ (J p).inChart x) ((J OnePoint.infty).inChart x)
        (𝓝 OnePoint.infty) z) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℂ → M⦄ ⦃Emax : ℝ⦄,
      (∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I 3 (u n) 𝔻) →
      (∀ n : ℕ, ∀ z ∈ 𝔻, mfderivWithin 𝓘(ℝ, ℂ) I (u n) 𝔻 z Complex.I =
        J n (u n z) (mfderivWithin 𝓘(ℝ, ℂ) I (u n) 𝔻 z (1 : ℂ))) →
      (∀ n, MapsTo (u n) (sphere 0 1) (range i)) →
      (∀ n, ∫ z in 𝔻, boundaryAreaDensity form (u n) 𝔻 z ≤ Emax) →
      (∀ {φ : ℕ → ℕ} {Z : Finset ℂ} {w : ℂ → W},
        StrictMono φ → ContinuousOn w (𝔻 \ ↑Z) → MapsTo w (𝔻 \ ↑Z) (range e) →
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) w atTop (𝔻 \ ↑Z) →
        (∀ K, IsCompact K → K ⊆ 𝔻 \ ↑Z → ∃ C, ∀ n, ∀ z ∈ K,
          ‖fderivWithin ℝ (e ∘ u (φ n)) 𝔻 z‖ ≤ C) →
        ∀ z ∈ sphere (0 : ℂ) 1 \ ↑Z,
          EquicontinuousWithinAt (fun n ↦ fderivWithin ℝ (e ∘ u (φ n)) 𝔻) (𝔻 \ ↑Z) z) →
      ∃ (φ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → M),
        StrictMono φ ∧ ↑Z ⊆ 𝔻 ∧ Z.card * δ ≤ Emax ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z r ∩ 𝔻, boundaryAreaDensity form (u (φ n)) 𝔻 y) ∧
        ContMDiffOn 𝓘(ℝ, ℂ) I 1 v (𝔻 \ ↑Z) ∧ MapsTo v (sphere 0 1 \ ↑Z) (range i) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (𝔻 \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ fderivWithin ℝ (e ∘ u (φ n)) 𝔻)
          (fderivWithin ℝ (e ∘ v) (𝔻 \ ↑Z)) atTop (𝔻 \ ↑Z) ∧
        ∀ z ∈ 𝔻 \ (Z : Set ℂ), mfderivWithin 𝓘(ℝ, ℂ) I v (𝔻 \ ↑Z) z Complex.I =
          J OnePoint.infty (v z) (mfderivWithin 𝓘(ℝ, ℂ) I v (𝔻 \ ↑Z) z (1 : ℂ)) := by
  obtain ⟨η, hη, δ, hδ, B, hB, hmv⟩ :=
    exists_eventually_uniform_relativeBall_area_estimate_disc he he'.contMDiff hJ hL hconv
  have hcoe : Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) atTop (𝓝 OnePoint.infty) := by
    simpa only [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
      using (OnePoint.tendsto_coe_infty (X := ℕ))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hcoe.eventually hmv)
  let s (n : ℕ) := n + N₀
  have hs : StrictMono s := fun _ _ h ↦ Nat.add_lt_add_right h _
  have hc : ∀ (x : M) z, z ∈ (extChartAt I x).target →
      TendstoContDiffAt ℝ 0 (fun n ↦ (J (s n)).inChart x) ((J OnePoint.infty).inChart x)
        atTop z := fun x z hz ↦
    tendstoContDiffAt_zero_iff.2 <|
      (hconv x z hz).tendsto.comp ((hcoe.comp hs.tendsto_atTop).prodMap tendsto_id)
  have hc₁ (σ : ℕ → ℕ) (hσ : StrictMono σ) : ∀ (y : M) z, z ∈ (extChartAt I y).target →
      TendstoContDiffAt ℝ 1 (fun n ↦ (J (σ n)).inChart y) ((J OnePoint.infty).inChart y)
        atTop z := by
    intro y z hz
    refine tendstoContDiffAt_iff.2 (fun k hk ↦ ?_)
    exact ((hconv y z hz).tendsto_iteratedFDeriv (hk.trans (by decide))).comp
      ((hcoe.comp hσ.tendsto_atTop).prodMap tendsto_id)
  have hi : IsClosed (range i) := (isCompact_range hL.isImmersion.contMDiff.continuous).isClosed
  refine ⟨min δ ((η / 3) ^ 2 / B), lt_min hδ
    (div_pos (pow_pos (div_pos hη (by norm_num)) 2) hB), ?_⟩
  intro u Emax hu hcr huL hE hjet
  have hint (n : ℕ) := integrableOn_discAreaDensity form ((hu n).of_le (by norm_num))
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hcost, hv, hvL, hlim, hlimD, hvCR⟩ :=
    exists_C1_subseq_off_finset_of_uniform_disc_estimates (R := 1) (u := u ∘ s)
      he he' (fun n ↦ hJ (s n)) hc hi (fun n ↦ hu (s n)) (fun n ↦ hcr (s n))
      (fun n ↦ huL (s n)) (fun n ↦ hint (s n)) (fun n ↦ hE (s n))
      hη hδ hB one_pos
      (fun n x hx r hr hmaps he' ↦
        (hN₀ (s n) (Nat.le_add_left _ _)) (hu (s n)) hx hr.1 (hcr (s n)) (huL (s n)) hmaps
          ((hint (s n)).mono_set inter_subset_right) he')
      (fun {ψ Z w} hψ hw hwK hlim hbd ↦ by
        intro x hx
        by_cases hx₁ : x ∈ interior 𝔻
        · exact equicontinuousWithinAt_embedded_fderivWithin_of_interior_disc
            (u := fun n ↦ u (s (ψ n))) (J := fun n ↦ J (s (ψ n))) he he'
            (fun n ↦ hu (s (ψ n))) (fun n ↦ hcr (s (ψ n)))
            (hc₁ (s ∘ ψ) (hs.comp hψ)) hw hwK hlim hbd ⟨hx₁, hx.2⟩
        · have hxs : x ∈ sphere (0 : ℂ) 1 := mem_sphere.2
            (le_antisymm (mem_closedBall.1 hx.1) (le_of_not_gt fun h ↦ hx₁ (by
              rw [interior_closedBall _ one_ne_zero]
              exact mem_ball.2 h)))
          exact hjet (hs.comp hψ) hw hwK hlim hbd x ⟨hxs, hx.2⟩)
  exact ⟨s ∘ φ, Z, v, hs.comp hφ, hZ, hcard, hcost, hv, hvL, hlim, hlimD, hvCR⟩

end JainFirst
