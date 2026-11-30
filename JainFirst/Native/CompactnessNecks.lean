module

public import JainFirst.StripLevelsGeometric
import TauCeti.Analysis.Sobolev.Poincare.TransverseBoundary

/-!
# Transverse neck area from cut speeds alone

In simultaneous symplectic coordinates for a transverse corner, the two boundary planes
are disjoint. The transverse path Poincaré estimate bounds the values on a cut slice by
its speed. Combining it with the existing within-rectangle Stokes theorem removes the
separate cut-value assumption from the neck-area bound. The constant depends only on the
two planes and the symplectic form, and never on the neck length.

This is a coordinate theorem for necks in any compact symplectic target, in particular
`(S²)^N`. No Hamiltonian or Morse data occurs. On zero-K strip-like ends its area estimate
is the required energy estimate after transporting the equation into the chart. Constructing
the common chart and the cut-speed estimates from a sequence is still separate work.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeCompactness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

local notation "T" => Icc (0 : ℝ) 1

/-- Transverse endpoint planes bound every slice value by a uniform bound on its speed. -/
theorem exists_transverse_path_value_bound {L₀ L₁ : Submodule ℝ V}
    (hL : Disjoint L₀ L₁) :
    ∃ C > (0 : ℝ), ∀ (v : ℝ → V), ContDiffOn ℝ 1 v T → v 0 ∈ L₀ → v 1 ∈ L₁ →
      ∀ q ≥ (0 : ℝ), (∀ t ∈ T, ‖derivWithin v T t‖ ≤ q) →
        ∀ t ∈ T, ‖v t‖ ≤ C * q := by
  obtain ⟨P, hP, hpath⟩ := L₀.exists_norm_sq_le_mul_integral_norm_deriv_sq_of_disjoint L₁ hL
  refine ⟨Real.sqrt P, Real.sqrt_pos.mpr hP, fun v hv hv₀ hv₁ q hq hbound t ht ↦ ?_⟩
  have hd := hv.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl
  have heq : derivWithin v T =ᵐ[volume.restrict T] deriv v := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with r hr
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
  have hI : (∫ r in T, ‖deriv v r‖ ^ 2) ≤ q ^ 2 := by
    calc
      _ = ∫ r in T, ‖derivWithin v T r‖ ^ 2 := by
        apply integral_congr_ae
        exact heq.mono fun _ hr ↦ congrArg (fun w : V ↦ ‖w‖ ^ 2) hr.symm
      _ ≤ ∫ _r in T, q ^ 2 := by
        apply setIntegral_mono_on (hd.norm.pow 2).integrableOn_Icc
          (integrableOn_const (by simp)) measurableSet_Icc
        exact fun r hr ↦ pow_le_pow_left₀ (norm_nonneg _) (hbound r hr) 2
      _ = q ^ 2 := by simp
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hq)).mp
  rw [mul_pow, Real.sq_sqrt hP.le]
  exact (hpath v hv hv₀ hv₁ t ht).trans (mul_le_mul_of_nonneg_left hI hP.le)

omit [FiniteDimensional ℝ V] in
private theorem slice_derivWithin {u : ℝ × ℝ → V} {a b s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ T) (hu : ContDiffOn ℝ 1 u (Icc a b ×ˢ T)) :
    derivWithin (fun r ↦ u (s, r)) T t =
      fderivWithin ℝ u (Icc a b ×ˢ T) (s, t) (0, 1) := by
  have hline : HasDerivAt (fun r : ℝ ↦ (s, r)) (0, 1) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have hd := (hu.differentiableOn one_ne_zero (s, t) ⟨hs, ht⟩).hasFDerivWithinAt
  exact (hd.comp_hasDerivWithinAt t hline.hasDerivWithinAt (fun _ hr ↦ ⟨hs, hr⟩)).derivWithin
    (uniqueDiffOn_Icc_zero_one t ht)

/-- In transverse isotropic boundary coordinates, neck area is bounded by the squared
cut-speed bound. Values at the cuts and the neck length need no additional bounds. -/
theorem exists_transverse_neck_area_bound {σ : SymplecticForm V}
    {L₀ L₁ : Submodule ℝ V} (hL : Disjoint L₀ L₁)
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁) :
    ∃ B > (0 : ℝ), ∀ (u : ℝ × ℝ → V) (a b q : ℝ), a < b → 0 ≤ q →
      ContDiffOn ℝ 2 u (Icc a b ×ˢ T) →
      (∀ s ∈ Icc a b, u (s, 0) ∈ L₀) →
      (∀ s ∈ Icc a b, u (s, 1) ∈ L₁) →
      (∀ s ∈ ({a, b} : Set ℝ), ∀ t ∈ T,
        ‖fderivWithin ℝ u (Icc a b ×ˢ T) (s, t) (0, 1)‖ ≤ q) →
      |∫ z in Icc a b ×ˢ T, StripCompactness.neckAreaWithin σ u a b z| ≤ B * q ^ 2 := by
  obtain ⟨C, hC, hpath⟩ := exists_transverse_path_value_bound hL
  let A := ‖σ.toBilinForm.toContinuousBilinearMap‖
  refine ⟨(A + 1) * (C + 1) ^ 2, by dsimp [A]; positivity, ?_⟩
  intro u a b q hab hq hu hu₀ hu₁ hcut
  have hbound : ∀ s ∈ ({a, b} : Set ℝ), ∀ t ∈ T, ‖u (s, t)‖ +
      ‖fderivWithin ℝ u (Icc a b ×ˢ T) (s, t) (0, 1)‖ ≤ (C + 1) * q := by
    intro s hs t ht
    have hs' : s ∈ Icc a b := by
      rcases mem_insert_iff.1 hs with rfl | hs
      · exact left_mem_Icc.mpr hab.le
      · rw [mem_singleton_iff] at hs
        subst s
        exact right_mem_Icc.mpr hab.le
    have hv : ContDiffOn ℝ 1 (fun r ↦ u (s, r)) T :=
      (hu.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ hr ↦ ⟨hs', hr⟩)
    have hspeed : ∀ r ∈ T, ‖derivWithin (fun r ↦ u (s, r)) T r‖ ≤ q := by
      intro r hr
      rw [slice_derivWithin hs' hr (hu.of_le (by norm_num))]
      exact hcut s hs r hr
    have hval := hpath (fun r ↦ u (s, r)) hv (hu₀ s hs') (hu₁ s hs') q hq hspeed t ht
    calc
      _ ≤ C * q + q := add_le_add hval (hcut s hs t ht)
      _ = (C + 1) * q := by ring
  calc
    _ ≤ A * ((C + 1) * q) ^ 2 :=
      StripCompactness.abs_neckAreaWithin_le hab (by positivity) hu hL₀ hL₁ hu₀ hu₁ hbound
    _ = A * (C + 1) ^ 2 * q ^ 2 := by ring
    _ ≤ (A + 1) * (C + 1) ^ 2 * q ^ 2 := by gcongr; linarith

/-- Vanishing cut speeds give vanishing area on arbitrarily long transverse necks.
The regularity and boundary conditions are needed only within the closed rectangles. -/
theorem tendsto_transverse_neck_area_zero {σ : SymplecticForm V}
    {L₀ L₁ : Submodule ℝ V} (hL : Disjoint L₀ L₁)
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    {u : ℕ → ℝ × ℝ → V} {a b q : ℕ → ℝ} (hqlim : Tendsto q atTop (𝓝 0))
    (hneck : ∀ᶠ n in atTop, a n < b n ∧ 0 ≤ q n ∧
      ContDiffOn ℝ 2 (u n) (Icc (a n) (b n) ×ˢ T) ∧
      (∀ s ∈ Icc (a n) (b n), u n (s, 0) ∈ L₀) ∧
      (∀ s ∈ Icc (a n) (b n), u n (s, 1) ∈ L₁) ∧
      ∀ s ∈ ({a n, b n} : Set ℝ), ∀ t ∈ T,
        ‖fderivWithin ℝ (u n) (Icc (a n) (b n) ×ˢ T) (s, t) (0, 1)‖ ≤ q n) :
    Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ T,
      StripCompactness.neckAreaWithin σ (u n) (a n) (b n) z) atTop (𝓝 0) := by
  obtain ⟨B, -, hB⟩ := exists_transverse_neck_area_bound hL hL₀ hL₁
  have hlim : Tendsto (fun n ↦ B * q n ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using (hqlim.pow 2).const_mul B
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hneck] with n hn
  simpa only [Real.norm_eq_abs] using hB (u n) (a n) (b n) (q n)
    hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- In a simultaneous symplectic chart at a transverse corner, vanishing cut speeds
give vanishing actual manifold area. No convergence of the cut values is assumed.
The chart confinement and speed estimates for the extracted sequence remain explicit. -/
theorem tendsto_geometric_transverse_neck_area_zero
    {form : SmoothTwoForm I M} {σ : SymplecticForm W}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞)
    (hform : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σ (mfderiv I 𝓘(ℝ, W) ψ y v) (mfderiv I 𝓘(ℝ, W) ψ y w))
    {L₀ L₁ : Set M} {Q₀ Q₁ : Submodule ℝ W} (hQ : Disjoint Q₀ Q₁)
    (hQ₀ : σ.IsIsotropic Q₀) (hQ₁ : σ.IsIsotropic Q₁)
    (hψ₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (hψ₁ : ψ.toOpenPartialHomeomorph.IsImage L₁ Q₁)
    {u : ℕ → ℝ × ℝ → M} {a b q : ℕ → ℝ} (hqlim : Tendsto q atTop (𝓝 0))
    (hab : ∀ n, a n < b n)
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 (u n) (univ ×ˢ T))
    (hmap : ∀ n, MapsTo (u n) (Icc (a n) (b n) ×ˢ T) ψ.source)
    (hu₀ : ∀ n s, s ∈ Icc (a n) (b n) → u n (s, 0) ∈ L₀)
    (hu₁ : ∀ n s, s ∈ Icc (a n) (b n) → u n (s, 1) ∈ L₁)
    (hcut : ∀ᶠ n in atTop, 0 ≤ q n ∧ ∀ s ∈ ({a n, b n} : Set ℝ), ∀ t ∈ T,
      ‖fderivWithin ℝ (ψ ∘ u n) (Icc (a n) (b n) ×ˢ T) (s, t) (0, 1)‖ ≤ q n) :
    Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ T,
      stripSymplecticAreaDensity form (u n) z) atTop (𝓝 0) := by
  have hcoord n := StripCompactness.neck_in_symplectic_chart ψ hform
    (hab n) (hu n) (hmap n)
  have hboundary₀ n s (hs : s ∈ Icc (a n) (b n)) : ψ (u n (s, 0)) ∈ Q₀ :=
    (hψ₀.apply_mem_iff (hmap n ⟨hs, by simp⟩)).mpr (hu₀ n s hs)
  have hboundary₁ n s (hs : s ∈ Icc (a n) (b n)) : ψ (u n (s, 1)) ∈ Q₁ :=
    (hψ₁.apply_mem_iff (hmap n ⟨hs, by simp⟩)).mpr (hu₁ n s hs)
  have harea := tendsto_transverse_neck_area_zero hQ hQ₀ hQ₁ hqlim
    (hcut.mono fun n hn ↦ ⟨hab n, hn.1, (hcoord n).1,
      hboundary₀ n, hboundary₁ n, hn.2⟩)
  exact harea.congr fun n ↦ (setIntegral_congr_fun
    (measurableSet_Icc.prod measurableSet_Icc) (hcoord n).2).symm

end JainFirst.NativeCompactness
