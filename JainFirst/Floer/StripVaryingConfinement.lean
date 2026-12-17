module

public import JainFirst.Floer.CompactFamilyTameBounds
public import JainFirst.Floer.StripUniformConfinement

/-! Uniform confinement for varying almost-complex structures. The same chart
convergence used by the mean-value estimate supplies uniform coercivity. -/

public noncomputable section

set_option autoImplicit false

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold OnePoint

namespace JainFirst.Floer

open JainFirst.Unconditional.Extraction.SmallEnergy

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M}

/-- Lower and upper one-sided chart convergence give a single ambient
coercivity constant on the full strip-time interval, for the entire compact
sequence including its limit. -/
theorem exists_uniform_strip_ambient_complex_tame_bound
    {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) (⊤ : ℕ∞) ι)
    {P : OnePoint ℕ → StripData form}
    (hlow : HalfChartDataConvergeWithin form (stripLowerJ P) stripZero (stripLowerKt P)
      (ball (0 : ℝ × ℝ) 1))
    (hupp : HalfChartDataConvergeWithin form (stripUpperJ P) stripZero (stripUpperKt P)
      (ball (0 : ℝ × ℝ) 1)) :
    ∃ A > 0, ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I ι x ((P p).complexStructure.tangentEndomorphism (t, x) v)‖ ^ 2 ≤
        A * form.eval₂ x v ((P p).complexStructure.tangentEndomorphism (t, x) v) := by
  let D : Set (ℝ × ℝ) := closedBall (0 : ℝ × ℝ) (3 / 4) ∩ upperHalf
  have hD : IsCompact D :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_snd)
  have hDU : D ⊆ ball (0 : ℝ × ℝ) 1 := fun z hz ↦
    closedBall_subset_ball (by norm_num) hz.1
  have hDH : D ⊆ upperHalf := inter_subset_right
  have hJt₀ : ∀ p, ∀ z ∈ D, ∀ (x : M) (v : TangentSpace I x),
      v ≠ 0 → 0 < form.eval₂ x v (stripLowerJ P p z x v) := by
    intro p z _ x v hv
    rw [stripLowerJ, domainStructure_apply]
    exact (P p).tame _ _ _ hv
  have hJt₁ : ∀ p, ∀ z ∈ D, ∀ (x : M) (v : TangentSpace I x),
      v ≠ 0 → 0 < form.eval₂ x v (stripUpperJ P p z x v) := by
    intro p z _ x v hv
    rw [stripUpperJ, domainStructure_apply]
    exact (P p).tame _ _ _ hv
  obtain ⟨A₀, hA₀, hb₀⟩ := exists_uniform_ambient_complex_tame_bound_of_chart_continuous
    hι hD (hlow.continuousOn_almostComplexInChartAt isOpen_ball hDU hDH) hJt₀
  obtain ⟨A₁, hA₁, hb₁⟩ := exists_uniform_ambient_complex_tame_bound_of_chart_continuous
    hι hD (hupp.continuousOn_almostComplexInChartAt isOpen_ball hDU hDH) hJt₁
  have hmem {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) : (0, t) ∈ D := by
    constructor
    · simp only [mem_closedBall, dist_zero_right, Prod.norm_def, norm_zero,
        Real.norm_eq_abs, abs_of_nonneg ht₀, max_eq_right ht₀]
      linarith
    · exact ht₀
  refine ⟨max A₀ A₁, lt_of_lt_of_le hA₀ (le_max_left _ _), fun p t ht x v ↦ ?_⟩
  have hnonneg : 0 ≤ form.eval₂ x v ((P p).complexStructure.tangentEndomorphism (t, x) v) := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact ((P p).tame t x v hv).le
  by_cases ht' : t ≤ 1 / 2
  · have h := hb₀ p (0, t) (hmem ht.1 ht') x v
    simp only [stripLowerJ, domainStructure_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg)
  · have h := hb₁ p (0, 1 - t) (hmem (by linarith [ht.2]) (by linarith)) x v
    have htime : (stripTop + (-1 : ℝ) • (0, 1 - t)).2 = t := by simp
    simp only [stripUpperJ, domainStructure_apply] at h
    rw [htime] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg)

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ (⊤ : ℕ∞) N₀]
  [CompactSpace N₀] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [FiniteDimensional ℝ F₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ (⊤ : ℕ∞) N₁]
  [CompactSpace N₁] [T2Space M]

/-- A varying regularization requires no separate uniform-tameness hypothesis.
The original one-sided convergence assumptions give the needed coercivity;
only the boundary values of the almost-complex structures remain fixed. -/
theorem exists_uniform_varying_scaled_strip_confinement
    (hω : form.IsNondegenerate) {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) (⊤ : ℕ∞) ι)
    (hιe : Topology.IsEmbedding ι) {J₀ : SmoothAlmostComplexStructure I M}
    (hJ₀ : form.Tames J₀)
    {i₀ : N₀ → M} (hL₀ : hω.IsLagrangianEmbedding I₀ i₀)
    {i₁ : N₁ → M} (hL₁ : hω.IsLagrangianEmbedding I₁ i₁)
    (hne₀ : (range i₀).Nonempty) (hne₁ : (range i₁).Nonempty)
    {P : OnePoint ℕ → StripData form} {ε : OnePoint ℕ → ℝ} {K : M → ℝ}
    (hK : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) K) (hε : Tendsto ε (𝓝 ∞) (𝓝 0))
    (hends : ∀ p (x : M), (P p).complexStructure.tangentEndomorphism (0, x) = J₀.toEndomorphism x ∧
      (P p).complexStructure.tangentEndomorphism (1, x) = J₀.toEndomorphism x)
    (hH : ∀ p t x, (P p).hamiltonian (t, x) = ε p * K x)
    (hlow : HalfChartDataConvergeWithin form (stripLowerJ P) stripZero (stripLowerKt P)
      (ball (0 : ℝ × ℝ) 1))
    (hupp : HalfChartDataConvergeWithin form (stripUpperJ P) stripZero (stripUpperKt P)
      (ball (0 : ℝ × ℝ) 1))
    {U : Set Y} (hU : IsOpen U) (hinter : ι '' (range i₀ ∩ range i₁) ⊆ U) :
    ∃ σ > 0, ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ),
      ∀ (x y : HamiltonianChord (P p) (range i₀) (range i₁)) (u : Strip (P p) x y),
        u.energy < σ → MapsTo (ι ∘ stripMap u.map) closedStrip U := by
  have hι1 := hι.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  obtain ⟨A, hA, hAtame⟩ := exists_uniform_strip_ambient_complex_tame_bound hι hlow hupp
  obtain ⟨B, hB, hBham⟩ := exists_ambient_scaled_hamiltonian_bound hω hι hK
  obtain ⟨η, hη, L, hL, hev⟩ := exists_uniform_lowEnergy_gradient_bound
    hω hι1 hιe hJ₀ hL₀ hL₁ hends hlow hupp
  obtain ⟨d, hd, hconf⟩ := exists_native_strip_confinement_scale hι1 hιe.injective
    (isCompact_range hL₀.isImmersion.contMDiff.continuous).isClosed
    (isCompact_range hL₁.isImmersion.contMDiff.continuous).isClosed hne₀ hne₁ hU hinter
  have htend : Tendsto (fun p ↦ 2 * (|ε p| * B) ^ 2) (𝓝 (∞ : OnePoint ℕ)) (𝓝 0) := by
    simpa using ((hε.abs.mul_const B).pow 2).const_mul 2
  have hsmall : ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ), 2 * (|ε p| * B) ^ 2 < d ^ 2 / 8 :=
    (tendsto_order.1 htend).2 _ (by positivity)
  refine ⟨min η (d ^ 3 / (16 * A * L)), lt_min hη (by positivity), ?_⟩
  filter_upwards [hev, hsmall] with p hp hps
  intro x y u hE
  apply hconf (P p) u hA hL hps.le
  · intro t ht q v
    exact hAtame p t (Ioo_subset_Icc_self ht) q v
  · intro t _ q
    rw [show (fun x ↦ (P p).hamiltonian (t, x)) = (fun x ↦ ε p * K x) from funext (hH p t)]
    exact hBham (ε p) q
  · exact hp x y u (hE.trans_le (min_le_left _ _))
  · exact hE.trans_le (min_le_right _ _)

end JainFirst.Floer
