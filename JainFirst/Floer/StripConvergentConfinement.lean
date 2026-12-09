module

public import JainFirst.Floer.CompactFamilyHamiltonianBounds
public import JainFirst.Floer.StripVaryingConfinement

/-! Confinement for convergent Floer data with zero limiting Hamiltonian.
Exact scalar scaling is unnecessary. -/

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

/-- The Hamiltonian fields tend uniformly to zero in the ambient space on the
whole time interval. The upper reading has the negative Hamiltonian, which
has the same norm. -/
theorem eventually_uniform_strip_ambient_hamiltonian_lt
    {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) (⊤ : ℕ∞) ι)
    {P : OnePoint ℕ → StripData form}
    (hlow : HalfChartDataConvergeWithin form (stripLowerJ P) stripZero (stripLowerKt P)
      (ball (0 : ℝ × ℝ) 1))
    (hupp : HalfChartDataConvergeWithin form (stripUpperJ P) stripZero (stripUpperKt P)
      (ball (0 : ℝ × ℝ) 1))
    (hzero : ∀ t x, (P ∞).hamiltonian (t, x) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖mvfderiv I ι x (form.hamiltonianVectorField (fun x ↦ (P p).hamiltonian (t, x)) x)‖ < δ := by
  let D : Set (ℝ × ℝ) := closedBall (0 : ℝ × ℝ) (3 / 4) ∩ upperHalf
  have hD : IsCompact D :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_snd)
  have hDU : D ⊆ ball (0 : ℝ × ℝ) 1 := fun z hz ↦
    closedBall_subset_ball (by norm_num) hz.1
  have hDH : D ⊆ upperHalf := inter_subset_right
  have hz₀ : ∀ z ∈ D, ∀ x, stripLowerKt P ∞ z x = 0 := by
    intro z _ x
    exact hzero z.2 x
  have hz₁ : ∀ z ∈ D, ∀ x, stripUpperKt P ∞ z x = 0 := by
    intro z _ x
    simp only [stripUpperKt, hzero, mul_zero]
  have he₀ := hlow.eventually_ambient_hamiltonian_lt hι hD hDU hDH hz₀ hδ
  have he₁ := hupp.eventually_ambient_hamiltonian_lt hι hD hDU hDH hz₁ hδ
  have hmem {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) : (0, t) ∈ D := by
    constructor
    · simp only [mem_closedBall, dist_zero_right, Prod.norm_def, norm_zero,
        Real.norm_eq_abs, abs_of_nonneg ht₀, max_eq_right ht₀]
      linarith
    · exact ht₀
  filter_upwards [he₀, he₁] with p hp₀ hp₁ t ht x
  by_cases ht' : t ≤ 1 / 2
  · exact hp₀ (0, t) (hmem ht.1 ht') x
  · have h := hp₁ (0, 1 - t) (hmem (by linarith [ht.2]) (by linarith)) x
    have htime : (stripTop + (-1 : ℝ) • (0, 1 - t)).2 = t := by simp
    change ‖mvfderiv I ι x (form.hamiltonianVectorField
      (fun y ↦ (-1 : ℝ) * (P p).hamiltonian ((stripTop + (-1 : ℝ) • (0, 1 - t)).2, y)) x)‖ < δ at h
    rw [htime] at h
    rw [show (fun y ↦ (-1 : ℝ) * (P p).hamiltonian (t, y)) =
        (-1 : ℝ) • (fun y ↦ (P p).hamiltonian (t, y)) from rfl,
      SmoothTwoForm.hamiltonianVectorField_const_smul, map_smul, norm_smul] at h
    simpa using h

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ (⊤ : ℕ∞) N₀]
  [CompactSpace N₀] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [FiniteDimensional ℝ F₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ (⊤ : ℕ∞) N₁]
  [CompactSpace N₁] [T2Space M]

/-- A convergent family with zero limiting Hamiltonian confines all strips
of uniformly small energy to every neighbourhood of the boundary intersection.
Both coercivity and small Hamiltonian fields follow from the chart assumptions
already used by the mean-value estimate. -/
theorem exists_uniform_convergent_strip_confinement
    (hω : form.IsNondegenerate) {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) (⊤ : ℕ∞) ι)
    (hιe : Topology.IsEmbedding ι) {J₀ : SmoothAlmostComplexStructure I M}
    (hJ₀ : form.Tames J₀)
    {i₀ : N₀ → M} (hL₀ : hω.IsLagrangianEmbedding I₀ i₀)
    {i₁ : N₁ → M} (hL₁ : hω.IsLagrangianEmbedding I₁ i₁)
    (hne₀ : (range i₀).Nonempty) (hne₁ : (range i₁).Nonempty)
    {P : OnePoint ℕ → StripData form}
    (hends : ∀ p (x : M), (P p).complexStructure.tangentEndomorphism (0, x) = J₀.toEndomorphism x ∧
      (P p).complexStructure.tangentEndomorphism (1, x) = J₀.toEndomorphism x)
    (hlow : HalfChartDataConvergeWithin form (stripLowerJ P) stripZero (stripLowerKt P)
      (ball (0 : ℝ × ℝ) 1))
    (hupp : HalfChartDataConvergeWithin form (stripUpperJ P) stripZero (stripUpperKt P)
      (ball (0 : ℝ × ℝ) 1))
    (hzero : ∀ t x, (P ∞).hamiltonian (t, x) = 0)
    {U : Set Y} (hU : IsOpen U) (hinter : ι '' (range i₀ ∩ range i₁) ⊆ U) :
    ∃ σ > 0, ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ),
      ∀ (x y : HamiltonianChord (P p) (range i₀) (range i₁)) (u : Strip (P p) x y),
        u.energy < σ → MapsTo (ι ∘ stripMap u.map) closedStrip U := by
  have hι1 := hι.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  obtain ⟨A, hA, hAtame⟩ := exists_uniform_strip_ambient_complex_tame_bound hι hlow hupp
  obtain ⟨η, hη, L, hL, hev⟩ := exists_uniform_lowEnergy_gradient_bound
    hω hι1 hιe hJ₀ hL₀ hL₁ hends hlow hupp
  obtain ⟨d, hd, hconf⟩ := exists_native_strip_confinement_scale hι1 hιe.injective
    (isCompact_range hL₀.isImmersion.contMDiff.continuous).isClosed
    (isCompact_range hL₁.isImmersion.contMDiff.continuous).isClosed hne₀ hne₁ hU hinter
  have hsmall := eventually_uniform_strip_ambient_hamiltonian_lt hι hlow hupp hzero
    (show 0 < d / 4 by positivity)
  refine ⟨min η (d ^ 3 / (16 * A * L)), lt_min hη (by positivity), ?_⟩
  filter_upwards [hev, hsmall] with p hp hps
  intro x y u hE
  apply hconf (P p) u (B := d / 4) hA hL (by nlinarith)
  · intro t ht q v
    exact hAtame p t (Ioo_subset_Icc_self ht) q v
  · intro t ht q
    exact (hps t (Ioo_subset_Icc_self ht) q).le
  · exact hp x y u (hE.trans_le (min_le_left _ _))
  · exact hE.trans_le (min_le_right _ _)

end JainFirst.Floer
