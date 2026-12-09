module

public import JainFirst.Floer.CompactTameBounds
public import JainFirst.Floer.StripEscapeNative
public import JainFirst.Unconditional.Extraction.SmallEnergy.StripSmallEnergy

/-! Uniform confinement from the existing boundary mean-value estimate and the
actual strip energy. All constants are derived from the compact geometry. -/

public noncomputable section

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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The energy on any relative ball is at most the total native strip energy.
The two boundary lines have measure zero. -/
theorem Strip.integral_ball_le_energy {D : StripData form} {L₀ L₁ : Set M}
    {x y : HamiltonianChord D L₀ L₁} (u : Strip D x y) (z : ℝ × ℝ) (r : ℝ) :
    (∫ q in ball z r ∩ closedStrip, stripDensity D u.map q) ≤ u.energy := by
  exact setIntegral_mono_set u.finiteEnergy
    (ae_restrict_of_forall_mem (isOpen_Ioo.preimage continuous_snd).measurableSet
      (fun q hq ↦ u.density_nonneg hq))
    (closedStrip_ae_le_openStrip inter_subset_right)

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ (⊤ : ℕ∞) N₀]
  [CompactSpace N₀] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [FiniteDimensional ℝ F₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ (⊤ : ℕ∞) N₁]
  [CompactSpace N₁]

/-- A uniformly small total energy gives one derivative bound on the entire
closed strip. This is a direct consequence of the boundary mean-value theorem,
with a fixed radius; no bubbling or strip compactification is used. -/
theorem exists_uniform_lowEnergy_gradient_bound
    (hω : form.IsNondegenerate) {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) 1 ι)
    (hιe : Topology.IsEmbedding ι) {J₀ : SmoothAlmostComplexStructure I M}
    (hJ₀ : form.Tames J₀)
    {i₀ : N₀ → M} (hL₀ : hω.IsLagrangianEmbedding I₀ i₀)
    {i₁ : N₁ → M} (hL₁ : hω.IsLagrangianEmbedding I₁ i₁)
    {P : OnePoint ℕ → StripData form}
    (hends : ∀ p (x : M), (P p).complexStructure.tangentEndomorphism (0, x) = J₀.toEndomorphism x ∧
      (P p).complexStructure.tangentEndomorphism (1, x) = J₀.toEndomorphism x)
    (hlow : HalfChartDataConvergeWithin form (stripLowerJ P) stripZero (stripLowerKt P)
      (ball (0 : ℝ × ℝ) 1))
    (hupp : HalfChartDataConvergeWithin form (stripUpperJ P) stripZero (stripUpperKt P)
      (ball (0 : ℝ × ℝ) 1)) :
    ∃ η > 0, ∃ L > 0, ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ),
      ∀ (x y : HamiltonianChord (P p) (range i₀) (range i₁)) (u : Strip (P p) x y),
        u.energy < η → ∀ z ∈ closedStrip,
          ‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip z‖ ≤ L := by
  obtain ⟨δ, hδ, C, hC, hev⟩ :=
    exists_uniform_smallEnergy_strip hω hι hιe hJ₀ hL₀ hL₁ hends hlow hupp
  let r : ℝ := min (1 / 4) (δ / 4)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr4 : r ≤ 1 / 4 := min_le_left _ _
  have hrδ : r ≤ δ / 4 := min_le_right _ _
  have hr2 : r ^ 2 < δ / 2 := by
    have h := mul_nonneg hr.le (sub_nonneg.mpr hr4)
    nlinarith
  let L : ℝ := C * δ / r ^ 2 + 1
  have hL : 0 < L := add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  refine ⟨δ / 2, half_pos hδ, L, hL, ?_⟩
  filter_upwards [hev] with p hp
  intro x y u hE z hz
  have hball := u.integral_ball_le_energy z r
  have hsmall : r ^ 2 + ∫ q in ball z r ∩ closedStrip, stripDensity (P p) u.map q < δ := by
    linarith
  have h := (hp x y u hz hr hr4 hsmall).1
  have hsq : ‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip z‖ ^ 2 ≤ C * δ / r ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hr)).2
    have hc := mul_le_mul_of_nonneg_left hsmall.le hC
    nlinarith
  dsimp [L]
  nlinarith [sq_nonneg (‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip z‖ - 1 / 2)]

variable [T2Space M]

/-- For a fixed tame structure and a smooth Hamiltonian scaled to zero,
small-energy strips eventually remain in any prescribed neighbourhood of the
boundary intersection. The compact Lagrangians, their actual embeddings and
chart convergence supply every analytic constant in the conclusion. -/
theorem exists_uniform_scaled_strip_confinement
    (hω : form.IsNondegenerate) {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) (⊤ : ℕ∞) ι)
    (hιe : Topology.IsEmbedding ι) {J₀ : SmoothAlmostComplexStructure I M}
    (hJ₀ : form.Tames J₀)
    {i₀ : N₀ → M} (hL₀ : hω.IsLagrangianEmbedding I₀ i₀)
    {i₁ : N₁ → M} (hL₁ : hω.IsLagrangianEmbedding I₁ i₁)
    (hne₀ : (range i₀).Nonempty) (hne₁ : (range i₁).Nonempty)
    {P : OnePoint ℕ → StripData form} {ε : OnePoint ℕ → ℝ} {K : M → ℝ}
    (hK : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) K) (hε : Tendsto ε (𝓝 ∞) (𝓝 0))
    (hJ : ∀ p t x, (P p).complexStructure.tangentEndomorphism (t, x) = J₀.toEndomorphism x)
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
  obtain ⟨A, hA, hAtame⟩ := exists_ambient_complex_tame_bound hJ₀ hι
  obtain ⟨B, hB, hBham⟩ := exists_ambient_scaled_hamiltonian_bound hω hι hK
  obtain ⟨η, hη, L, hL, hev⟩ := exists_uniform_lowEnergy_gradient_bound
    hω hι1 hιe hJ₀ hL₀ hL₁ (fun p x ↦ ⟨hJ p 0 x, hJ p 1 x⟩) hlow hupp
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
  · intro t _ q v
    rw [hJ]
    exact hAtame q v
  · intro t _ q
    rw [show (fun x ↦ (P p).hamiltonian (t, x)) = (fun x ↦ ε p * K x) from funext (hH p t)]
    exact hBham (ε p) q
  · exact hp x y u (hE.trans_le (min_le_left _ _))
  · exact hE.trans_le (min_le_right _ _)

end JainFirst.Floer
