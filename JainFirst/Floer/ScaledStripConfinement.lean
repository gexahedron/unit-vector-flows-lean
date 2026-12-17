module

public import JainFirst.Floer.ScaledStripData
public import JainFirst.Floer.StripConvergentConfinement
public import JainFirst.Floer.StripIndependentEnds
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Small-energy confinement for every sufficiently small real Hamiltonian
scale of one arbitrary time-dependent native datum. All chart convergence and
the boundary tameness witness are derived from that datum. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold OnePoint

namespace JainFirst.Floer

open JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ (⊤ : ℕ∞) N₀]
  [CompactSpace N₀] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [FiniteDimensional ℝ F₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ (⊤ : ℕ∞) N₁]
  [CompactSpace N₁]

/-- Smoothness supplies chart convergence, and native compatibility supplies
the two independently frozen tame boundary structures. No additional boundary
structure or analytic family hypothesis is required. -/
theorem exists_uniform_fixedData_scaled_confinement
    (hω : form.IsNondegenerate) {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) (⊤ : ℕ∞) ι)
    (hιe : Topology.IsEmbedding ι)
    {i₀ : N₀ → M} (hL₀ : hω.IsLagrangianEmbedding I₀ i₀)
    {i₁ : N₁ → M} (hL₁ : hω.IsLagrangianEmbedding I₁ i₁)
    (hne₀ : (range i₀).Nonempty) (hne₁ : (range i₁).Nonempty)
    (D : StripData form)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {U : Set Y} (hU : IsOpen U) (hinter : ι '' (range i₀ ∩ range i₁) ⊆ U) :
    ∃ σ > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (x y : HamiltonianChord (D.scaleHamiltonian (ε n)) (range i₀) (range i₁))
        (u : Strip (D.scaleHamiltonian (ε n)) x y),
        u.energy < σ → MapsTo (ι ∘ stripMap u.map) closedStrip U := by
  let c : OnePoint ℕ → ℝ := fun p ↦ p.elim 0 ε
  have hc : Tendsto (fun n : ℕ ↦ c n) atTop (𝓝 (c ∞)) := hε
  have hboundary : ∀ p x,
      (D.scaleHamiltonian (c p)).complexStructure.tangentEndomorphism (0, x) =
        (D.complexStructure.freezeSmooth 0).toEndomorphism x ∧
      (D.scaleHamiltonian (c p)).complexStructure.tangentEndomorphism (1, x) =
        (D.complexStructure.freezeSmooth 1).toEndomorphism x := by
    intro p x
    simp only [StripData.scaleHamiltonian_structure, StripData.freezeSmooth_endomorphism,
      and_self]
  have hlow := D.scaleHamiltonian_lower_chartConverge hω hc
    (U := ball (0 : ℝ × ℝ) 1) isOpen_ball
  have hupp := D.scaleHamiltonian_upper_chartConverge hω hc
    (U := ball (0 : ℝ × ℝ) 1) isOpen_ball
  have hι1 := hι.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  obtain ⟨A, hA, hAtame⟩ := exists_uniform_strip_ambient_complex_tame_bound hι hlow hupp
  obtain ⟨η, hη, L, hL, hgradient⟩ := exists_uniform_lowEnergy_gradient_bound_independentEnds
    hω hι1 hιe (D.freezeSmooth_tames 0) (D.freezeSmooth_tames 1)
    hL₀ hL₁ hboundary hlow hupp
  obtain ⟨d, hd, hconf⟩ := exists_native_strip_confinement_scale hι1 hιe.injective
    (isCompact_range hL₀.isImmersion.contMDiff.continuous).isClosed
    (isCompact_range hL₁.isImmersion.contMDiff.continuous).isClosed hne₀ hne₁ hU hinter
  have hsmall := eventually_uniform_strip_ambient_hamiltonian_lt hι hlow hupp
    D.scaleHamiltonian_zero_hamiltonian (show 0 < d / 4 by positivity)
  let σ : ℝ := min η (d ^ 3 / (16 * A * L))
  have hσ : 0 < σ := lt_min hη (by positivity)
  have hev : ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ),
      ∀ (x y : HamiltonianChord (D.scaleHamiltonian (c p)) (range i₀) (range i₁))
        (u : Strip (D.scaleHamiltonian (c p)) x y),
        u.energy < σ → MapsTo (ι ∘ stripMap u.map) closedStrip U := by
    filter_upwards [hgradient, hsmall] with p hp hps
    intro x y u hE
    apply hconf (D.scaleHamiltonian (c p)) u (B := d / 4) hA hL (by nlinarith)
    · intro t ht q v
      exact hAtame p t (Ioo_subset_Icc_self ht) q v
    · intro t ht q
      exact (hps t (Ioo_subset_Icc_self ht) q).le
    · exact hp x y u (hE.trans_le (min_le_left _ _))
    · exact hE.trans_le (min_le_right _ _)
  have heNat := OnePoint.tendsto_coe_infty.eventually hev
  simp only [Filter.coclosedCompact_eq_cocompact, Filter.cocompact_eq_cofinite,
    Nat.cofinite_eq_atTop] at heNat
  exact ⟨σ, hσ, heNat⟩

/-- Any vanishing energy upper bound works simultaneously for every native
strip, with no choice of a sequence of strips. -/
theorem fixedData_scaled_vanishingEnergy_confinement
    (hω : form.IsNondegenerate) {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) (⊤ : ℕ∞) ι)
    (hιe : Topology.IsEmbedding ι)
    {i₀ : N₀ → M} (hL₀ : hω.IsLagrangianEmbedding I₀ i₀)
    {i₁ : N₁ → M} (hL₁ : hω.IsLagrangianEmbedding I₁ i₁)
    (hne₀ : (range i₀).Nonempty) (hne₁ : (range i₁).Nonempty)
    (D : StripData form)
    {ε a : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 0))
    {U : Set Y} (hU : IsOpen U) (hinter : ι '' (range i₀ ∩ range i₁) ⊆ U) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (x y : HamiltonianChord (D.scaleHamiltonian (ε n)) (range i₀) (range i₁))
        (u : Strip (D.scaleHamiltonian (ε n)) x y),
        u.energy ≤ a n → MapsTo (ι ∘ stripMap u.map) closedStrip U := by
  obtain ⟨σ, hσ, hev⟩ := exists_uniform_fixedData_scaled_confinement
    hω hι hιe hL₀ hL₁ hne₀ hne₁ D hε hU hinter
  have hs : ∀ᶠ n in atTop, a n < σ := (tendsto_order.1 ha).2 σ hσ
  filter_upwards [hev, hs] with n hn hns
  intro x y u hE
  exact hn x y u (hE.trans_lt hns)

/-- A single positive parameter/energy radius works for every real scale.
The sequential analytic theorem implies this by an elementary diagonal
argument; the conclusion has no regularization sequence. -/
theorem exists_fixedData_scaled_confinement_radius
    (hω : form.IsNondegenerate) {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) (⊤ : ℕ∞) ι)
    (hιe : Topology.IsEmbedding ι)
    {i₀ : N₀ → M} (hL₀ : hω.IsLagrangianEmbedding I₀ i₀)
    {i₁ : N₁ → M} (hL₁ : hω.IsLagrangianEmbedding I₁ i₁)
    (hne₀ : (range i₀).Nonempty) (hne₁ : (range i₁).Nonempty)
    (D : StripData form)
    {U : Set Y} (hU : IsOpen U) (hinter : ι '' (range i₀ ∩ range i₁) ⊆ U) :
    ∃ δ > 0, ∀ ε : ℝ, |ε| < δ →
      ∀ (x y : HamiltonianChord (D.scaleHamiltonian ε) (range i₀) (range i₁))
        (u : Strip (D.scaleHamiltonian ε) x y),
        u.energy < δ → MapsTo (ι ∘ stripMap u.map) closedStrip U := by
  classical
  by_contra h
  have hbad : ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, |ε| < δ ∧
      ¬ ∀ (x y : HamiltonianChord (D.scaleHamiltonian ε) (range i₀) (range i₁))
        (u : Strip (D.scaleHamiltonian ε) x y),
        u.energy < δ → MapsTo (ι ∘ stripMap u.map) closedStrip U := by
    intro δ hδ
    by_contra hb
    push Not at hb
    exact h ⟨δ, hδ, hb⟩
  choose ε hbound hfail using fun n : ℕ ↦
    hbad (1 / ((n : ℝ) + 1)) (by positivity)
  have hε : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ by simpa only [Real.norm_eq_abs] using (hbound n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hev := fixedData_scaled_vanishingEnergy_confinement hω hι hιe hL₀ hL₁
    hne₀ hne₁ D hε tendsto_one_div_add_atTop_nhds_zero_nat hU hinter
  obtain ⟨n, hn⟩ := hev.exists
  exact hfail n (fun x y u hE ↦ hn x y u hE.le)

end JainFirst.Floer
