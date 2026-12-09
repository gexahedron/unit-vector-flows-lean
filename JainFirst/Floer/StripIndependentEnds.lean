module

public import JainFirst.Floer.StripUniformConfinement

/-! The two strip boundary estimates use independent frozen target structures.
Their combination therefore requires no equality between the structures at
strip times zero and one. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped Manifold OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

variable {E H M : Type} {H₀ H₁ F₀ F₁ N₀ N₁ Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ω : SmoothTwoForm I M}

/-- The native boundary mean-value estimate with separately fixed structures
on the lower and upper edges. The threshold is the minimum of the two
boundary thresholds, and the bound is the maximum of their constants. -/
theorem exists_uniform_smallEnergy_strip_independentEnds [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    [FiniteDimensional ℝ F₀] [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀}
    [I₀.Boundaryless] [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ (⊤ : ℕ∞) N₀]
    [CompactSpace N₀] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
    [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ (⊤ : ℕ∞) N₁] [CompactSpace N₁]
    (hω : ω.IsNondegenerate) {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) 1 ι)
    (hιe : Topology.IsEmbedding ι) {J₀ J₁ : SmoothAlmostComplexStructure I M}
    (hJ₀ : ω.Tames J₀) (hJ₁ : ω.Tames J₁)
    {i₀ : N₀ → M} (hL₀ : hω.IsLagrangianEmbedding I₀ i₀)
    {i₁ : N₁ → M} (hL₁ : hω.IsLagrangianEmbedding I₁ i₁)
    {P : OnePoint ℕ → Floer.StripData ω}
    (hends : ∀ p (x : M), (P p).complexStructure.tangentEndomorphism (0, x) = J₀.toEndomorphism x ∧
      (P p).complexStructure.tangentEndomorphism (1, x) = J₁.toEndomorphism x)
    (hlow : HalfChartDataConvergeWithin ω (stripLowerJ P) stripZero (stripLowerKt P)
      (ball (0 : ℝ × ℝ) 1))
    (hupp : HalfChartDataConvergeWithin ω (stripUpperJ P) stripZero (stripUpperKt P)
      (ball (0 : ℝ × ℝ) 1)) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ),
      ∀ (x y : Floer.HamiltonianChord (P p) (range i₀) (range i₁)) (u : Floer.Strip (P p) x y)
        ⦃z : ℝ × ℝ⦄ ⦃r : ℝ⦄, z ∈ Floer.closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ y in ball z r ∩ Floer.closedStrip, Floer.stripDensity (P p) u.map y < δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ Floer.stripMap u.map) Floer.closedStrip z‖ ^ 2 ≤
          C * (r ^ 2 + ∫ y in ball z r ∩ Floer.closedStrip, Floer.stripDensity (P p) u.map y) ∧
        r ^ 2 * floerEnergyDensityWithin ω (fun _ _ ↦ 0) (fun w x ↦ (P p).hamiltonian (w.2, x))
            (Floer.stripMap u.map) Floer.closedStrip z ≤
          C * (r ^ 2 + ∫ y in ball z r ∩ Floer.closedStrip, Floer.stripDensity (P p) u.map y) := by
  set Dset : Set (ℝ × ℝ) := closedBall (0 : ℝ × ℝ) (3 / 4) ∩ upperHalf with hDset_def
  have hDc : IsCompact Dset :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_snd)
  have hDU : Dset ⊆ ball (0 : ℝ × ℝ) 1 := fun z hz ↦
    closedBall_subset_ball (by norm_num) hz.1
  have hDH : Dset ⊆ upperHalf := inter_subset_right
  have hJt₀ : ∀ p, ∀ z ∈ Dset, ∀ x : M, (hω.symplecticFormAt x).Tames (stripLowerJ P p z x) := by
    intro p z _ x v hv
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, stripLowerJ, domainStructure_apply]
    exact (P p).tame _ _ _ hv
  have hJt₁ : ∀ p, ∀ z ∈ Dset, ∀ x : M, (hω.symplecticFormAt x).Tames (stripUpperJ P p z x) := by
    intro p z _ x v hv
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, stripUpperJ, domainStructure_apply]
    exact (P p).tame _ _ _ hv
  have hJb₀ : ∀ p, ∀ z ∈ ball (0 : ℝ × ℝ) 1, z.2 = 0 → ∀ x,
      stripLowerJ P p z x = J₀.almostComplexStructureAt x := by
    intro p z _ hz x
    ext v
    rw [stripLowerJ, domainStructure_apply, hz, (hends p x).1,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  have hJb₁ : ∀ p, ∀ z ∈ ball (0 : ℝ × ℝ) 1, z.2 = 0 → ∀ x,
      stripUpperJ P p z x = J₁.almostComplexStructureAt x := by
    intro p z _ hz x
    ext v
    have h1 : (stripTop + (-1 : ℝ) • z).2 = 1 := by simp [hz]
    rw [stripUpperJ, domainStructure_apply, h1, (hends p x).2,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  obtain ⟨δ₀, hδ₀, C₀, hC₀, hev₀⟩ := exists_uniform_smallEnergy_boundary_oneSided hω hι hιe hJ₀
    hL₀ isOpen_ball hDc hDU hDH hlow hJt₀ hJb₀ (fun _ _ _ _ _ ↦ rfl)
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hev₁⟩ := exists_uniform_smallEnergy_boundary_oneSided hω hι hιe hJ₁
    hL₁ isOpen_ball hDc hDU hDH hupp hJt₁ hJb₁ (fun _ _ _ _ _ ↦ rfl)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, max C₀ C₁, le_max_of_le_left hC₀, ?_⟩
  filter_upwards [hev₀, hev₁] with p h0 h1
  intro x y u z r hz hr hr4 hE
  have hz0 : 0 ≤ z.2 := hz.1
  have hz1 : z.2 ≤ 1 := hz.2
  have hI : 0 ≤ r ^ 2 + ∫ y in ball z r ∩ Floer.closedStrip, Floer.stripDensity (P p) u.map y := by
    have hae := closedStrip_ae_le_openStrip (S := ball z r ∩ Floer.closedStrip)
      inter_subset_right
    have hmeas : MeasurableSet (ball z r ∩ Floer.closedStrip) :=
      measurableSet_ball.inter (isClosed_Icc.preimage continuous_snd).measurableSet
    have : 0 ≤ ∫ y in ball z r ∩ Floer.closedStrip, Floer.stripDensity (P p) u.map y := by
      refine setIntegral_nonneg_of_ae_restrict ((ae_restrict_iff' hmeas).2 ?_)
      filter_upwards [hae] with q hq hqS
      exact u.density_nonneg (hq hqS)
    positivity
  by_cases hz2 : z.2 ≤ 1 / 2
  · -- The lower edge: the translation by `(z.1, 0)`.
    set c : ℝ × ℝ := (z.1, 0) with hc_def
    have hzc : c + (1 : ℝ) • ((0 : ℝ), z.2) = z := by simp [c]
    have hcε : ((1 : ℝ) = 1 ∧ c.2 = 0) ∨ ((1 : ℝ) = -1 ∧ c.2 = 1) := Or.inl ⟨rfl, rfl⟩
    have h := strip_reading hι u hcε (J' := stripLowerJ P p) (Kt' := stripLowerKt P p)
      (fun q ↦ domainStructure_congr _ (by simp [c]))
      (by funext q x; simp [stripLowerKt, c]) (L := range i₀)
      (fun q hq ↦ stripMap_mem_lower u (by simp [c, hq])) subset_rfl h0
      (z' := ((0 : ℝ), z.2)) rfl hz0 hz2 hr hr4 (by
        rw [hzc]; exact hE.trans_le (min_le_left _ _))
    rw [hzc] at h
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hI),
      h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hI)⟩
  · -- The upper edge: the half-turn about `(z.1 / 2, 1 / 2)`.
    push Not at hz2
    set c : ℝ × ℝ := (z.1, 1) with hc_def
    have hzc : c + (-1 : ℝ) • ((0 : ℝ), 1 - z.2) = z := by
      ext <;> simp [c]
    have hcε : ((-1 : ℝ) = 1 ∧ c.2 = 0) ∨ ((-1 : ℝ) = -1 ∧ c.2 = 1) := Or.inr ⟨rfl, rfl⟩
    have h := strip_reading hι u hcε (J' := stripUpperJ P p) (Kt' := stripUpperKt P p)
      (fun q ↦ domainStructure_congr _ (by simp [c, stripTop]))
      (by funext q x; simp [stripUpperKt, c, stripTop]) (L := range i₁)
      (fun q hq ↦ stripMap_mem_upper u (by simp [c, hq])) subset_rfl h1
      (z' := ((0 : ℝ), 1 - z.2)) rfl (by linarith) (by linarith) hr hr4 (by
        rw [hzc]; exact hE.trans_le (min_le_right _ _))
    rw [hzc] at h
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hI),
      h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hI)⟩

end JainFirst.Unconditional.Extraction.SmallEnergy

namespace JainFirst.Floer

open JainFirst.Unconditional.Extraction.SmallEnergy

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M}

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ (⊤ : ℕ∞) N₀]
  [CompactSpace N₀] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [FiniteDimensional ℝ F₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ (⊤ : ℕ∞) N₁]
  [CompactSpace N₁]

/-- The total-energy gradient bound also allows different structures at the
two strip edges; all constants still come from the native mean-value estimate. -/
theorem exists_uniform_lowEnergy_gradient_bound_independentEnds
    (hω : form.IsNondegenerate) {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) 1 ι)
    (hιe : Topology.IsEmbedding ι) {J₀ J₁ : SmoothAlmostComplexStructure I M}
    (hJ₀ : form.Tames J₀) (hJ₁ : form.Tames J₁)
    {i₀ : N₀ → M} (hL₀ : hω.IsLagrangianEmbedding I₀ i₀)
    {i₁ : N₁ → M} (hL₁ : hω.IsLagrangianEmbedding I₁ i₁)
    {P : OnePoint ℕ → StripData form}
    (hends : ∀ p (x : M), (P p).complexStructure.tangentEndomorphism (0, x) = J₀.toEndomorphism x ∧
      (P p).complexStructure.tangentEndomorphism (1, x) = J₁.toEndomorphism x)
    (hlow : HalfChartDataConvergeWithin form (stripLowerJ P) stripZero (stripLowerKt P)
      (ball (0 : ℝ × ℝ) 1))
    (hupp : HalfChartDataConvergeWithin form (stripUpperJ P) stripZero (stripUpperKt P)
      (ball (0 : ℝ × ℝ) 1)) :
    ∃ η > 0, ∃ L > 0, ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ),
      ∀ (x y : HamiltonianChord (P p) (range i₀) (range i₁)) (u : Strip (P p) x y),
        u.energy < η → ∀ z ∈ closedStrip,
          ‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip z‖ ≤ L := by
  obtain ⟨δ, hδ, C, hC, hev⟩ :=
    exists_uniform_smallEnergy_strip_independentEnds hω hι hιe hJ₀ hJ₁ hL₀ hL₁ hends hlow hupp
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

end JainFirst.Floer
