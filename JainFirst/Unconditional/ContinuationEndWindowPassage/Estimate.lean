module

public import JainFirst.Unconditional.ContinuationEndWindowPassage.ConfinedGradient
public import JainFirst.Unconditional.ContinuationEndWindowPassage.LocalReading
public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryOneSided
import all JainFirst.Unconditional.Extraction.SmallEnergy.StripCharts

/-! A confined derivative bound on the actual closed strip from the local
ordinary equation. The two sides can have different fixed endpoint structures. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped Manifold OnePoint Topology

namespace JainFirst.Unconditional.ContinuationEndWindowPassage

open Extraction.SmallEnergy

set_option autoImplicit false

variable {E H M H₀ H₁ F₀ F₁ N₀ N₁ Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {form : SmoothTwoForm I M}

theorem exists_confined_local_strip_gradient [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    [FiniteDimensional ℝ F₀] [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀}
    [I₀.Boundaryless] [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ (⊤ : ℕ∞) N₀]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
    [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ (⊤ : ℕ∞) N₁]
    (hform : form.IsNondegenerate) {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) 1 ι)
    (hιe : Topology.IsEmbedding ι) {J₀ J₁ : SmoothAlmostComplexStructure I M} (hJ₀ : form.Tames J₀) (hJ₁ : form.Tames J₁)
    {i₀ : N₀ → M} (hL₀ : hform.IsLagrangianEmbedding I₀ i₀)
    {i₁ : N₁ → M} (hL₁ : hform.IsLagrangianEmbedding I₁ i₁)
    (hclosed₀ : IsClosed (range i₀)) (hclosed₁ : IsClosed (range i₁))
    {K : Set M} (hK : IsCompact K)
    {P : OnePoint ℕ → Floer.StripData form}
    (hends : ∀ p (x : M), (P p).complexStructure.tangentEndomorphism (0, x) = J₀.toEndomorphism x ∧
      (P p).complexStructure.tangentEndomorphism (1, x) = J₁.toEndomorphism x)
    (hlow : HalfChartDataConvergeWithin form (stripLowerJ P) stripZero (stripLowerKt P)
      (ball (0 : ℝ × ℝ) 1))
    (hupp : HalfChartDataConvergeWithin form (stripUpperJ P) stripZero (stripUpperKt P)
      (ball (0 : ℝ × ℝ) 1)) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ),
      ∀ (m : C(Floer.ChordInterval × Floer.ChordInterval, M)) ⦃z : ℝ × ℝ⦄ ⦃r : ℝ⦄,
      let S := ball z r ∩ Floer.closedStrip
      z ∈ Floer.closedStrip → 0 < r → r ≤ 1 / 4 →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (Floer.stripMap m) Floer.closedStrip →
      (∀ q ∈ ball z r ∩ Floer.openStrip,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) ((P p).domainStructure q (Floer.stripMap m q))
          (form.perturbedMFDeriv (fun _ _ ↦ 0)
            (fun w x ↦ (P p).hamiltonian (w.2, x)) (Floer.stripMap m) q).toLinearMap) →
      (∀ q ∈ ball z r, q.2 = 0 → Floer.stripMap m q ∈ range i₀) →
      (∀ q ∈ ball z r, q.2 = 1 → Floer.stripMap m q ∈ range i₁) →
      MapsTo (Floer.stripMap m) S K → IntegrableOn (Floer.stripDensity (P p) m) S →
      0 ≤ r ^ 2 + ∫ y in S, Floer.stripDensity (P p) m y →
      r ^ 2 + ∫ y in S, Floer.stripDensity (P p) m y < δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ Floer.stripMap m) Floer.closedStrip z‖ ^ 2 ≤
          C * (r ^ 2 + ∫ y in S, Floer.stripDensity (P p) m y) := by
  set Dset : Set (ℝ × ℝ) := closedBall (0 : ℝ × ℝ) (3 / 4) ∩ upperHalf with hDset_def
  have hDc : IsCompact Dset :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_snd)
  have hDU : Dset ⊆ ball (0 : ℝ × ℝ) 1 := fun z hz ↦
    closedBall_subset_ball (by norm_num) hz.1
  have hDH : Dset ⊆ upperHalf := inter_subset_right
  have hJt₀ : ∀ p, ∀ z ∈ Dset, ∀ x : M, (hform.symplecticFormAt x).Tames (stripLowerJ P p z x) := by
    intro p z _ x v hv
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, stripLowerJ, domainStructure_apply]
    exact (P p).tame _ _ _ hv
  have hJt₁ : ∀ p, ∀ z ∈ Dset, ∀ x : M, (hform.symplecticFormAt x).Tames (stripUpperJ P p z x) := by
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
  have hedge : ∀ z ∈ reflectDomain (ball (0 : ℝ × ℝ) 1), z.2 = 0 → z ∈ ball (0 : ℝ × ℝ) 1 :=
    fun z hz hz0 ↦ (mem_reflectDomain_iff_of_nonneg hz0.ge).1 hz
  have hDrefl : Dset ⊆ reflectDomain (ball (0 : ℝ × ℝ) 1) :=
    fun z hz ↦ inter_upperHalf_subset_reflectDomain _ ⟨hDU hz, hDH hz⟩
  obtain ⟨δ₀, hδ₀, C₀, hC₀, hev₀⟩ := confined_half_reading_gradient hform hι hιe hJ₀
    hL₀ hclosed₀ hK (isOpen_reflectDomain isOpen_ball) hDc hDrefl hDH
    (halfChartDataConverge_reflectDomain isOpen_ball hlow) hJt₀
    (fun p z hz hz0 ↦ hJb₀ p z (hedge z hz hz0) hz0) (fun _ _ _ _ _ ↦ rfl)
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hev₁⟩ := confined_half_reading_gradient hform hι hιe hJ₁
    hL₁ hclosed₁ hK (isOpen_reflectDomain isOpen_ball) hDc hDrefl hDH
    (halfChartDataConverge_reflectDomain isOpen_ball hupp) hJt₁
    (fun p z hz hz0 ↦ hJb₁ p z (hedge z hz hz0) hz0) (fun _ _ _ _ _ ↦ rfl)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, max C₀ C₁, le_max_of_le_left hC₀, ?_⟩
  filter_upwards [hev₀, hev₁] with p h0 h1
  intro m z r S hz hr hr4 hSmooth hEq hLower hUpper hconf hint hI hE
  dsimp only [S] at hconf hint hI hE ⊢
  have hz0 : 0 ≤ z.2 := hz.1
  have hz1 : z.2 ≤ 1 := hz.2
  by_cases hz2 : z.2 ≤ 1 / 2
  · -- The lower edge: the translation by `(z.1, 0)`.
    set c : ℝ × ℝ := (z.1, 0) with hc_def
    have hzc : c + (1 : ℝ) • ((0 : ℝ), z.2) = z := by simp [c]
    have hcε : ((1 : ℝ) = 1 ∧ c.2 = 0) ∨ ((1 : ℝ) = -1 ∧ c.2 = 1) := Or.inl ⟨rfl, rfl⟩
    have h := local_strip_reading hι m hSmooth hcε (J' := stripLowerJ P p) (Kt' := stripLowerKt P p)
      (fun q ↦ domainStructure_congr _ (by simp [c]))
      (by funext q x; simp [stripLowerKt, c]) (L := range i₀) subset_rfl h0
      (z' := ((0 : ℝ), z.2)) rfl hz0 hz2 hr hr4
      (fun q hq hq0 ↦ hLower _ (by
        rw [← hzc]
        change q ∈ (fun q ↦ c + (1 : ℝ) • q) ⁻¹' (ball (c + (1 : ℝ) • ((0 : ℝ), z.2)) r)
        rwa [preimage_affine_ball c (by norm_num : |(1 : ℝ)| = 1)])
        (by simp [c, hq0]))
      (by rw [hzc]; exact hEq) (by rw [hzc]; exact hconf) (by rw [hzc]; exact hint)
      (by rw [hzc]; exact hE.trans_le (min_le_left _ _))
    rw [hzc] at h
    exact h.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hI)
  · -- The upper edge: the half-turn about `(z.1 / 2, 1 / 2)`.
    push Not at hz2
    set c : ℝ × ℝ := (z.1, 1) with hc_def
    have hzc : c + (-1 : ℝ) • ((0 : ℝ), 1 - z.2) = z := by
      ext <;> simp [c]
    have hcε : ((-1 : ℝ) = 1 ∧ c.2 = 0) ∨ ((-1 : ℝ) = -1 ∧ c.2 = 1) := Or.inr ⟨rfl, rfl⟩
    have h := local_strip_reading hι m hSmooth hcε (J' := stripUpperJ P p) (Kt' := stripUpperKt P p)
      (fun q ↦ domainStructure_congr _ (by simp [c, stripTop]))
      (by funext q x; simp [stripUpperKt, c, stripTop]) (L := range i₁) subset_rfl h1
      (z' := ((0 : ℝ), 1 - z.2)) rfl (by linarith) (by linarith) hr hr4
      (fun q hq hq0 ↦ hUpper _ (by
        rw [← hzc]
        change q ∈ (fun q ↦ c + (-1 : ℝ) • q) ⁻¹' (ball (c + (-1 : ℝ) • ((0 : ℝ), 1 - z.2)) r)
        rwa [preimage_affine_ball c (by norm_num : |(-1 : ℝ)| = 1)])
        (by simp [c, hq0]))
      (by rw [hzc]; exact hEq) (by rw [hzc]; exact hconf) (by rw [hzc]; exact hint)
      (by rw [hzc]; exact hE.trans_le (min_le_right _ _))
    rw [hzc] at h
    exact h.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hI)

end JainFirst.Unconditional.ContinuationEndWindowPassage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.exists_confined_local_strip_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.exists_confined_local_strip_gradient
