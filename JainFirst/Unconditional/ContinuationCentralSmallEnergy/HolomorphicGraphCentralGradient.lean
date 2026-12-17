module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.HolomorphicGraphSignedReading

/-! A uniform central gradient bound for both original closed-strip edges
of one confined autonomous graph, using the literal two graph labels. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Extraction.SmallEnergy Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M F₀ B₀ N₀ F₁ B₁ N₁ Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace B₀] {I₀ : ModelWithCorners ℝ F₀ B₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace B₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace B₁] {I₁ : ModelWithCorners ℝ F₁ B₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace B₁ N₁] [IsManifold I₁ ∞ N₁]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "dens" => (form.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0))

theorem exists_holomorphic_graph_central_gradient
    (hf : form.IsNondegenerate) {i : M → Y} (hi : ContMDiff I 𝓘(ℝ, Y) 1 i)
    (hie : IsEmbedding i) {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hf.IsLagrangianEmbedding I₀ j₀) (hj₁ : hf.IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {K : Set M} (hK : IsCompact K) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ ⦃u : R2 → M⦄ ⦃z : R2⦄ ⦃r : ℝ⦄,
      z ∈ closedStrip → |z.1| ≤ 5 / 4 → 0 < r → r ≤ 1 / 4 →
      ContMDiffOn Ib I 3 u (ball z r ∩ closedStrip) →
      (∀ q ∈ ball z r, q ∈ openStrip → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J.almostComplexStructureAt (u q)) (mfderiv Ib I u q).toLinearMap) →
      (∀ q ∈ ball z r, q.2 = 0 → u q ∈ range j₀) →
      (∀ q ∈ ball z r, q.2 = 1 → u q ∈ range j₁) →
      MapsTo u (ball z r ∩ closedStrip) K → IntegrableOn (dens u) (ball z r ∩ closedStrip) →
      r ^ 2 + ∫ q in ball z r ∩ closedStrip, dens u q < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ u) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in ball z r ∩ closedStrip, dens u q) := by
  let S : Set R2 := Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) (3/4)
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSH : S ⊆ upperHalf := fun _ h ↦ h.2.1
  obtain ⟨δ₀,hδ₀,C₀,hC₀,h₀⟩ := exists_confined_holomorphic_graph_gradient
    hf hi hie hJ hj₀ hc₀ hK hS hSH
  obtain ⟨δ₁,hδ₁,C₁,hC₁,h₁⟩ := exists_confined_holomorphic_graph_gradient
    hf hi hie hJ hj₁ hc₁ hK hS hSH
  let δ := min δ₀ δ₁
  let C := C₀ + C₁
  refine ⟨δ,lt_min hδ₀ hδ₁,C,by positivity,?_⟩
  intro u z r hz hsz hr hr4 hu he hL hU hconf hI hE
  have hRball {w : R2} (hw : |w.1| ≤ 5 / 4) (hw2 : w.2 ≤ 1 / 2) :
      ball w r ∩ upperHalf ⊆ S := by
    intro q hq
    have hd := mem_ball.1 hq.1
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hd
    have hl := abs_le.1 hw
    have hq1 := abs_lt.1 hd.1
    have hq2 := abs_lt.1 hd.2
    exact ⟨⟨by linarith,by linarith⟩,⟨hq.2,by linarith⟩⟩
  have hE0 : 0 ≤ ∫ q in ball z r ∩ closedStrip, dens u q := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet.inter
      (isClosed_Icc.preimage continuous_snd).measurableSet),
      ae_restrict_of_ae (closedStrip_ae_le_openStrip
        (S := ball z r ∩ closedStrip) inter_subset_right)] with q hq hqOpen
    have hqI : q ∈ openStrip := hqOpen hq
    have heq := he q hq.1 hqI
    rw [isComplexLinearMap_stdComplexLine_iff] at heq
    simp only [ContinuousLinearMap.coe_coe, SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at heq
    erw [SmoothTwoForm.floerEnergyDensity_zero, heq]
    by_cases hh : (mfderiv Ib I u q) stdComplexLineReal = 0
    · simp only [hh, SmoothBundleForm.eval₂_zero_left, Pi.zero_apply, le_refl]
    · exact ((SmoothTwoForm.tames_iff.1 hJ) _ _ hh).le
  have hm : 0 ≤ r ^ 2 + ∫ q in ball z r ∩ closedStrip, dens u q := add_nonneg (sq_nonneg _) hE0
  by_cases hz₂ : z.2 ≤ 1/2
  · have ht : ((0, 0) + (1 : ℝ) • z) = z := by simp
    have h := autonomous_graph_signed_reading hi (Or.inl ⟨rfl,rfl⟩) h₀
      hz.1 hz₂ hr hr4
      (hu := by rw [ht]; exact hu) (hEq := by rw [ht]; exact he) (hRball hsz hz₂)
      (fun q hq hq0 ↦ by rw [show ((0,0) + (1 : ℝ) • q) = q by simp]; exact hL q hq hq0)
      (by rw [ht]; exact hconf)
      (by rw [ht]; exact hI) (by rw [ht]; exact hE.trans_le (min_le_left _ _))
    rw [ht] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hm)
  · let w : R2 := (-z.1,1-z.2)
    have ht : ((0,1) + (-1 : ℝ) • w) = z := by ext <;> simp [w]
    have hw0 : 0 ≤ w.2 := by dsimp [w]; linarith [hz.2]
    have hw2 : w.2 ≤ 1 / 2 := by dsimp [w]; linarith
    have h := autonomous_graph_signed_reading hi (Or.inr ⟨rfl,rfl⟩) h₁
      hw0 hw2 hr hr4
      (hu := by rw [ht]; exact hu) (hEq := by rw [ht]; exact he)
      (hRball (by simpa [w] using hsz) hw2)
      (fun q hq hq0 ↦ by
        have hh : ((0,1) + (-1 : ℝ) • q).2 = 1 := by simp [hq0]
        apply hU _ _ hh
        have heq : ((0,1) + (-1 : ℝ) • q) ∈ ball ((0,1) + (-1 : ℝ) • w) r :=
          show q ∈ (fun q : R2 ↦ (0,1) + (-1 : ℝ) • q) ⁻¹' ball ((0,1) + (-1 : ℝ) • w) r by
            rw [preimage_affine_ball (0,1) (by norm_num : |(-1 : ℝ)| = 1)]
            exact hq
        simpa only [ht] using heq)
      (by rw [ht]; exact hconf)
      (by rw [ht]; exact hI) (by rw [ht]; exact hE.trans_le (min_le_right _ _))
    rw [ht] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hm)

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.exists_holomorphic_graph_central_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.exists_holomorphic_graph_central_gradient
