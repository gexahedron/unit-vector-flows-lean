module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.AffineCharts
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.ExactCollars
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all JainFirst.Floer.Strip

/-! One derivative bound for the actual fixed-brane continuation problem:
a compact central rectangle and its two unchanged ordinary collars. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Extraction.SmallEnergy Floer ContinuationEndWindowPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M Y F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {D : ContinuationData form}

local notation "R2" => (ℝ × ℝ)
local notation "W" => relativeBall

/-- Uniform derivative estimate for the genuine fixed-boundary problem
with the two preserved original boundary structures. The strip is not
replaced by an autonomous strip on its central region. -/
theorem fixed_boundary_global_gradient_of_exact_tails
    (hform : form.IsNondegenerate) {i : M → Y} (hi : ContMDiff I 𝓘(ℝ, Y) 1 i)
    (hiE : IsEmbedding i)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hform.IsLagrangianEmbedding I₀ j₀) (hj₁ : hform.IsLagrangianEmbedding I₁ j₁)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    {K : Set M} (hK : IsCompact K)
    {Pneg Ppos : StripData form} (hneg : D.ExactOnStripData Pneg (Iic 0))
    (hpos : D.ExactOnStripData Ppos (Ici 1))
    {J₀ J₁ : SmoothAlmostComplexStructure I M}
    (hJ₀ : ∀ s x, D.complexStructure.tangentEndomorphism ((s, 0), x) = J₀.toEndomorphism x)
    (hJ₁ : ∀ s x, D.complexStructure.tangentEndomorphism ((s, 1), x) = J₁.toEndomorphism x) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {input output : C(ChordInterval, M)}
      (u : ContinuationStrip D (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output),
      MapsTo (stripMap u.map) closedStrip K →
      ∀ ⦃z : R2⦄ ⦃r : ℝ⦄, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ q in W z r, continuationDensity D u.map q < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ stripMap u.map) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in W z r, continuationDensity D u.map q) := by
  let R : Set R2 := Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) (3 / 4)
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hRH : R ⊆ upperHalf := fun _ h ↦ h.2.1
  have hT₀ : form.Tames J₀ := by
    rw [SmoothTwoForm.tames_iff]
    intro x v hv
    change 0 < form.eval₂ x v (J₀.toEndomorphism x v)
    rw [← hJ₀ 0]
    exact D.tame _ x v hv
  have hT₁ : form.Tames J₁ := by
    rw [SmoothTwoForm.tames_iff]
    intro x v hv
    change 0 < form.eval₂ x v (J₁.toEndomorphism x v)
    rw [← hJ₁ 0]
    exact D.tame _ x v hv
  have hB₀ (q : R2) (hq : q.2 = 0) (x : M) :
      readingStructure D (0, 0) 1 q x = J₀.almostComplexStructureAt x := by
    ext v
    simp only [readingStructure, SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply,
      one_smul, Prod.mk_zero_zero, zero_add]
    rw [show q = (q.1, 0) by rw [← hq]]
    exact DFunLike.congr_fun (hJ₀ q.1 x) v
  have hB₁ (q : R2) (hq : q.2 = 0) (x : M) :
      readingStructure D (0, 1) (-1) q x = J₁.almostComplexStructureAt x := by
    ext v
    simp only [readingStructure, SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    rw [show ((0, 1) + (-1 : ℝ) • q) = (-q.1, 1) by ext <;> simp [hq]]
    exact DFunLike.congr_fun (hJ₁ (-q.1) x) v
  obtain ⟨δ₀, hδ₀, C₀, hC₀, hlow⟩ := exists_affine_confined_gradient hform hi hiE
    hj₀ hclosed₀ hK (Or.inl ⟨rfl, rfl⟩) hT₀ hB₀ hR hRH
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hupp⟩ := exists_affine_confined_gradient hform hi hiE
    hj₁ hclosed₁ hK (Or.inr ⟨rfl, rfl⟩) hT₁ hB₁ hR hRH
  obtain ⟨δneg, hδneg, Cneg, hCneg, hEneg⟩ := exists_localGradientEstimate (P := Pneg)
    hform hi hiE hj₀ hj₁ hclosed₀ hclosed₁ hK
  obtain ⟨δpos, hδpos, Cpos, hCpos, hEpos⟩ := exists_localGradientEstimate (P := Ppos)
    hform hi hiE hj₀ hj₁ hclosed₀ hclosed₁ hK
  let δ := min (min δ₀ δ₁) (min δneg δpos)
  let C := C₀ + C₁ + Cneg + Cpos
  refine ⟨δ, lt_min (lt_min hδ₀ hδ₁) (lt_min hδneg hδpos), C, by positivity, ?_⟩
  intro input output u hConf z r hz hr hr4 hE
  have hm : 0 ≤ r ^ 2 + ∫ q in W z r, continuationDensity D u.map q :=
    add_nonneg (sq_nonneg _) (continuation_ball_mass_nonneg u z r)
  have hC (a : ℝ) (ha : a ≤ C) :
      a * (r ^ 2 + ∫ q in W z r, continuationDensity D u.map q) ≤
        C * (r ^ 2 + ∫ q in W z r, continuationDensity D u.map q) :=
    mul_le_mul_of_nonneg_right ha hm
  have hRball {w : R2} (hw : |w.1| ≤ 5 / 4) (hw2 : w.2 ≤ 1 / 2) :
      ball w r ∩ upperHalf ⊆ R := by
    intro q hq
    have hd := mem_ball.1 hq.1
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hd
    have hl := abs_le.1 hw
    have hq1 := abs_lt.1 hd.1
    have hq2 := abs_lt.1 hd.2
    exact ⟨⟨by linarith, by linarith⟩, ⟨hq.2, by linarith⟩⟩
  have hA (w : R2) (hw : w ∈ ball z r) : |w.1 - z.1| < r := by
    have hd := mem_ball.1 hw
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hd
    exact hd.1
  by_cases hleft : z.1 ≤ -(1 / 4)
  · have he : r ^ 2 + ∫ q in W z r, continuationDensity D u.map q < δneg :=
      hE.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact (actual_collar_gradient hEneg u hneg (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hz hr hr4
      (fun q hq ↦ by
        change q.1 ≤ 0
        linarith [(abs_lt.1 (hA q hq.1)).2]) (fun q hq ↦ hConf hq.2) he).trans
      (hC _ (by dsimp [C]; linarith))
  by_cases hright : 1 + 1 / 4 ≤ z.1
  · have he : r ^ 2 + ∫ q in W z r, continuationDensity D u.map q < δpos :=
      hE.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact (actual_collar_gradient hEpos u hpos (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hz hr hr4
      (fun q hq ↦ by
        change 1 ≤ q.1
        linarith [(abs_lt.1 (hA q hq.1)).1]) (fun q hq ↦ hConf hq.2) he).trans
      (hC _ (by dsimp [C]; linarith))
  have habs : |z.1| ≤ 5 / 4 := abs_le.2 ⟨by push Not at hleft; linarith, by push Not at hright; linarith⟩
  by_cases hz₂ : z.2 ≤ 1 / 2
  · have ht : ((0, 0) + (1 : ℝ) • z) = z := by simp
    have he : r ^ 2 + ∫ q in W z r, continuationDensity D u.map q < δ₀ :=
      hE.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h := hlow u hz.1 hz₂ hr hr4 (hRball habs hz₂)
      (fun q _ hq ↦ by
        have h0 : chordParameter 0 = chordStart := by apply Subtype.ext; simp [chordParameter]
        have hq' : ((0, 0) + (1 : ℝ) • q) = q := by simp
        rw [hq', stripMap, hq, h0]
        exact u.atLower _)
      (by rw [ht]; exact fun q hq ↦ hConf hq.2)
      (by rw [ht]; exact he)
    rw [ht] at h
    exact h.trans (hC _ (by dsimp [C]; linarith))
  · push Not at hz₂
    let w : R2 := (-z.1, 1 - z.2)
    have ht : ((0, 1) + (-1 : ℝ) • w) = z := by ext <;> simp [w]
    have hw0 : 0 ≤ w.2 := by dsimp [w]; linarith [hz.2]
    have hw2 : w.2 ≤ 1 / 2 := by dsimp [w]; linarith
    have he : r ^ 2 + ∫ q in W z r, continuationDensity D u.map q < δ₁ :=
      hE.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h := hupp u hw0 hw2 hr hr4 (hRball (by simpa [w] using habs) hw2)
      (fun q _ hq ↦ by
        have h1 : chordParameter 1 = chordFinish := by apply Subtype.ext; simp [chordParameter]
        have hq' : (((0 : ℝ), (1 : ℝ)) + (-1 : ℝ) • q).2 = 1 := by simp [hq]
        rw [stripMap, hq', h1]
        exact u.atUpper _)
      (by rw [ht]; exact fun q hq ↦ hConf hq.2)
      (by rw [ht]; exact he)
    rw [ht] at h
    exact h.trans (hC _ (by dsimp [C]; linarith))

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.fixed_boundary_global_gradient_of_exact_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.fixed_boundary_global_gradient_of_exact_tails
