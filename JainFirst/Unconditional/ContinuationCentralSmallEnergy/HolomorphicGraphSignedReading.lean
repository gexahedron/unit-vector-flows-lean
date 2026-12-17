module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.HolomorphicGraphGradient

/-! The two signed edge readings of an autonomous holomorphic graph
retain its energy, its physical source, and its closed-edge derivative. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Extraction.SmallEnergy Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "dens" => (form.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0))

theorem autonomous_graph_signed_reading
    {i : M → Y} (hi : ContMDiff I 𝓘(ℝ, Y) 1 i)
    {u : R2 → M}
    {c : R2} {ε : ℝ} (hcε : (ε = 1 ∧ c.2 = 0) ∨ (ε = -1 ∧ c.2 = 1))
    {J : SmoothAlmostComplexStructure I M}
    {L K : Set M} {D : Set R2} {δ C : ℝ}
    (hSE : ∀ ⦃w : R2 → M⦄ ⦃z : R2⦄ ⦃r : ℝ⦄, 0 < r → z ∈ upperHalf →
      ball z r ∩ upperHalf ⊆ D →
      ContMDiffOn Ib I 3 w (ball z r ∩ upperHalf) →
      (∀ y ∈ ball z r, 0 < y.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J.almostComplexStructureAt (w y)) (mfderiv Ib I w y).toLinearMap) →
      (∀ y ∈ ball z r, y.2 = 0 → w y ∈ L) →
      MapsTo w (ball z r ∩ upperHalf) K →
      IntegrableOn (dens w) (ball z r ∩ upperHalf) →
      r ^ 2 + ∫ y in ball z r ∩ upperHalf, dens w y < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ w) upperHalf z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ y in ball z r ∩ upperHalf, dens w y))
    {z' : R2} (hz'0 : 0 ≤ z'.2) (hz'2 : z'.2 ≤ 1 / 2) {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4)
    (hu : ContMDiffOn Ib I 3 u (ball (c + ε • z') r ∩ closedStrip))
    (hEq : ∀ q ∈ ball (c + ε • z') r, q ∈ openStrip →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J.almostComplexStructureAt (u q)) (mfderiv Ib I u q).toLinearMap)
    (hwin : ball z' r ∩ upperHalf ⊆ D)
    (hL : ∀ q ∈ ball z' r, q.2 = 0 → u (c + ε • q) ∈ L)
    (hK : MapsTo u (ball (c + ε • z') r ∩ closedStrip) K)
    (hInt : IntegrableOn (dens u) (ball (c + ε • z') r ∩ closedStrip))
    (hE : r ^ 2 + ∫ q in ball (c + ε • z') r ∩ closedStrip, dens u q < δ) :
    r ^ 2 * ‖fderivWithin ℝ (i ∘ u) closedStrip (c + ε • z')‖ ^ 2 ≤
      C * (r ^ 2 + ∫ q in ball (c + ε • z') r ∩ closedStrip, dens u q) := by
  let A : R2 → R2 := fun q ↦ c + ε • q
  have hε1 : |ε| = 1 := by rcases hcε with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hε0 : ε ≠ 0 := by rcases hcε with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hε2 : ε ^ 2 = 1 := by rcases hcε with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hεpm : ε = 1 ∨ ε = -1 := by rcases hcε with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hpre : A ⁻¹' closedStrip = closedStrip := preimage_affine_closedStrip hcε
  have hS : A ⁻¹' (ball (c + ε • z') r ∩ closedStrip) = ball z' r ∩ upperHalf := by
    rw [preimage_inter, preimage_affine_ball c hε1, hpre, ball_inter_closedStrip hz'2 hr4]
  let w := u ∘ A
  have hlt1 : ∀ q ∈ ball z' r, q.2 < 1 := by
    intro q hq
    have hd := mem_ball.1 hq
    rw [Prod.dist_eq, Real.dist_eq] at hd
    have h2 := (le_max_right _ _).trans_lt hd
    linarith [(abs_lt.1 h2).2]
  have hAc : ContMDiff Ib Ib ∞ A := by
    refine ContDiff.contMDiff ?_
    show ContDiff ℝ _ (fun q : R2 ↦ c + ε • q)
    fun_prop
  have hmaps : MapsTo A (ball z' r ∩ upperHalf) (ball (c + ε • z') r ∩ closedStrip) := by
    intro q hq
    have : q ∈ A ⁻¹' (ball (c + ε • z') r ∩ closedStrip) := hS ▸ hq
    exact this
  have hw : ContMDiffOn Ib I 3 w (ball z' r ∩ upperHalf) :=
    hu.comp (hAc.of_le (by simp)).contMDiffOn hmaps
  have hzero (g : R2 → M) (q : R2) :
      form.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) g q = mfderiv Ib I g q := by
    apply ContinuousLinearMap.ext
    intro a
    rw [SmoothTwoForm.perturbedMFDeriv_apply, SmoothTwoForm.hamiltonianVectorField_const]
    erw [smul_zero, sub_zero, smul_zero, sub_zero]
    rfl
  have heq : ∀ q ∈ ball z' r, 0 < q.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J.almostComplexStructureAt (w q)) (mfderiv Ib I w q).toLinearMap := by
    intro q hq hq2
    have h := hEq (A q) (hmaps ⟨hq, mem_upperHalf.2 hq2.le⟩).1 (affine_mem_openStrip hcε hq2 (hlt1 q hq))
    rw [← hzero] at h ⊢
    simpa only [mul_zero, w, A, Function.comp_def] using
      (form.isComplexLinearMap_perturbedMFDeriv_rescale_iff
        (Ks := fun _ _ ↦ 0) (Kt := fun _ _ ↦ 0) hε0).2 h
  have hfun : dens w = dens u ∘ A := by
    funext q
    simpa only [mul_zero, hε2, one_mul, w, A, Function.comp_def] using
      form.floerEnergyDensity_rescale (Ks := fun _ _ ↦ 0) (Kt := fun _ _ ↦ 0)
        (u := u) (c := c) (ε := ε) (w := q)
  have hmp := measurePreserving_affine c hεpm
  have hme := measurableEmbedding_affine c hε0
  have hint : IntegrableOn (dens w) (ball z' r ∩ upperHalf) := by
    rw [hfun, ← hS]
    exact (hmp.integrableOn_comp_preimage hme).2 hInt
  have hEeq : ∫ q in ball z' r ∩ upperHalf, dens w q =
      ∫ y in ball (c + ε • z') r ∩ closedStrip, dens u y := by
    rw [hfun, ← hS]
    exact hmp.setIntegral_preimage_emb hme _ _
  have hwK : MapsTo w (ball z' r ∩ upperHalf) K := fun q hq ↦
    hK (show q ∈ A ⁻¹' (ball (c + ε • z') r ∩ closedStrip) from hS ▸ hq)
  have h1 := hSE hr (mem_upperHalf.2 hz'0) hwin hw heq hL hwK hint (by rw [hEeq]; exact hE)
  rw [hEeq] at h1
  have hT : {q : R2 | q.2 < 1} ∈ 𝓝 z' :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds (show z'.2 < 1 by linarith)
  have hsets : upperHalf ∩ {q : R2 | q.2 < 1} = A ⁻¹' closedStrip ∩ {q | q.2 < 1} := by
    rw [hpre]
    ext q
    simp only [mem_inter_iff, mem_upperHalf, mem_ofPred_eq, closedStrip, mem_Icc]
    exact ⟨fun h ↦ ⟨⟨h.1, h.2.le⟩, h.2⟩, fun h ↦ ⟨h.1.1,h.2⟩⟩
  have hz'S : z' ∈ closedStrip := ⟨hz'0, by linarith⟩
  have huniq : UniqueDiffWithinAt ℝ (A ⁻¹' closedStrip) z' := by
    rw [hpre]
    exact uniqueDiffOn_closedStrip z' hz'S
  have hzS : c + ε • z' ∈ closedStrip := (hmaps ⟨mem_ball_self hr, mem_upperHalf.2 hz'0⟩).2
  have hdiff : DifferentiableWithinAt ℝ (i ∘ u) closedStrip (c + ε • z') :=
    (differentiableWithinAt_inter (isOpen_ball.mem_nhds (mem_ball_self hr))).1 (by
      rw [inter_comm]
      exact ((contMDiffOn_iff_contDiffOn.1 (hi.comp_contMDiffOn (hu.of_le (by simp)))).differentiableOn
        one_ne_zero) _ ⟨mem_ball_self hr,hzS⟩)
  have hfd : fderivWithin ℝ (i ∘ w) upperHalf z' =
      ε • fderivWithin ℝ (i ∘ u) closedStrip (c + ε • z') := by
    rw [fderivWithin_congr_set_nhds hT hsets]
    exact fderivWithin_comp_affine (g := i ∘ u) hdiff huniq
  rwa [hfd, norm_smul, Real.norm_eq_abs, hε1, one_mul] at h1

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.autonomous_graph_signed_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.autonomous_graph_signed_reading
