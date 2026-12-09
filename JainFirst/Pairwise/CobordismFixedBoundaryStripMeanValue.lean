module

public import JainFirst.Pairwise.CobordismFixedBoundaryLocalMeanValue
import all JainFirst.Floer.Strip
import all JainFirst.StripBubble2Native
import all JainFirst.Unconditional.Extraction.SmallEnergy.StripCharts

/-!
# Physical readback of the localized zero-H small energy estimate

The translated and half-turned windows retain the original strip, energy
and boundary. The localized chart confinement is retained as a hypothesis
on the physical ball; no replacement compact ambient is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold OnePoint

namespace JainFirst.Pairwise

open Floer JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)
local notation "Iₚ" => 𝓘(ℝ, Point)

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

/-- The locally confined mean-value bound is a bound on the same physical
strip energy and the original full closed-strip within derivative. -/
theorem cobordismFixedBoundary_stripMeanValue_readback
    {ι : M → W} (hι : ContMDiff I 𝓘(ℝ, W) 1 ι) (u : Strip A input output)
    (upper : Bool) (s t r : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2))
    (hr : 0 < r) (hr₄ : r ≤ 1 / 4)
    {O L : Set M} (hL : (if upper then L₁ else L₀) ⊆ L)
    {δ C : ℝ}
    (hSE : ∀ w : Point → M,
      let S := ball ((0 : ℝ), t) r ∩ upperHalf
      let Kt := cobordismFixedBoundary_halfReadKt A upper
      let J := cobordismFixedBoundary_halfReadJ A upper
      let e := form.floerEnergyDensity (fun _ _ ↦ 0) Kt w
      ContMDiffOn Iₚ I 3 w S →
      (∀ y ∈ ball ((0 : ℝ), t) r, 0 < y.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (w y)) (form.perturbedMFDeriv (fun _ _ ↦ 0) Kt w y).toLinearMap) →
      (∀ y ∈ ball ((0 : ℝ), t) r, y.2 = 0 → w y ∈ L) →
      IntegrableOn e S → MapsTo w S O →
      0 ≤ r ^ 2 + ∫ y in S, e y → r ^ 2 + ∫ y in S, e y < δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ w) upperHalf (0, t)‖ ^ 2 ≤ C * (r ^ 2 + ∫ y in S, e y)) :
    let ε : ℝ := if upper then -1 else 1
    let c : Point := (s, if upper then 1 else 0)
    let z := c + ε • ((0 : ℝ), t)
    let S := ball z r ∩ closedStrip
    let m := r ^ 2 + ∫ y in S, stripDensity A u.map y
    MapsTo (stripMap u.map) S O → m < δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip z‖ ^ 2 ≤ C * m := by
  let ε : ℝ := if upper then -1 else 1
  let c : Point := (s, if upper then 1 else 0)
  let z' : Point := (0, t)
  let z := c + ε • z'
  let S := ball z r ∩ closedStrip
  let Q := ball z' r ∩ upperHalf
  let T (q : Point) := c + ε • q
  let J := cobordismFixedBoundary_halfReadJ A upper
  let Kt := cobordismFixedBoundary_halfReadKt A upper
  let v := stripMap u.map
  let w := v ∘ T
  let e := stripDensity A u.map
  let e' := form.floerEnergyDensity (fun _ _ ↦ 0) Kt w
  change MapsTo v S O → r ^ 2 + ∫ y in S, e y < δ → _
  intro hcon hE
  have hcε : (ε = 1 ∧ c.2 = 0) ∨ (ε = -1 ∧ c.2 = 1) := by cases upper <;> simp [ε, c]
  have hε1 : |ε| = 1 := by cases upper <;> simp [ε]
  have hε0 : ε ≠ 0 := by cases upper <;> simp [ε]
  have hε2 : ε ^ 2 = 1 := by cases upper <;> norm_num [ε]
  have hεpm : ε = 1 ∨ ε = -1 := hcε.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hpre : T ⁻¹' closedStrip = closedStrip := preimage_affine_closedStrip hcε
  have hS : T ⁻¹' S = Q := by
    change T ⁻¹' (ball (c + ε • z') r ∩ closedStrip) = Q
    rw [preimage_inter, preimage_affine_ball c hε1, hpre, ball_inter_closedStrip ht.2 hr₄]
  have hmap : MapsTo T Q S := fun q hq ↦ (show q ∈ T ⁻¹' S from hS ▸ hq)
  have hmap' : MapsTo T Q closedStrip := fun q hq ↦ (hmap hq).2
  have hJ (q : Point) : J q = A.domainStructure (T q) := by
    cases upper
    · exact domainStructure_congr _ (by simp [T, ε, c])
    · exact domainStructure_congr _ (by simp [T, ε, c, stripTop])
  have hKt : Kt = fun q x ↦ ε * A.hamiltonian ((T q).2, x) := by
    funext q x
    cases upper <;> simp [Kt, cobordismFixedBoundary_halfReadKt, T, ε, c, stripLowerKt, stripUpperKt, stripTop]
  have hlt : ∀ q ∈ ball z' r, q.2 < 1 := by
    intro q hq
    have hd := mem_ball.1 hq
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
    have h2 := (le_max_right _ _).trans_lt hd
    change |q.2 - t| < r at h2
    linarith [(abs_lt.1 h2).2, ht.2]
  have hTsm : ContMDiff Iₚ Iₚ (⊤ : ℕ∞) T := by
    apply ContDiff.contMDiff
    change ContDiff ℝ _ (fun q : Point ↦ c + ε • q)
    fun_prop
  have hw : ContMDiffOn Iₚ I 3 w Q := (u.smooth.of_le (by simp)).comp (hTsm.of_le (by simp)).contMDiffOn hmap'
  have heq : ∀ q ∈ ball z' r, 0 < q.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J q (w q)) (form.perturbedMFDeriv (fun _ _ ↦ 0) Kt w q).toLinearMap := by
    intro q hq hq2
    rw [hJ q, hKt]
    exact u.rescaled_intrinsic_equation hε0 (affine_mem_openStrip hcε hq2 (hlt q hq))
  have htrace : ∀ q ∈ ball z' r, q.2 = 0 → w q ∈ L := by
    intro q _ hq
    apply hL
    cases upper
    · exact stripMap_mem_lower u (by simp [T, ε, c, hq])
    · exact stripMap_mem_upper u (by simp [T, ε, c, hq])
  have hdens (q : Point) : e' q = e (T q) := by
    change form.floerEnergyDensity (fun _ _ ↦ 0) Kt w q = stripDensity A u.map (T q)
    rw [hKt]
    change form.floerEnergyDensity (fun _ _ ↦ 0)
      (fun q x ↦ ε * A.hamiltonian ((c + ε • q).2, x))
      (fun q ↦ stripMap u.map (c + ε • q)) q = stripDensity A u.map (c + ε • q)
    rw [u.rescaled_density c q ε, hε2, one_mul]
  have hFun : e' = e ∘ T := funext hdens
  have hmp := measurePreserving_affine c hεpm
  have hme := measurableEmbedding_affine c hε0
  have hintS : IntegrableOn e S := u.finiteEnergy.mono_set_ae (closedStrip_ae_le_openStrip inter_subset_right)
  have hint : IntegrableOn e' Q := by
    rw [hFun, ← hS]
    exact (hmp.integrableOn_comp_preimage hme).2 hintS
  have hEeq : (∫ q in Q, e' q) = ∫ y in S, e y := by
    rw [hFun, ← hS]
    exact hmp.setIntegral_preimage_emb hme _ _
  have hSmeas : MeasurableSet S := measurableSet_ball.inter (isClosed_Icc.preimage continuous_snd).measurableSet
  have hnon : 0 ≤ ∫ y in S, e y := by
    refine setIntegral_nonneg_of_ae_restrict ((ae_restrict_iff' hSmeas).2 ?_)
    filter_upwards [closedStrip_ae_le_openStrip (S := S) inter_subset_right] with q hq hqS
    exact u.density_nonneg (hq hqS)
  have hg := hSE w hw heq htrace hint (hcon.comp hmap) (by rw [hEeq]; positivity) (by rwa [hEeq])
  have hN : {q : Point | q.2 < 1} ∈ 𝓝 z' :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds (show z'.2 < 1 by linarith [ht.2])
  have hsets : upperHalf ∩ {q : Point | q.2 < 1} = T ⁻¹' closedStrip ∩ {q | q.2 < 1} := by
    rw [hpre]
    ext q
    simp only [mem_inter_iff, mem_upperHalf, mem_ofPred_eq, Floer.closedStrip, mem_Icc]
    exact ⟨fun h ↦ ⟨⟨h.1, h.2.le⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  have hz'S : z' ∈ closedStrip := ⟨ht.1, by linarith [ht.2]⟩
  have huniq : UniqueDiffWithinAt ℝ (T ⁻¹' closedStrip) z' := by
    rw [hpre]; exact uniqueDiffOn_closedStrip z' hz'S
  have hzS : z ∈ closedStrip := hmap' ⟨mem_ball_self hr, mem_upperHalf.2 ht.1⟩
  have hdiff : DifferentiableWithinAt ℝ (ι ∘ v) closedStrip z :=
    ((contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn (u.smooth.of_le (by simp)))).differentiableOn
      one_ne_zero) _ hzS
  have hfd : fderivWithin ℝ (ι ∘ w) upperHalf z' = ε • fderivWithin ℝ (ι ∘ v) closedStrip z := by
    rw [fderivWithin_congr_set_nhds hN hsets]
    exact fderivWithin_comp_affine (g := ι ∘ v) hdiff huniq
  change r ^ 2 * ‖fderivWithin ℝ (ι ∘ w) upperHalf z'‖ ^ 2 ≤ C * (r ^ 2 + ∫ y in Q, e' y) at hg
  rw [hfd, norm_smul, Real.norm_eq_abs, hε1, one_mul, hEeq] at hg
  exact hg

end JainFirst.Pairwise
