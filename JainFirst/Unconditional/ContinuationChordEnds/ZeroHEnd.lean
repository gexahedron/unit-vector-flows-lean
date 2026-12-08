module

public import JainFirst.Unconditional.ContinuationChordEnds.TailGradient
public import JainFirst.Unconditional.ContinuationChordEnds.Domination
public import JainFirst.Unconditional.ContinuationChordEnds.SliceWidth
public import JainFirst.NativeInterface.V2.Ends
public import JainFirst.StripIntersection

/-!
# Endpoint existence on a zero-Hamiltonian half-strip, noncompact target

Blueprint action `continuation-maps--central-level-chord-ends`, lane `continuation_chord_ends`.

Let `A` be an autonomous strip datum with zero Hamiltonian and two closed Lagrangian labels, whose
intersection is discrete. Every smooth closed-strip map with values in a compact set which solves the
`A` equation with the two labels on a half-strip `[R, ∞)` (or `(-∞, -R]`), with integrable density
there, converges uniformly at that end to one point of the intersection
(`exists_tendsto_atTop_of_zeroH`, `exists_tendsto_atBot_of_zeroH`).

The route is the manuscript one, with the compact target replaced by the compact image: vanishing
tail energy, a uniform first jet from the confined small-energy estimate (TailGradient.lean),
domination of `∂ₜ` by the density (Domination.lean), Euclidean averaging (SliceWidth.lean), the
uniformly continuous inverse of the ambient embedding on the compact image, and the published
topological step `exists_strip_tendstoUniformlyOn_atTop_of_sliceWidth` (StripEndConvergence.lean).
Discreteness of the intersection follows from the identity-flow nondegeneracy of the retained
asymptotic operators (`isDiscrete_of_nondegeneratePair_id`). Nothing about the end is assumed.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationChordEnds

open JainFirst.Floer JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {form : SmoothTwoForm I M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)

/-- **Isolated chords from the retained nondegenerate operators (zero Hamiltonian).** The identity-flow
nondegeneracy makes the two labels transverse, so their intersection is discrete. -/
theorem isDiscrete_of_nondegeneratePair_id {A : StripData form} (hω : form.IsNondegenerate)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (h : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁) A hω j₀ j₁ (fun _ x ↦ x)) :
    IsDiscrete (range j₀ ∩ range j₁) := by
  refine isDiscrete_range_inter_of_transverse_embeddings h.1.isSmoothEmbedding
    h.2.1.isSmoothEmbedding ?_
  intro a b hab
  have hc := h.2.2.2 a b hab
  change IsCompl (((mfderiv I₀ I j₀ a).range).map (mfderiv I I id (j₀ a)).toLinearMap) _ at hc
  rw [mfderiv_id] at hc
  change IsCompl (((mfderiv I₀ I j₀ a).range).map LinearMap.id)
    ((mfderiv I₁ I j₁ b).range.map LinearMap.id) at hc
  simpa only [Submodule.map_id] using hc

/-- The inverse of a continuous injective map is uniformly continuous on a compact set. -/
theorem exists_inverse_modulus {ι : M → Y} (hιc : Continuous ι) (hinj : Injective ι)
    {Kc : Set M} (hKc : IsCompact Kc) :
    ∀ ε > 0, ∃ η > 0, ∀ x ∈ Kc, ∀ y ∈ Kc, ‖ι x - ι y‖ < η → dist x y < ε := by
  intro ε hε
  by_contra! hbad
  choose x hx y hy hxy hd using fun n : ℕ ↦ hbad (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨p, -, φ, hφ, hlim⟩ := (hKc.prod hKc).tendsto_subseq
    (fun n ↦ (show (x n, y n) ∈ Kc ×ˢ Kc from ⟨hx n, hy n⟩))
  have h1 : Tendsto (fun n ↦ ι (x (φ n)) - ι (y (φ n))) atTop (𝓝 (ι p.1 - ι p.2)) :=
    (((hιc.tendsto _).comp ((continuous_fst.tendsto p).comp hlim))).sub
      ((hιc.tendsto _).comp ((continuous_snd.tendsto p).comp hlim))
  have h2 : Tendsto (fun n ↦ ι (x (φ n)) - ι (y (φ n))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ (hxy (φ n)).le)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
  have hab : p.1 = p.2 := hinj (sub_eq_zero.1 (tendsto_nhds_unique h1 h2))
  have h3 : Tendsto (fun n ↦ dist (x (φ n)) (y (φ n))) atTop (𝓝 (dist p.1 p.2)) :=
    (continuous_dist.tendsto p).comp hlim
  rw [hab, dist_self] at h3
  have := ge_of_tendsto' h3 (fun n ↦ hd (φ n))
  linarith

/-- **Slice width for a zero-Hamiltonian end, along any filter of slices.** -/
theorem eventually_sliceWidth_of_zeroH (hω : form.IsNondegenerate)
    {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) ∞ ι) (hιe : IsEmbedding ι)
    {A : StripData form} (hA : ∀ t x, A.hamiltonian (t, x) = 0)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.IsLagrangianEmbedding I₀ j₀) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    {Kc : Set M} (hKc : IsCompact Kc)
    {v : R2 → M} (hv : ContMDiffOn IR I ∞ v closedStrip) (hvK : MapsTo v closedStrip Kc)
    {T : Set ℝ} (hEq : ∀ z ∈ openStrip, z.1 ∈ T → StripEquationAt A v z)
    (hL₀ : ∀ z ∈ closedStrip, z.1 ∈ T → z.2 = 0 → v z ∈ range j₀)
    (hL₁ : ∀ z ∈ closedStrip, z.1 ∈ T → z.2 = 1 → v z ∈ range j₁)
    (hInt : IntegrableOn (stripRawDensity A v) (T ×ˢ Icc (0 : ℝ) 1))
    {l : Filter ℝ} (hTl : ∀ᶠ s in l, Icc (s - 2) (s + 2) ⊆ T)
    (hE3 : Tendsto (fun s ↦ ∫ z in Icc (s - 1) (s + 2) ×ˢ Icc (0 : ℝ) 1, stripRawDensity A v z)
      l (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, dist (v (s, t)) (v (s, 0)) < ε := by
  set e := stripRawDensity A v with he
  have hpos : ∀ z ∈ openStrip, z.1 ∈ T → 0 ≤ e z :=
    fun z hz hzT ↦ stripRawDensity_nonneg_of_zeroH hA (hEq z hz hzT)
  -- nonnegativity a.e. on a window contained in the tail
  have hposW {W : Set R2} (hWm : MeasurableSet W) (hWT : W ⊆ T ×ˢ Icc (0 : ℝ) 1) :
      0 ≤ᵐ[volume.restrict W] e := by
    rw [EventuallyLE, ae_restrict_iff' hWm]
    filter_upwards [closedStrip_ae_le_openStrip (S := W) (fun z hz ↦ (hWT hz).2)] with z hz hzW
    exact hpos z (hz hzW) (hWT hzW).1
  -- 1. the first-jet bound
  obtain ⟨δ, hδ, G, hG0, hGrad⟩ := exists_slice_gradient_bound hω (hι.of_le (by simp)) hιe hj₀
    hj₁ hclosed₀ hclosed₁ hKc A
  have hGl : ∀ᶠ s in l, ∀ z ∈ Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1,
      ‖fderivWithin ℝ (ι ∘ v) closedStrip z‖ ≤ G + 1 := by
    filter_upwards [hTl, hE3.eventually (gt_mem_nhds hδ)] with s hsT hsE z hz
    have hW3T : Icc (s - 1) (s + 2) ×ˢ Icc (0 : ℝ) 1 ⊆ T ×ˢ Icc (0 : ℝ) 1 :=
      prod_mono ((Icc_subset_Icc (by linarith) le_rfl).trans hsT) le_rfl
    have hW3m : MeasurableSet (Icc (s - 1) (s + 2) ×ˢ Icc (0 : ℝ) 1) :=
      measurableSet_Icc.prod measurableSet_Icc
    have hUW : unitWindow z.1 ⊆ Icc (s - 1) (s + 2) ×ˢ Icc (0 : ℝ) 1 :=
      prod_mono (Icc_subset_Icc (by linarith [hz.1.1]) (by linarith [hz.1.2])) le_rfl
    have hnearT : ∀ q : R2, |q.1 - z.1| ≤ 1 → q.1 ∈ T := by
      intro q hq
      apply hsT
      constructor <;> linarith [(abs_le.1 hq).1, (abs_le.1 hq).2, hz.1.1, hz.1.2]
    have hsq := hGrad hv hvK (fun q hq hqs ↦ hEq q hq (hnearT q hqs.le))
      (fun q hq hqs hq0 ↦ hL₀ q hq (hnearT q hqs) hq0)
      (fun q hq hqs hq1 ↦ hL₁ q hq (hnearT q hqs) hq1)
      ((hInt.mono_set hW3T).mono_set hUW)
      (fun q hq hqo ↦ hpos q hqo (hnearT q (abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)))
      ((setIntegral_mono_set (hInt.mono_set hW3T) (hposW hW3m hW3T)
        (Eventually.of_forall hUW)).trans_lt hsE) z.2 hz.2
    have hz' : ((z.1, z.2) : R2) = z := rfl
    rw [hz'] at hsq
    nlinarith [sq_nonneg (‖fderivWithin ℝ (ι ∘ v) closedStrip z‖ - 1),
      norm_nonneg (fderivWithin ℝ (ι ∘ v) closedStrip z)]
  -- 2. domination of the time derivative
  obtain ⟨C, hC, hdomC⟩ := exists_strip_tangent_domination A (hι.of_le (by simp)) hKc
  have hdom : ∀ᶠ s in l, ∀ z ∈ Icc s (s + 1) ×ˢ Ioo (0 : ℝ) 1,
      ‖fderivWithin ℝ (ι ∘ v) closedStrip z (0, 1)‖ ^ 2 ≤ C * e z := by
    filter_upwards [hTl] with s hsT z hz
    have hzT : z.1 ∈ T := hsT ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    exact norm_timeDerivative_sq_le_density hA (hι.of_le (by simp)) hdomC hv hz.2
      (hvK (Ioo_subset_Icc_self hz.2)) (hEq z hz.2 hzT)
  have heInt : ∀ᶠ s in l, IntegrableOn e (Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1) := by
    filter_upwards [hTl] with s hsT
    exact hInt.mono_set (prod_mono ((Icc_subset_Icc (by linarith) (by linarith)).trans hsT) le_rfl)
  have hE1 : Tendsto (fun s ↦ ∫ z in Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1, e z) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE3 ?_ ?_
    · filter_upwards [hTl] with s hsT
      have hWT : Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ T ×ˢ Icc (0 : ℝ) 1 :=
        prod_mono ((Icc_subset_Icc (by linarith) (by linarith)).trans hsT) le_rfl
      exact integral_nonneg_of_ae (hposW (measurableSet_Icc.prod measurableSet_Icc) hWT)
    · filter_upwards [hTl] with s hsT
      have hW3T : Icc (s - 1) (s + 2) ×ˢ Icc (0 : ℝ) 1 ⊆ T ×ˢ Icc (0 : ℝ) 1 :=
        prod_mono ((Icc_subset_Icc (by linarith) le_rfl).trans hsT) le_rfl
      exact setIntegral_mono_set (hInt.mono_set hW3T)
        (hposW (measurableSet_Icc.prod measurableSet_Icc) hW3T)
        (Eventually.of_forall (prod_mono (Icc_subset_Icc (by linarith) (by linarith)) le_rfl))
  -- 3. Euclidean averaging
  have hf : ContDiffOn ℝ 1 (ι ∘ v) closedStrip :=
    contMDiffOn_iff_contDiffOn.mp ((hι.of_le (by simp)).comp_contMDiffOn (hv.of_le (by simp)))
  have hsmall := eventually_slice_sub_small hf hC hGl hdom heInt hE1
  -- 4. back to the target metric
  intro ε hε
  obtain ⟨η, hη, hmod⟩ := exists_inverse_modulus hιe.continuous hιe.injective hKc ε hε
  filter_upwards [hsmall η hη] with s hs t ht
  exact hmod _ (hvK ht) _ (hvK ⟨le_rfl, zero_le_one⟩) (hs t ht)

/-- Vanishing energy of windows escaping to `+∞` for a density integrable and nonnegative on a
positive half-strip. -/
theorem tendsto_windowEnergy_atTop {e : R2 → ℝ} {R : ℝ}
    (hInt : IntegrableOn e (Ici R ×ˢ Icc (0 : ℝ) 1))
    (hpos : 0 ≤ᵐ[volume.restrict (Ici R ×ˢ Icc (0 : ℝ) 1)] e) (a b : ℝ) :
    Tendsto (fun s ↦ ∫ z in Icc (s + a) (s + b) ×ˢ Icc (0 : ℝ) 1, e z) atTop (𝓝 0) := by
  let S : Set R2 := Ici R ×ˢ (univ : Set ℝ)
  have hSm : MeasurableSet S := measurableSet_Ici.prod MeasurableSet.univ
  let e' := S.indicator e
  have hU : S ∩ (univ ×ˢ Icc (0 : ℝ) 1) = Ici R ×ˢ Icc (0 : ℝ) 1 := by
    ext z; simp [S]
  have he' : IntegrableOn e' (univ ×ˢ Icc (0 : ℝ) 1) := by
    rw [IntegrableOn, integrable_indicator_iff hSm, IntegrableOn, Measure.restrict_restrict hSm, hU]
    exact hInt
  have htail := (tendsto_stripTailIntegrals_zero he').1
  have hshift : Tendsto (fun s : ℝ ↦ s + a) atTop atTop := tendsto_atTop_add_const_right _ a tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (htail.comp hshift) ?_ ?_
  · filter_upwards [eventually_ge_atTop (R - a)] with s hs
    exact setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset
      (prod_mono (fun x hx ↦ show R ≤ x by linarith [hx.1]) le_rfl) hpos)
  · filter_upwards [eventually_ge_atTop (R - a)] with s hs
    have hWS : Icc (s + a) (s + b) ×ˢ Icc (0 : ℝ) 1 ⊆ Ici R ×ˢ Icc (0 : ℝ) 1 :=
      prod_mono (fun x hx ↦ show R ≤ x by linarith [hx.1]) le_rfl
    have heq : (∫ z in Icc (s + a) (s + b) ×ˢ Icc (0 : ℝ) 1, e z) =
        ∫ z in Icc (s + a) (s + b) ×ˢ Icc (0 : ℝ) 1, e' z := by
      refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) ?_
      intro z hz
      exact (indicator_of_mem (show z ∈ S from ⟨(hWS hz).1, mem_univ _⟩) e).symm
    rw [heq]
    refine setIntegral_mono_set (he'.mono_set (prod_mono (subset_univ _) le_rfl)) ?_
      (Eventually.of_forall (prod_mono (fun x hx ↦ show s + a ≤ x from hx.1) le_rfl))
    rw [EventuallyLE, ae_restrict_iff' (measurableSet_Ici.prod measurableSet_Icc)]
    have hpos' := (ae_restrict_iff' (measurableSet_Ici.prod measurableSet_Icc)).1 hpos
    filter_upwards [hpos'] with z hz hzT
    show (0 : ℝ) ≤ S.indicator e z
    by_cases hzS : z ∈ S
    · rw [indicator_of_mem hzS]; exact hz ⟨hzS.1, hzT.2⟩
    · rw [indicator_of_notMem hzS]

/-- Vanishing energy of windows escaping to `-∞` for a density integrable and nonnegative on a
negative half-strip. -/
theorem tendsto_windowEnergy_atBot {e : R2 → ℝ} {R : ℝ}
    (hInt : IntegrableOn e (Iic (-R) ×ˢ Icc (0 : ℝ) 1))
    (hpos : 0 ≤ᵐ[volume.restrict (Iic (-R) ×ˢ Icc (0 : ℝ) 1)] e) (a b : ℝ) :
    Tendsto (fun s ↦ ∫ z in Icc (s + a) (s + b) ×ˢ Icc (0 : ℝ) 1, e z) atBot (𝓝 0) := by
  let S : Set R2 := Iic (-R) ×ˢ (univ : Set ℝ)
  have hSm : MeasurableSet S := measurableSet_Iic.prod MeasurableSet.univ
  let e' := S.indicator e
  have hU : S ∩ (univ ×ˢ Icc (0 : ℝ) 1) = Iic (-R) ×ˢ Icc (0 : ℝ) 1 := by
    ext z; simp [S]
  have he' : IntegrableOn e' (univ ×ˢ Icc (0 : ℝ) 1) := by
    rw [IntegrableOn, integrable_indicator_iff hSm, IntegrableOn, Measure.restrict_restrict hSm, hU]
    exact hInt
  have htail := (tendsto_stripTailIntegrals_zero he').2
  have hshift : Tendsto (fun s : ℝ ↦ s + b) atBot atBot := tendsto_atBot_add_const_right _ b tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (htail.comp hshift) ?_ ?_
  · filter_upwards [eventually_le_atBot (-R - b)] with s hs
    exact setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset
      (prod_mono (fun x hx ↦ show x ≤ -R by linarith [hx.2]) le_rfl) hpos)
  · filter_upwards [eventually_le_atBot (-R - b)] with s hs
    have hWS : Icc (s + a) (s + b) ×ˢ Icc (0 : ℝ) 1 ⊆ Iic (-R) ×ˢ Icc (0 : ℝ) 1 :=
      prod_mono (fun x hx ↦ show x ≤ -R by linarith [hx.2]) le_rfl
    have heq : (∫ z in Icc (s + a) (s + b) ×ˢ Icc (0 : ℝ) 1, e z) =
        ∫ z in Icc (s + a) (s + b) ×ˢ Icc (0 : ℝ) 1, e' z := by
      refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) ?_
      intro z hz
      exact (indicator_of_mem (show z ∈ S from ⟨(hWS hz).1, mem_univ _⟩) e).symm
    rw [heq]
    refine setIntegral_mono_set (he'.mono_set (prod_mono (subset_univ _) le_rfl)) ?_
      (Eventually.of_forall (prod_mono (fun x hx ↦ show x ≤ s + b from hx.2) le_rfl))
    rw [EventuallyLE, ae_restrict_iff' (measurableSet_Iic.prod measurableSet_Icc)]
    have hpos' := (ae_restrict_iff' (measurableSet_Iic.prod measurableSet_Icc)).1 hpos
    filter_upwards [hpos'] with z hz hzT
    show (0 : ℝ) ≤ S.indicator e z
    by_cases hzS : z ∈ S
    · rw [indicator_of_mem hzS]; exact hz ⟨hzS.1, hzT.2⟩
    · rw [indicator_of_notMem hzS]

/-- **Endpoint existence at `+∞`, zero Hamiltonian, noncompact target.** A smooth closed-strip map with
values in a compact set, solving the zero-Hamiltonian endpoint equation with its two closed labels on
`[R, ∞) × [0, 1]` with integrable density there, converges uniformly at `+∞` to one point of the
discrete intersection of the labels. -/
theorem exists_tendsto_atTop_of_zeroH (hω : form.IsNondegenerate)
    {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) ∞ ι) (hιe : IsEmbedding ι)
    {A : StripData form} (hA : ∀ t x, A.hamiltonian (t, x) = 0)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.IsLagrangianEmbedding I₀ j₀) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    (hdisc : IsDiscrete (range j₀ ∩ range j₁))
    {Kc : Set M} (hKc : IsCompact Kc)
    {v : R2 → M} (hv : ContMDiffOn IR I ∞ v closedStrip) (hvK : MapsTo v closedStrip Kc) {R : ℝ}
    (hEq : ∀ z ∈ openStrip, R ≤ z.1 → StripEquationAt A v z)
    (hL₀ : ∀ z ∈ closedStrip, R ≤ z.1 → z.2 = 0 → v z ∈ range j₀)
    (hL₁ : ∀ z ∈ closedStrip, R ≤ z.1 → z.2 = 1 → v z ∈ range j₁)
    (hInt : IntegrableOn (stripRawDensity A v) (Ici R ×ˢ Icc (0 : ℝ) 1)) :
    ∃ p ∈ range j₀ ∩ range j₁,
      TendstoUniformlyOn (fun s t ↦ v (s, t)) (fun _ ↦ p) atTop (Icc (0 : ℝ) 1) := by
  have hpos : 0 ≤ᵐ[volume.restrict (Ici R ×ˢ Icc (0 : ℝ) 1)] stripRawDensity A v := by
    rw [EventuallyLE, ae_restrict_iff' (measurableSet_Ici.prod measurableSet_Icc)]
    filter_upwards [closedStrip_ae_le_openStrip (S := Ici R ×ˢ Icc (0 : ℝ) 1)
      (fun z hz ↦ hz.2)] with z hz hzW
    exact stripRawDensity_nonneg_of_zeroH hA (hEq z (hz hzW) hzW.1)
  have hE3 : Tendsto (fun s ↦ ∫ z in Icc (s - 1) (s + 2) ×ˢ Icc (0 : ℝ) 1, stripRawDensity A v z)
      atTop (𝓝 0) := by
    simpa only [← sub_eq_add_neg] using tendsto_windowEnergy_atTop hInt hpos (-1) 2
  have hTl : ∀ᶠ s in atTop, Icc (s - 2) (s + 2) ⊆ Ici R := by
    filter_upwards [eventually_ge_atTop (R + 2)] with s hs x hx
    exact show R ≤ x by linarith [hx.1]
  have hw := eventually_sliceWidth_of_zeroH hω hι hιe hA hj₀ hj₁ hclosed₀ hclosed₁ hKc hv hvK
    (T := Ici R) (fun z hz hzT ↦ hEq z hz hzT) (fun z hz hzT ↦ hL₀ z hz hzT)
    (fun z hz hzT ↦ hL₁ z hz hzT) hInt hTl hE3
  let u : R2 → M := fun z ↦ v (max z.1 R, z.2)
  have hmem (s t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ((max s R, t) : R2) ∈ closedStrip := ht
  have hline : Continuous (fun s : ℝ ↦ u (s, 0)) :=
    hv.continuousOn.comp_continuous ((continuous_id.max continuous_const).prodMk continuous_const)
      (fun s ↦ hmem s 0 ⟨le_rfl, zero_le_one⟩)
  have hu₀ (s : ℝ) : u (s, 0) ∈ range j₀ ∩ Kc :=
    ⟨hL₀ _ (hmem s 0 ⟨le_rfl, zero_le_one⟩) (le_max_right _ _) rfl,
      hvK (hmem s 0 ⟨le_rfl, zero_le_one⟩)⟩
  have hu₁ (s : ℝ) : u (s, 1) ∈ range j₁ :=
    hL₁ _ (hmem s 1 ⟨zero_le_one, le_rfl⟩) (le_max_right _ _) rfl
  have hwidth : ∀ ε > 0, ∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (u (s, t)) (u (s, 0)) < ε := by
    intro ε hε
    filter_upwards [hw ε hε, eventually_ge_atTop R] with s hs hsR t ht
    simpa only [u, max_eq_left hsR] using hs t ht
  obtain ⟨p, hp, hconv⟩ := exists_strip_tendstoUniformlyOn_atTop_of_sliceWidth
    (hKc.inter_left hclosed₀) hclosed₁ (hdisc.mono (fun x hx ↦ ⟨hx.1.1, hx.2⟩)) hline hu₀ hu₁
    hwidth
  refine ⟨p, ⟨hp.1.1, hp.2⟩, hconv.congr ?_⟩
  filter_upwards [eventually_ge_atTop R] with s hsR t _
  simp only [u, max_eq_left hsR]

/-- **Endpoint existence at `-∞`, zero Hamiltonian, noncompact target.** -/
theorem exists_tendsto_atBot_of_zeroH (hω : form.IsNondegenerate)
    {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) ∞ ι) (hιe : IsEmbedding ι)
    {A : StripData form} (hA : ∀ t x, A.hamiltonian (t, x) = 0)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.IsLagrangianEmbedding I₀ j₀) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    (hdisc : IsDiscrete (range j₀ ∩ range j₁))
    {Kc : Set M} (hKc : IsCompact Kc)
    {v : R2 → M} (hv : ContMDiffOn IR I ∞ v closedStrip) (hvK : MapsTo v closedStrip Kc) {R : ℝ}
    (hEq : ∀ z ∈ openStrip, z.1 ≤ -R → StripEquationAt A v z)
    (hL₀ : ∀ z ∈ closedStrip, z.1 ≤ -R → z.2 = 0 → v z ∈ range j₀)
    (hL₁ : ∀ z ∈ closedStrip, z.1 ≤ -R → z.2 = 1 → v z ∈ range j₁)
    (hInt : IntegrableOn (stripRawDensity A v) (Iic (-R) ×ˢ Icc (0 : ℝ) 1)) :
    ∃ p ∈ range j₀ ∩ range j₁,
      TendstoUniformlyOn (fun s t ↦ v (s, t)) (fun _ ↦ p) atBot (Icc (0 : ℝ) 1) := by
  have hpos : 0 ≤ᵐ[volume.restrict (Iic (-R) ×ˢ Icc (0 : ℝ) 1)] stripRawDensity A v := by
    rw [EventuallyLE, ae_restrict_iff' (measurableSet_Iic.prod measurableSet_Icc)]
    filter_upwards [closedStrip_ae_le_openStrip (S := Iic (-R) ×ˢ Icc (0 : ℝ) 1)
      (fun z hz ↦ hz.2)] with z hz hzW
    exact stripRawDensity_nonneg_of_zeroH hA (hEq z (hz hzW) hzW.1)
  have hE3 : Tendsto (fun s ↦ ∫ z in Icc (s - 1) (s + 2) ×ˢ Icc (0 : ℝ) 1, stripRawDensity A v z)
      atBot (𝓝 0) := by
    simpa only [← sub_eq_add_neg] using tendsto_windowEnergy_atBot hInt hpos (-1) 2
  have hTl : ∀ᶠ s in atBot, Icc (s - 2) (s + 2) ⊆ Iic (-R) := by
    filter_upwards [eventually_le_atBot (-R - 2)] with s hs x hx
    exact show x ≤ -R by linarith [hx.2]
  have hw := eventually_sliceWidth_of_zeroH hω hι hιe hA hj₀ hj₁ hclosed₀ hclosed₁ hKc hv hvK
    (T := Iic (-R)) (fun z hz hzT ↦ hEq z hz hzT) (fun z hz hzT ↦ hL₀ z hz hzT)
    (fun z hz hzT ↦ hL₁ z hz hzT) hInt hTl hE3
  let u : R2 → M := fun z ↦ v (min z.1 (-R), z.2)
  have hmem (s t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ((min s (-R), t) : R2) ∈ closedStrip := ht
  have hline : Continuous (fun s : ℝ ↦ u (s, 0)) :=
    hv.continuousOn.comp_continuous ((continuous_id.min continuous_const).prodMk continuous_const)
      (fun s ↦ hmem s 0 ⟨le_rfl, zero_le_one⟩)
  have hu₀ (s : ℝ) : u (s, 0) ∈ range j₀ ∩ Kc :=
    ⟨hL₀ _ (hmem s 0 ⟨le_rfl, zero_le_one⟩) (min_le_right _ _) rfl,
      hvK (hmem s 0 ⟨le_rfl, zero_le_one⟩)⟩
  have hu₁ (s : ℝ) : u (s, 1) ∈ range j₁ :=
    hL₁ _ (hmem s 1 ⟨zero_le_one, le_rfl⟩) (min_le_right _ _) rfl
  have hwidth : ∀ ε > 0, ∀ᶠ s : ℝ in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (u (s, t)) (u (s, 0)) < ε := by
    intro ε hε
    filter_upwards [hw ε hε, eventually_le_atBot (-R)] with s hs hsR t ht
    simpa only [u, min_eq_left hsR] using hs t ht
  obtain ⟨p, hp, hconv⟩ := exists_strip_tendstoUniformlyOn_atBot_of_sliceWidth
    (hKc.inter_left hclosed₀) hclosed₁ (hdisc.mono (fun x hx ↦ ⟨hx.1.1, hx.2⟩)) hline hu₀ hu₁
    hwidth
  refine ⟨p, ⟨hp.1.1, hp.2⟩, hconv.congr ?_⟩
  filter_upwards [eventually_le_atBot (-R)] with s hsR t _
  simp only [u, min_eq_left hsR]

end JainFirst.Unconditional.ContinuationChordEnds
