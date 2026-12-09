module

public import JainFirst.HomogeneousStripLimitMass
public import JainFirst.HomogeneousStripLimitEquation
public import JainFirst.Unconditional.CrossBlock.Compactness.DensityBound
public import JainFirst.Unconditional.CrossBlock.Compactness.Concentration
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StableExtraction3Source
import all TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Confined compact-window mass convergence and small-window collapse

Package P5b (second file) of the confined compactness plan
(`research/agents/cross_block_bubbles/compactness/PLAN.md`). Copies of

* `tendsto_nativeCompactMass_of_homogeneous_jets` (`JainFirst/HomogeneousStripCompactMass.lean:38`),
* `exists_nativeStrip_smallWindow_collapse` (`JainFirst/NativeStripSmallWindowCollapse.lean:60`)

for zero-Hamiltonian strips with values in a compact set `K` of a target which need not be compact, with closed
labels whose carriers need not be compact.

Changes against the base proofs:

* the domination of the native density by the squared embedded gradient is the confined density bound (package P4),
  whose constant is uniform over strips with values in `K`;
* the collapse uses the confined concentration subsequence (`Concentration.lean`), whose limit takes values in `K`;
  the constant of the collapse is a value of that limit, hence lies in `K`.

The base window `K` of the compact-mass statement is called `K'` here, `K` being the compact target region.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

open JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Iℂ" => 𝓘(ℝ, ℂ)

section CompactMass

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {P : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord P L₀ L₁}

/-- **Confined compact-window mass convergence.** Copy of `tendsto_nativeCompactMass_of_homogeneous_jets` for
strips with values in a compact set `K` of a target which need not be compact: the local masses on each compact
window `K'` away from concentration tend to the actual area of the smooth part of the limit on that window. -/
theorem tendsto_nativeCompactMass_of_homogeneous_jets_confined
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K)
    (u : ℕ → Floer.Strip P input output) (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (huK : ∀ n, range (u n).map ⊆ K)
    (Z : Finset ℂ) {v : ℂ → M}
    (hv : ContMDiffOn Iℂ I ∞ v ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop
      ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z))
    (hjets : ∀ p : M, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ 1 (extChartAt I p ∘ (u n).complexMap))
      (iteratedFDeriv ℝ 1 (extChartAt I p ∘ v)) atTop
        (({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z) ∩ v ⁻¹' (extChartAt I p).source))
    {K' : Set ℂ} (hK' : IsCompact K') (hKS : K' ⊆ complexStrip \ ↑Z)
    (hgrad : ∃ B, ∀ n, ∀ z ∈ K',
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ ≤ B) :
    Tendsto (fun n ↦ ∫ z in K', (u n).complexDensity z) atTop
      (𝓝 (∫ z in K' ∩ ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z),
        boundaryAreaDensity form v univ z)) := by
  let Ω := {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ (Z : Set ℂ)
  let f := boundaryAreaDensity form v univ
  have hΩ : IsOpen Ω := (isOpen_Ioo.preimage continuous_im).sdiff Z.finite_toSet.isClosed
  have hpt := (Floer.homogeneousStrip_limit_local_mass u hH hΩ (fun _ hz ↦ hz.1) hv hval
    hjets).1
  have ht : ∀ z ∈ K', Tendsto (fun n ↦ (u n).complexDensity z) atTop (𝓝 (Ω.indicator f z)) := by
    intro z hz
    by_cases h : z.im ∈ Ioo (0 : ℝ) 1
    · have hzΩ : z ∈ Ω := ⟨h, (hKS hz).2⟩
      rw [indicator_of_mem hzΩ]
      exact hpt z hzΩ
    · have hzΩ : z ∉ Ω := fun hh ↦ h hh.1
      have hpre : z ∉ Complex.equivRealProdCLM ⁻¹' Floer.openStrip := h
      rw [indicator_of_notMem hzΩ]
      simpa only [Floer.Strip.complexDensity, indicator_of_notMem hpre] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  obtain ⟨C, hC, hdom⟩ := exists_nativeComplexDensity_le_gradient_sq_confined he he' hH hK
    (input := input) (output := output)
  obtain ⟨B, hB⟩ := hgrad
  let bound := C * (max B 0) ^ 2
  have hbound (n : ℕ) : ∀ᵐ z ∂volume.restrict K', ‖(u n).complexDensity z‖ ≤ bound :=
    ae_restrict_of_forall_mem hK'.measurableSet fun z hz ↦ by
      rw [Real.norm_of_nonneg ((u n).complexDensity_nonneg z)]
      apply (hdom (u n) (huK n) z).trans
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact pow_le_pow_left₀ (norm_nonneg _) ((hB n z hz).trans (le_max_left _ _)) 2
  have hg := tendsto_integral_filter_of_dominated_convergence (fun _ : ℂ ↦ bound)
    (Eventually.of_forall fun n ↦ (u n).integrable_complexDensity.aestronglyMeasurable.mono_measure
      Measure.restrict_le_self)
    (Eventually.of_forall hbound) (integrableOn_const hK'.measure_lt_top.ne)
    (ae_restrict_of_forall_mem hK'.measurableSet ht)
  rw [integral_indicator hΩ.measurableSet, Measure.restrict_restrict hΩ.measurableSet,
    inter_comm Ω K'] at hg
  exact hg

end CompactMass

section Collapse

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {P : Floer.StripData form} {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {input output : Floer.HamiltonianChord P L₀ L₁}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem nativeWindow_setIntegral_mono_confined (u : Floer.Strip P input output)
    {A B : Set ℂ} (hAB : A ⊆ B) :
    (∫ z in A, u.complexDensity z) ≤ ∫ z in B, u.complexDensity z :=
  setIntegral_mono_set u.integrable_complexDensity.integrableOn
    (Eventually.of_forall u.complexDensity_nonneg) (Eventually.of_forall hAB)

/-- **Confined small-window collapse.** Copy of `exists_nativeStrip_smallWindow_collapse` for strips with values in
a compact set `K` of a target which need not be compact, with closed labels: if the original mass on a fixed window
tends to zero, a subsequence converges locally uniformly there to a single constant, including both portions on the
boundary labels, and that constant lies in `K`. -/
theorem exists_nativeStrip_smallWindow_collapse_confined
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁) (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    {K : Set M} (hK : IsCompact K)
    (u : ℕ → Floer.Strip P input output) (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (huK : ∀ n, range (u n).map ⊆ K)
    {A R : ℝ} (hA : ∀ n, (u n).energy ≤ A) (hR : 0 < R)
    (hmass : Tendsto (fun n ↦ ∫ z in (complexStrip ∩ closedBall 0 R),
      (u n).complexDensity z) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (q : M), StrictMono σ ∧
      TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) (fun _ ↦ q) atTop
        (complexStrip ∩ ball 0 R) ∧ q ∈ K := by
  let V := complexStrip ∩ ball 0 R
  let U : Set ℂ := {z | z.im ∈ Ioo (0 : ℝ) 1}
  let Ω := U ∩ ball 0 R
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
  have hΩ : IsOpen Ω := hU.inter isOpen_ball
  have hUS₀ : U ⊆ complexStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hΩV : Ω ⊆ V := fun _ z ↦ ⟨Ioo_subset_Icc_self z.1, z.2⟩
  obtain ⟨δ, hδ, hsub⟩ := exists_homogeneousStrip_concentration_subseq_confined hω he he' hj₀ hj₁
    hL₀ hL₁ hC₀ hC₁ hH hK
  obtain ⟨σ, Z, v, hσ, _, _, hZmass, hv, hval, _, _, hgrad, hvK⟩ := hsub u hA huK
  have hmass' := hmass.comp hσ.tendsto_atTop
  have hV : V ⊆ complexStrip \ (Z : Set ℂ) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    intro hzZ
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_ball z hz.2
    have hK' : ball z r ∩ complexStrip ⊆ complexStrip ∩ closedBall 0 R :=
      fun _ hw ↦ ⟨hw.2, ball_subset_closedBall (hball hw.1)⟩
    obtain ⟨n, hn, hn'⟩ := ((hZmass z hzZ r hr).and (hmass'.eventually (gt_mem_nhds hδ))).exists
    exact (not_lt_of_ge (hn.trans (nativeWindow_setIntegral_mono_confined (u (σ n)) hK'))) hn'
  have hvalΩ := hval.mono (hΩV.trans hV)
  have hb (K' : Set ℂ) (hK' : IsCompact K') (hKΩ : K' ⊆ Ω) :
      ∃ C, ∀ n, ∀ z ∈ K', ‖fderiv ℝ (e ∘ (u (σ n)).complexMap) z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hgrad K' hK' (hKΩ.trans (hΩV.trans hV))
    refine ⟨C, fun n z hz ↦ ?_⟩
    simpa only [fderivWithin_of_mem_nhds (mem_of_superset (hU.mem_nhds (hKΩ hz).1)
      hUS₀)] using hC n z hz
  obtain ⟨hs, hjets⟩ := Floer.higher_convergence_native_interior_timeDependent he.isEmbedding he'
    (u ∘ σ) hH hΩ (fun _ hz ↦ hz.1) (hv.mono (hΩV.trans hV)) hvalΩ hb
  let a := boundaryAreaDensity form v univ
  have hm := Floer.homogeneousStrip_limit_local_mass (u ∘ σ) hH hΩ (fun _ hz ↦ hz.1)
    hs hvalΩ (fun p ↦ hjets p 1)
  have hsmall (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∫ z in Ω, (u (σ n)).complexDensity z ≤ ε := by
    have hK' : Ω ⊆ complexStrip ∩ closedBall 0 R :=
      fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1, ball_subset_closedBall hz.2⟩
    exact (hmass'.eventually (gt_mem_nhds hε)).mono fun n hn ↦
      (nativeWindow_setIntegral_mono_confined (u (σ n)) hK').trans hn.le
  have ha : IntegrableOn a Ω := (hm.2 hΩ.measurableSet Subset.rfl (hsmall 1 one_pos)).1
  have hnonneg : ∀ z ∈ Ω, 0 ≤ a z := fun z hz ↦ ge_of_tendsto (hm.1 z hz)
    (Eventually.of_forall fun n ↦ (u (σ n)).complexDensity_nonneg z)
  have hnonneg' : 0 ≤ᵐ[volume.restrict Ω] a :=
    ae_restrict_of_forall_mem hΩ.measurableSet hnonneg
  have hzero : (∫ z in Ω, a z) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hnonneg')
    apply le_of_forall_pos_le_add
    intro ε hε
    simpa only [zero_add] using (hm.2 hΩ.measurableSet Subset.rfl (hsmall ε hε)).2
  have hcont : ContinuousOn a Ω :=
    (StableExtraction.continuousOn_boundaryAreaDensity form hΩ.uniqueDiffOn
      (hs.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))).congr fun z hz ↦ by
        simp only [a, boundaryAreaDensity, mfderivWithin_of_mem_nhds (hΩ.mem_nhds hz),
          mfderivWithin_univ]
  have hzeroOn := Measure.eqOn_open_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg_ae hnonneg' ha).1 hzero) hΩ hcont
      (continuous_const (y := (0 : ℝ))).continuousOn
  have hfd (z : ℂ) (hz : z ∈ Ω) : fderiv ℝ (e ∘ v) z = 0 := by
    let d := mfderiv Iℂ I v z
    have hCR := Floer.homogeneousStrip_limit_equation (u ∘ σ) hH hΩ (fun _ hw ↦ hw.1)
      hs hvalΩ (fun p ↦ hjets p 1) hz
    change d Complex.I = P.complexStructure.freezeSmooth z.im (v z) (d (1 : ℂ)) at hCR
    have h1 : d (1 : ℂ) = 0 := by
      by_contra hneq
      have hδ' := P.tame z.im (v z) (d (1 : ℂ)) hneq
      have heq : a z = 0 := hzeroOn hz
      simp only [a, boundaryAreaDensity, mfderivWithin_univ] at heq
      change form.eval₂ (v z) (d (1 : ℂ)) (d Complex.I) = 0 at heq
      have hCR' := hCR
      change d Complex.I = (P.complexStructure.freezeSmooth z.im).toEndomorphism
        (v z) (d (1 : ℂ)) at hCR'
      rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
        ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply] at hCR'
      rw [hCR'] at heq
      exact hδ'.ne' heq
    have hI : d Complex.I = 0 := by
      rw [hCR, h1]
      exact map_zero ((P.complexStructure.freezeSmooth z.im).toEndomorphism (v z))
    have hd : d = 0 := by
      ext w
      have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
        simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im w).symm
      calc
        d w = d (w.re • (1 : ℂ) + w.im • Complex.I) := congrArg d hw
        _ = 0 := by rw [map_add, map_smul, map_smul, h1, hI, smul_zero, smul_zero, add_zero]
    have hDv := (hs.contMDiffAt (hΩ.mem_nhds hz)).mdifferentiableAt (by simp)
    ext w
    rw [← mvfderiv_eq_fderiv_apply, mvfderiv_comp_apply z
        (he'.contMDiff.mdifferentiable (by simp) _) hDv]
    change mvfderiv I e (v z) (d w) = 0
    rw [hd, zero_apply, map_zero]
  let q₀ := (min 1 R / 2 : ℝ) • Complex.I
  have hqim : q₀.im = min 1 R / 2 := by simp [q₀]
  have hqnorm : ‖q₀‖ = min 1 R / 2 := by
    dsimp only [q₀]
    rw [norm_smul, Complex.norm_I, mul_one, Real.norm_of_nonneg]
    positivity
  have hq₀ : q₀ ∈ Ω := by
    change q₀.im ∈ Ioo (0 : ℝ) 1 ∧ q₀ ∈ ball 0 R
    rw [hqim, mem_ball_zero_iff, hqnorm]
    have hh := half_lt_self (lt_min one_pos hR)
    exact ⟨⟨half_pos (lt_min one_pos hR), hh.trans_le (min_le_left _ _)⟩,
      hh.trans_le (min_le_right _ _)⟩
  have hConv : Convex ℝ Ω :=
    ((convex_halfSpace_im_gt (0 : ℝ)).inter (convex_halfSpace_im_lt (1 : ℝ))).inter
      (convex_ball _ _)
  have hdif (z : ℂ) (hz : z ∈ Ω) : DifferentiableAt ℝ (e ∘ v) z :=
    (((he'.contMDiff.comp_contMDiffOn hs).contDiffOn).contDiffAt
      (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have heq : EqOn v (fun _ ↦ v q₀) Ω := by
    intro z hz
    apply he.injective
    have h := hConv.norm_image_sub_le_of_norm_fderiv_le hdif
      (C := 0) (fun w hw ↦ by rw [hfd w hw, norm_zero]) hq₀ hz
    simpa only [Function.comp_apply, zero_mul, norm_le_zero_iff, sub_eq_zero] using h
  have hUS : closure U = complexStrip := by
    rw [show U = Complex.im ⁻¹' Ioo (0 : ℝ) 1 from rfl,
      Complex.closure_preimage_im, closure_Ioo zero_ne_one]
    rfl
  have hclosure : V ⊆ closure Ω := by
    rw [show V = closure U ∩ ball 0 R from hUS.symm ▸ rfl]
    exact isOpen_ball.closure_inter
  have hEqV := heq.of_subset_closure (hv.mono hV) continuous_const.continuousOn hΩV hclosure
  exact ⟨σ, v q₀, hσ, (hval.mono hV).congr_right hEqV, hvK q₀ (hV (hΩV hq₀))⟩

end Collapse

end JainFirst.Unconditional.CrossBlock.Confined
