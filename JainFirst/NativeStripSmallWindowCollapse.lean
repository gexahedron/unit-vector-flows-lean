module

public import JainFirst.HomogeneousStripConcentration
public import JainFirst.HomogeneousStripLimitMass
public import JainFirst.HomogeneousStripLimitEquation
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StableExtraction3Source
import all TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Collapse on actual translated windows of vanishing native area

Finite concentration rules out any singular point strictly inside the
window. The smooth limit has zero area there. Positivity and the exact
equation force both differentials to vanish. The resulting single
constant extends up to both edges by continuity.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Iℂ" => 𝓘(ℝ, ℂ)

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  {input output : HamiltonianChord D L₀ L₁}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem nativeWindow_setIntegral_mono (u : Strip D input output)
    {A B : Set ℂ} (hAB : A ⊆ B) :
    (∫ z in A, u.complexDensity z) ≤ ∫ z in B, u.complexDensity z :=
  setIntegral_mono_set u.integrable_complexDensity.integrableOn
    (Eventually.of_forall u.complexDensity_nonneg) (Eventually.of_forall hAB)

/-- If the original mass on a fixed window tends to zero, a subsequence
converges locally uniformly there to a single constant, including both
portions on the actual boundary branes. -/
theorem exists_nativeStrip_smallWindow_collapse
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (u : ℕ → Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {A R : ℝ} (hA : ∀ n, (u n).energy ≤ A) (hR : 0 < R)
    (hmass : Tendsto (fun n ↦ ∫ z in (complexStrip ∩ closedBall 0 R),
      (u n).complexDensity z) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (q : M), StrictMono σ ∧
      TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) (fun _ ↦ q) atTop
        (complexStrip ∩ ball 0 R) := by
  let V := complexStrip ∩ ball 0 R
  let U : Set ℂ := {z | z.im ∈ Ioo (0 : ℝ) 1}
  let Ω := U ∩ ball 0 R
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
  have hΩ : IsOpen Ω := hU.inter isOpen_ball
  have hUS₀ : U ⊆ complexStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hΩV : Ω ⊆ V := fun _ z ↦ ⟨Ioo_subset_Icc_self z.1, z.2⟩
  obtain ⟨δ, hδ, hsub⟩ := exists_homogeneousStrip_concentration_subseq hω he he' hj₀ hj₁
    hL₀ hL₁ hH
  obtain ⟨σ, Z, v, hσ, _, _, hZmass, hv, hval, _, _, hgrad⟩ := hsub u hA
  have hmass' := hmass.comp hσ.tendsto_atTop
  have hV : V ⊆ complexStrip \ (Z : Set ℂ) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    intro hzZ
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_ball z hz.2
    have hK : ball z r ∩ complexStrip ⊆ complexStrip ∩ closedBall 0 R :=
      fun _ hw ↦ ⟨hw.2, ball_subset_closedBall (hball hw.1)⟩
    obtain ⟨n, hn, hn'⟩ := ((hZmass z hzZ r hr).and (hmass'.eventually (gt_mem_nhds hδ))).exists
    exact (not_lt_of_ge (hn.trans (nativeWindow_setIntegral_mono (u (σ n)) hK))) hn'
  have hvalΩ := hval.mono (hΩV.trans hV)
  have hb (K : Set ℂ) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
      ∃ C, ∀ n, ∀ z ∈ K, ‖fderiv ℝ (e ∘ (u (σ n)).complexMap) z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hgrad K hK (hKΩ.trans (hΩV.trans hV))
    refine ⟨C, fun n z hz ↦ ?_⟩
    simpa only [fderivWithin_of_mem_nhds (mem_of_superset (hU.mem_nhds (hKΩ hz).1)
      hUS₀)] using hC n z hz
  obtain ⟨hs, hjets⟩ := higher_convergence_native_interior_timeDependent he.isEmbedding he'
    (u ∘ σ) hH hΩ (fun _ hz ↦ hz.1) (hv.mono (hΩV.trans hV)) hvalΩ hb
  let a := boundaryAreaDensity form v univ
  have hm := homogeneousStrip_limit_local_mass (u ∘ σ) hH hΩ (fun _ hz ↦ hz.1)
    hs hvalΩ (fun p ↦ hjets p 1)
  have hsmall (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∫ z in Ω, (u (σ n)).complexDensity z ≤ ε := by
    have hK : Ω ⊆ complexStrip ∩ closedBall 0 R :=
      fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1, ball_subset_closedBall hz.2⟩
    exact (hmass'.eventually (gt_mem_nhds hε)).mono fun n hn ↦
      (nativeWindow_setIntegral_mono (u (σ n)) hK).trans hn.le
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
    have hCR := homogeneousStrip_limit_equation (u ∘ σ) hH hΩ (fun _ hw ↦ hw.1)
      hs hvalΩ (fun p ↦ hjets p 1) hz
    change d Complex.I = D.complexStructure.freezeSmooth z.im (v z) (d (1 : ℂ)) at hCR
    have h1 : d (1 : ℂ) = 0 := by
      by_contra hneq
      have hδ' := D.tame z.im (v z) (d (1 : ℂ)) hneq
      have heq : a z = 0 := hzeroOn hz
      simp only [a, boundaryAreaDensity, mfderivWithin_univ] at heq
      change form.eval₂ (v z) (d (1 : ℂ)) (d Complex.I) = 0 at heq
      have hCR' := hCR
      change d Complex.I = (D.complexStructure.freezeSmooth z.im).toEndomorphism
        (v z) (d (1 : ℂ)) at hCR'
      rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
        ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply] at hCR'
      rw [hCR'] at heq
      exact hδ'.ne' heq
    have hI : d Complex.I = 0 := by
      rw [hCR, h1]
      exact map_zero ((D.complexStructure.freezeSmooth z.im).toEndomorphism (v z))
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
  exact ⟨σ, v q₀, hσ, (hval.mono hV).congr_right hEqV⟩

end JainFirst.Floer
