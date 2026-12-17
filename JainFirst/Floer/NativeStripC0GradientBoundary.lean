module

public import JainFirst.StripBubble4HalfPlane
public import JainFirst.StripBubble4Area
public import JainFirst.StripBubbleFreezing
public import JainFirst.StableExtraction2Disc
import all JainFirst.StripCompactnessRescaling
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all Mathlib.Analysis.Complex.Basic

import TauCeti.Analysis.Calculus.TangentCone.Basic

import all JainFirst.LagrangianBoundaryEnergy

import all JainFirst.StripBubble3Boundary

/-!
# Nonconstant boundary limits from normalized derivatives

Only the local rescaling equation and derivative normalization are used.
No energy budget or disc compactification is needed to retain a nonconstant
half-plane limit; this is the local input for C0-to-gradient compactness.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

/-- Normalized shrinking boundary dilations have a nonconstant local limit.
No global energy estimate is used. -/
theorem exists_nonconstant_native_halfPlane_of_normalized_derivatives
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j : N → M}
    (hL : hω.2.IsLagrangianEmbedding I' j) (upper : Bool)
    (hlabel : (if upper then L₁ else L₀) = range j)
    {J₀ : SmoothAlmostComplexStructure I M}
    (hfixed : D.complexStructure.freezeSmooth (if upper then 1 else 0) = J₀)
    (u : ℕ → Floer.Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {s ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hbound : ∀ m : ℕ, ∃ C, ∀ᶠ n in atTop,
      ∀ z ∈ boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 2),
        ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip
          (boundaryAffine upper (s n) (ε n) z)‖ ≤ C)
    {p : ℕ → ℂ} {p₀ : ℂ} (hp : ∀ n, p n ∈ boundaryHalfPlane)
    (hp₀ : p₀ ∈ boundaryHalfPlane) (hplim : Tendsto p atTop (𝓝 p₀))
    (hnorm : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip
        (boundaryAffine upper (s n) (ε n) (p n))‖ = 1)
    : ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧
      (∃ x ∈ boundaryHalfPlane, ∃ y ∈ boundaryHalfPlane, v x ≠ v y) ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ e ∘ (u (σ n)).complexMap ∘ boundaryAffine upper (s (σ n)) (ε (σ n)))
        (e ∘ v) atTop boundaryHalfPlane := by
  let g (n : ℕ) := boundaryAffine upper (s n) (ε n)
  let w (n : ℕ) := (u n).complexMap ∘ g n
  let J (n : ℕ) (z : ℂ) := D.complexStructure.freezeSmooth (g n z).im
  have hJ₀ : form.Tames J₀ := by
    rw [← hfixed, SmoothTwoForm.tames_iff]
    intro x v hv
    change 0 < form.eval₂ x v ((D.complexStructure.freezeSmooth
      (if upper then 1 else 0)).toEndomorphism x v)
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    exact D.tame _ x v hv
  have hg (n : ℕ) : ContDiff ℝ ∞ (g n) := by
    cases upper
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (s n : ℂ) + (ε n : ℂ) * z)
      fun_prop
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (s n : ℂ) + Complex.I - (ε n : ℂ) * z)
      fun_prop
  have hAs (n : ℕ) (q : M) : ContDiffOn ℝ ∞
      (fun a : ℂ × E ↦ (J n a.1).inChart q a.2)
      (univ ×ˢ (extChartAt I q).target) := by
    have hc : ContDiff ℝ ∞ (fun a : ℂ × E ↦ ((g n a.1).im, a.2)) :=
      (Complex.imCLM.contDiff.comp ((hg n).comp contDiff_fst)).prodMk contDiff_snd
    simpa only [J, ← native_structure_inChart_eq_frozen, Function.comp_def] using
      (contDiffOn_native_structure_inChart D q).comp hc.contDiffOn
        (fun _ (ha : _ ∈ univ ×ˢ (extChartAt I q).target) ↦ ⟨mem_univ _, ha.2⟩)
  have hAc (q : M) (k : ℕ) (a : ℂ × E)
      (ha : a ∈ univ ×ˢ (extChartAt I q).target) :
      TendstoContDiffAt ℝ k (fun n (a : ℂ × E) ↦ (J n a.1).inChart q a.2)
        (fun a : ℂ × E ↦ J₀.inChart q a.2) atTop a := by
    have heps : Tendsto (fun n ↦ if upper then -ε n else ε n) atTop (𝓝 0) := by
      cases upper
      · exact hε₀
      · simpa using hε₀.neg
    have h := tendstoContDiffAt_native_boundary_structure_rescaling D hfixed
      tendsto_const_nhds heps q k a ha.2
    cases upper <;> simpa [J, g, boundaryAffine, mul_im, neg_mul, sub_eq_add_neg,
      ← native_structure_inChart_eq_frozen] using h
  have hreal (n : ℕ) (z : ℂ) (hz : z.im = 0) : J n z = J₀ := by
    have ht : (g n z).im = if upper then 1 else 0 := by
      cases upper <;> simp [g, boundaryAffine, hz]
    simpa only [J, ht] using hfixed
  have htrace (n : ℕ) (z : ℂ) (hz : z.im = 0) : w n z ∈ range j := by
    rw [← hlabel]
    exact (u n).boundaryAffine_boundary upper (s n) (ε n) hz
  have hlocal (m : ℕ) : ∃ C, ∀ᶠ n in atTop,
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (w n)
        (boundaryHalfPlane ∩ ball 0 ((m : ℝ) + 2)) ∧
      ∀ z ∈ boundaryHalfPlane ∩ ball 0 ((m : ℝ) + 2),
        mfderivWithin 𝓘(ℝ, ℂ) I (w n) boundaryHalfPlane z Complex.I =
          J n z (w n z) (mfderivWithin 𝓘(ℝ, ℂ) I (w n) boundaryHalfPlane z (1 : ℂ)) ∧
        ‖fderivWithin ℝ (e ∘ w n) boundaryHalfPlane z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hbound m
    refine ⟨C, ?_⟩
    have hsmall : ∀ᶠ n in atTop, ε n * ((m : ℝ) + 2) ≤ 1 := by
      have ht : Tendsto (fun n ↦ ε n * ((m : ℝ) + 2)) atTop (𝓝 0) := by
        simpa using hε₀.mul_const ((m : ℝ) + 2)
      exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h ↦ h.le
    filter_upwards [hC, hsmall] with n hn hsmall
    let S := boundaryHalfPlane ∩ ball (0 : ℂ) ((m : ℝ) + 2)
    have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball
    have hm : MapsTo (g n) S complexStrip := fun z hz ↦ boundaryAffine_mem_strip
      upper (s n) (hε n).le hsmall ⟨hz.1, ball_subset_closedBall hz.2⟩
    refine ⟨(u n).complexMap_smooth.comp (hg n).contMDiff.contMDiffOn hm, ?_⟩
    intro z hz
    constructor
    · have h := (u n).complexMap_comp_equationWithin hH hz (hS z hz) hm
        (hasDerivAt_boundaryAffine upper (s n) (ε n) z).differentiableAt
      simpa only [mfderivWithin_inter (isOpen_ball.mem_nhds hz.2)] using h
    · have h := (u n).norm_boundaryAffine_derivative
        (he'.contMDiff.of_le (by simp)) upper (s n) (ε n) hz (hS z hz) hm
      rw [fderivWithin_inter (isOpen_ball.mem_nhds hz.2), abs_of_pos (hε n)] at h
      exact h.trans_le (hn z ⟨hz.1, ball_subset_closedBall hz.2⟩)
  obtain ⟨σ, v, hσ, hv, hcr, hvL, hval, hder, -⟩ :=
    exists_smooth_halfPlane_limit_of_exhausting_derivative_bounds he he' hL hJ₀
      hAs hAc hreal htrace hlocal
  have hnorm' : ∀ᶠ n in atTop,
      ‖fderivWithin ℝ (e ∘ w n) boundaryHalfPlane (p n)‖ = 1 := by
    let R := ‖p₀‖ + 1
    have hR : ∀ᶠ n in atTop, ‖p n‖ < R :=
      hplim.norm.eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨m, hm⟩ := exists_nat_gt R
    have hsmall : ∀ᶠ n in atTop, ε n * ((m : ℝ) + 2) ≤ 1 := by
      have ht : Tendsto (fun n ↦ ε n * ((m : ℝ) + 2)) atTop (𝓝 0) := by
        simpa using hε₀.mul_const ((m : ℝ) + 2)
      exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h ↦ h.le
    filter_upwards [hnorm, hsmall, hR] with n hn hs hpR
    let S := boundaryHalfPlane ∩ ball (0 : ℂ) ((m : ℝ) + 2)
    have hpn : p n ∈ S := ⟨hp n, mem_ball_zero_iff.2 (hpR.trans (by linarith))⟩
    have hm : MapsTo (g n) S complexStrip := fun z hz ↦ boundaryAffine_mem_strip
      upper (s n) (hε n).le hs ⟨hz.1, ball_subset_closedBall hz.2⟩
    have h := (u n).norm_boundaryAffine_derivative (he'.contMDiff.of_le (by simp))
      upper (s n) (ε n) hpn (((uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball) _ hpn) hm
    rw [fderivWithin_inter (isOpen_ball.mem_nhds hpn.2), abs_of_pos (hε n)] at h
    exact h.trans hn
  have hev : ContDiffOn ℝ 1 (e ∘ v) boundaryHalfPlane := contMDiffOn_iff_contDiffOn.1
    ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn (hv.of_le (by simp)))
  have hpσ : Tendsto (p ∘ σ) atTop (𝓝[boundaryHalfPlane] p₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hplim.comp hσ.tendsto_atTop,
      Eventually.of_forall fun n ↦ hp (σ n)⟩
  have hd := (HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hp₀ hder
    (hev.continuousOn_fderivWithin (uniqueDiffOn_setOfPred_le_im 0) le_rfl p₀ hp₀)).comp
      (tendsto_id.prodMk hpσ)
  have hnonzero : ‖fderivWithin ℝ (e ∘ v) boundaryHalfPlane p₀‖ = 1 :=
    tendsto_nhds_unique hd.norm (tendsto_const_nhds.congr'
      ((hσ.tendsto_atTop.eventually hnorm').mono fun _ h ↦ h.symm))
  have hnc : ∃ x ∈ boundaryHalfPlane, ∃ y ∈ boundaryHalfPlane, v x ≠ v y := by
    by_contra! hc
    have heq : EqOn (e ∘ v) (fun _ ↦ e (v p₀)) boundaryHalfPlane :=
      fun z hz ↦ congrArg e (hc z hz p₀ hp₀)
    rw [fderivWithin_congr heq (heq hp₀), fderivWithin_const_apply, norm_zero] at hnonzero
    exact zero_ne_one hnonzero
  exact ⟨σ, v, hσ, hnc, hval⟩

end JainFirst.StripCompactness
