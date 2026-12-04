module

public import JainFirst.StripBubble4Plane
import all JainFirst.StripBubble3NativePlane
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StableExtraction3PlaneRescaling
import all Mathlib.Analysis.Complex.Basic

/-!
# Native planes at infinite rescaled boundary distance

The attaching point may lie on a closed strip edge. Infinite distances to both
edges, measured in the shrinking scale, give expanding full-plane solution
windows. The source-dependent C¹ extraction theorem applies on those windows.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.StripCompactness

theorem nativeC0_eventually_mapsTo_open_strip_of_distances
    {c : ℕ → ℂ} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop) (r : ℝ) :
    ∀ᶠ n in atTop, MapsTo (fun z ↦ c n + ε n • z) (closedBall 0 r)
      {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} := by
  filter_upwards [hb.eventually_gt_atTop r, ht.eventually_gt_atTop r] with n hn hn' z hz
  have hlo := (lt_div_iff₀ (hε n)).1 hn
  have hhi := (lt_div_iff₀ (hε n)).1 hn'
  have hzi := abs_le.1 ((abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz))
  have hmul := mul_le_mul_of_nonneg_left hzi.1 (hε n).le
  have hmul' := mul_le_mul_of_nonneg_left hzi.2 (hε n).le
  change (c n + ε n • z).im ∈ Ioo (0 : ℝ) 1
  simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  constructor <;> nlinarith

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

/-- Infinite distances to both edges retain a nonconstant normalized plane. -/
theorem exists_nonconstant_native_plane_of_infinite_boundary_distances
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (u : ℕ → Floer.Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} {z₀ : ℂ}
    (hc : Tendsto c atTop (𝓝 z₀))
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hR : Tendsto R atTop atTop)
    (hnorm : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip (c n)‖ = 1)
    (hbound : ∀ᶠ n in atTop, ∀ y ∈ complexStrip,
      dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip y‖ ≤ 2) :
    ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧ (∃ x y, v x ≠ v y) ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ (u (σ n)).complexMap ∘
        StableExtraction.planeRescale (c (σ n)) (ε (σ n))) (e ∘ v) atTop := by
  obtain ⟨σ, v, hσ, hv, hval, hder, hjets⟩ :=
    exists_C1_native_plane_of_infinite_boundary_distances he he' u hH hc hb ht hε hε₀ hR hbound
  have hf (n : ℕ) : ContDiffOn ℝ ∞ (e ∘ (u n).complexMap) complexStrip :=
    contMDiffOn_iff_contDiffOn.1 (he'.contMDiff.comp_contMDiffOn (u n).complexMap_smooth)
  let g (n : ℕ) := StableExtraction.planeRescale (c n) (ε n)
  let w (n : ℕ) := (u n).complexMap ∘ g n
  have hm : ∀ᶠ n in atTop, MapsTo (g n) (ball 0 1) complexStrip :=
    (nativeC0_eventually_mapsTo_open_strip_of_distances hε hb ht 1).mono
      fun _ hn z hz ↦ Ioo_subset_Icc_self (hn (ball_subset_closedBall hz))
  have hn : ∀ᶠ n in atTop, ‖fderiv ℝ (e ∘ w n) 0‖ = 1 := by
    filter_upwards [hnorm, hm] with n hn hmn
    have hd := StableExtraction.norm_fderivWithin_comp_complex
      (isOpen_ball.uniqueDiffOn (0 : ℂ) (mem_ball_self one_pos)) hmn
      (StableExtraction.hasDerivAt_planeRescale (c n) (ε n) 0).differentiableAt
      ((hf n).differentiableOn (by simp) _ (hmn (mem_ball_self one_pos)))
    rw [fderivWithin_of_mem_nhds (ball_mem_nhds _ one_pos),
      (StableExtraction.hasDerivAt_planeRescale (c n) (ε n) 0).deriv,
      norm_real, Real.norm_eq_abs, abs_of_pos (hε n)] at hd
    change ‖fderiv ℝ ((e ∘ (u n).complexMap) ∘ g n) 0‖ = 1
    rw [hd]
    simpa only [g, StableExtraction.planeRescale, smul_zero, add_zero, mul_comm] using hn
  have hu₀ : ∀ᶠ n in atTop, MDifferentiableAt 𝓘(ℝ, ℂ) I (w (σ n)) 0 := by
    filter_upwards [hσ.tendsto_atTop.eventually hm] with n hn
    have hg : ContDiff ℝ ∞ (g (σ n)) := by
      change ContDiff ℝ ∞ (fun z : ℂ ↦ c (σ n) + ε (σ n) • z)
      fun_prop
    exact (((u (σ n)).complexMap_smooth.comp hg.contMDiff.contMDiffOn hn).contMDiffAt
      (ball_mem_nhds _ one_pos)).mdifferentiableAt (by simp)
  have hvval : Tendsto (fun n ↦ w (σ n) 0) atTop (𝓝 (v 0)) :=
    he.isInducing.tendsto_nhds_iff.2
      ((tendstoLocallyUniformlyOn_univ.2 hval).tendsto_at (mem_univ 0))
  have heder := tendsto_comp_fderiv_of_chart_derivatives he'.contMDiff hu₀
    (hv.mdifferentiable (by simp) 0) hvval
    ((HigherConvergence.tendstoLocallyUniformlyOn_fderiv_of_first_jets
      (hjets (v 0) 1)).tendsto_at (mem_extChartAt_source (v 0)))
  have hnorm : ‖fderiv ℝ (e ∘ v) 0‖ = 1 := tendsto_nhds_unique heder.norm
    (tendsto_const_nhds.congr' ((hσ.tendsto_atTop.eventually hn).mono fun _ h ↦ h.symm))
  have hnc : ∃ x y, v x ≠ v y := by
    by_contra! hconst
    have heq : e ∘ v = fun _ ↦ e (v 0) := funext fun x ↦ congrArg e (hconst x 0)
    rw [heq, fderiv_const_apply, norm_zero] at hnorm
    exact zero_ne_one hnorm
  exact ⟨σ, v, hσ, hnc, hval⟩

end JainFirst.StripCompactness
