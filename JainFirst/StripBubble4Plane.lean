module

public import JainFirst.StripBubble3NativePlane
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

private theorem eventually_mapsTo_open_strip_of_distances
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

/-- Normalized native rescalings with Hofer gradient bounds have an actual C¹
plane limit. The native structure may vary with time. The C¹ map and its
tangent-bundle convergence are constructed, rather than assumed. -/
theorem exists_C1_native_plane_of_infinite_boundary_distances
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (u : ℕ → Floer.Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} {z₀ : ℂ}
    (hc : Tendsto c atTop (𝓝 z₀))
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hR : Tendsto R atTop atTop)
    (hbound : ∀ᶠ n in atTop, ∀ y ∈ complexStrip,
      dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip y‖ ≤ 2) :
    ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧ ContMDiff 𝓘(ℝ, ℂ) I 1 v ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ (u (σ n)).complexMap ∘
        StableExtraction.planeRescale (c (σ n)) (ε (σ n))) (e ∘ v) atTop ∧
      (∀ z a, Tendsto (fun n ↦
        (⟨(u (σ n)).complexMap (c (σ n) + ε (σ n) • z),
          mfderiv 𝓘(ℝ, ℂ) I ((u (σ n)).complexMap ∘
            StableExtraction.planeRescale (c (σ n)) (ε (σ n))) z a⟩ : TangentBundle I M))
        atTop (𝓝 ⟨v z, mfderiv 𝓘(ℝ, ℂ) I v z a⟩)) ∧
      ∀ p k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (extChartAt I p ∘ (u (σ n)).complexMap ∘
          StableExtraction.planeRescale (c (σ n)) (ε (σ n))))
        (iteratedFDeriv ℝ k (extChartAt I p ∘ v)) atTop
        (v ⁻¹' (extChartAt I p).source) := by
  let g (n : ℕ) := StableExtraction.planeRescale (c n) (ε n)
  let w (n : ℕ) := (u n).complexMap ∘ g n
  let J (n : ℕ) (z : ℂ) := D.complexStructure.freezeSmooth (g n z).im
  let J₀ := D.complexStructure.freezeSmooth z₀.im
  have hA (n : ℕ) (p : M) : ContDiffOn ℝ ∞
      (fun q : ℂ × E ↦ (J n q.1).inChart p q.2)
      (univ ×ˢ (extChartAt I p).target) := by
    have hcomp : ContDiff ℝ ∞ (fun q : ℂ × E ↦ ((g n q.1).im, q.2)) := by
      have hg : ContDiff ℝ ∞ (fun q : ℂ × E ↦ g n q.1) := by
        dsimp only [g, StableExtraction.planeRescale]
        fun_prop
      exact (Complex.imCLM.contDiff.comp hg).prodMk contDiff_snd
    have hm : MapsTo (fun q : ℂ × E ↦ ((g n q.1).im, q.2))
        (univ ×ˢ (extChartAt I p).target) (univ ×ˢ (extChartAt I p).target) :=
      fun q hq ↦ ⟨mem_univ _, hq.2⟩
    have h := (contDiffOn_native_structure_inChart D p).comp hcomp.contDiffOn
      hm
    simpa only [J, ← native_structure_inChart_eq_frozen, Function.comp_def] using h
  have hconv (p : M) (k : ℕ) (q : ℂ × E)
      (hq : q ∈ univ ×ˢ (extChartAt I p).target) :
      TendstoContDiffAt ℝ k (fun n (a : ℂ × E) ↦ (J n a.1).inChart p a.2)
        (fun a : ℂ × E ↦ J₀.inChart p a.2) atTop q := by
    have h := tendstoContDiffAt_native_structure_rescaling D
      (continuous_im.tendsto z₀ |>.comp hc) hε₀ p k q hq.2
    simpa only [J, J₀, g, StableExtraction.planeRescale, add_im, real_smul, mul_im,
      ofReal_re, ofReal_im, zero_mul, add_zero, ← native_structure_inChart_eq_frozen,
      Function.comp_def] using h
  have hlocal : ∀ m : ℕ, ∃ C, ∀ᶠ n in atTop,
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (w n) (ball 0 ((m : ℝ) + 2)) ∧
      ∀ z ∈ ball 0 ((m : ℝ) + 2),
        mfderiv 𝓘(ℝ, ℂ) I (w n) z Complex.I =
          J n z (w n z) (mfderiv 𝓘(ℝ, ℂ) I (w n) z (1 : ℂ)) ∧
        ‖fderiv ℝ (e ∘ w n) z‖ ≤ C := by
    intro m
    refine ⟨2, ?_⟩
    filter_upwards [hbound,
      eventually_mapsTo_open_strip_of_distances hε hb ht ((m : ℝ) + 2),
      hR.eventually_ge_atTop ((m : ℝ) + 2)]
      with n hn hmn hRn
    have hm : MapsTo (g n) (ball 0 ((m : ℝ) + 2)) complexStrip :=
      fun z hz ↦ Ioo_subset_Icc_self (hmn (ball_subset_closedBall hz))
    have hg : ContDiff ℝ ∞ (g n) := by
      change ContDiff ℝ ∞ (fun z : ℂ ↦ c n + ε n • z)
      fun_prop
    refine ⟨(u n).complexMap_smooth.comp hg.contMDiff.contMDiffOn hm, fun z hz ↦ ⟨?_, ?_⟩⟩
    · simpa only [mfderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)] using
        (u n).complexMap_comp_equationWithin hH hz (isOpen_ball.uniqueDiffOn z hz) hm
          (StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).differentiableAt
    · have hd := StableExtraction.norm_fderivWithin_comp_complex
        (isOpen_ball.uniqueDiffOn z hz) hm
        (StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).differentiableAt
        ((contMDiffOn_iff_contDiffOn.1
          (he'.contMDiff.comp_contMDiffOn (u n).complexMap_smooth)).differentiableOn
            (by simp) _ (hm hz))
      rw [(StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).deriv,
        norm_real, Real.norm_eq_abs, abs_of_pos (hε n),
        fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)] at hd
      rw [show e ∘ w n = (e ∘ (u n).complexMap) ∘ g n from rfl, hd, mul_comm]
      apply hn _ (hm hz)
      calc
        dist (c n) (g n z) = ε n * ‖z‖ := by
          simp [g, StableExtraction.planeRescale, dist_eq_norm, abs_of_pos (hε n)]
        _ ≤ ε n * R n := mul_le_mul_of_nonneg_left
          ((mem_ball_zero_iff.1 hz).le.trans hRn) (hε n).le
  obtain ⟨σ, v, hσ, hv, hval, hder, hjets⟩ :=
    exists_C1_plane_limit_of_domain_derivative_bounds he he' hA hconv hlocal
  exact ⟨σ, v, hσ, hv, hval, hder, hjets⟩

end JainFirst.StripCompactness
