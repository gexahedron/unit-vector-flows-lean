module

public import JainFirst.StripBubble3Plane
public import JainFirst.StripBubble3Boundary
public import JainFirst.StripBubbleFreezing
public import JainFirst.StableExtraction3PlaneRescaling
import all JainFirst.StableExtraction3PlaneRescaling
import all JainFirst.StripCompactnessRescaling
import all Mathlib.Analysis.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Actual C¹ limits of normalized native strip rescalings

In the hybrid zero-Hamiltonian model the native rescalings satisfy the
domain-dependent equation on expanding windows. Hofer bounds on the embedded
derivative suffice to construct the C¹ plane limit and its intrinsic convergence.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.StripCompactness

private theorem eventually_mapsTo_open_strip {c : ℕ → ℂ} {ε : ℕ → ℝ} {z₀ : ℂ}
    (hc : Tendsto c atTop (𝓝 z₀)) (hε : Tendsto ε atTop (𝓝 0))
    (hz₀ : z₀.im ∈ Ioo (0 : ℝ) 1) {r : ℝ} (_hr : 0 ≤ r) :
    ∀ᶠ n in atTop, MapsTo (fun z ↦ c n + ε n • z) (closedBall 0 r)
      {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} := by
  obtain ⟨δ, hδ, hδS⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.preimage continuous_im) z₀ hz₀
  have hsmall : Tendsto (fun n ↦ ‖c n - z₀‖ + |ε n| * r) atTop (𝓝 0) := by
    simpa using (hc.sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ ↦ z₀) atTop (𝓝 z₀))).norm.add (hε.abs.mul_const r)
  filter_upwards [hsmall.eventually (gt_mem_nhds hδ)] with n hn z hz
  apply hδS
  rw [mem_ball, dist_eq_norm]
  calc
    ‖c n + ε n • z - z₀‖ = ‖(c n - z₀) + ε n • z‖ := by congr 1; abel
    _ ≤ ‖c n - z₀‖ + ‖ε n • z‖ := norm_add_le _ _
    _ ≤ ‖c n - z₀‖ + |ε n| * r := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mem_closedBall_zero_iff.1 hz) (abs_nonneg _))
    _ < δ := hn

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

/-- Normalized native rescalings with Hofer gradient bounds have an actual C¹
plane limit. The native structure may vary with time. The C¹ map and its
tangent-bundle convergence are constructed, rather than assumed. -/
theorem exists_C1_native_plane_of_normalized_derivatives
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (u : ℕ → Floer.Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} {z₀ : ℂ}
    (hz₀ : z₀.im ∈ Ioo (0 : ℝ) 1) (hc : Tendsto c atTop (𝓝 z₀))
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
    filter_upwards [hbound, eventually_mapsTo_open_strip hc hε₀ hz₀
      (r := (m : ℝ) + 2) (by positivity), hR.eventually_ge_atTop ((m : ℝ) + 2)]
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

private theorem uniqueDiffOn_complexStrip : UniqueDiffOn ℝ complexStrip := by
  have heq : complexStrip = Complex.equivRealProdCLM ⁻¹'
      ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    ext z
    simp [complexStrip]
  rw [heq]
  exact Complex.equivRealProdCLM.uniqueDiffOn_preimage_iff.2
    (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one)

/-- Actual embedded derivative blow-up at an interior native strip point gives
a nonconstant C¹ plane and intrinsic derivative convergence after a subsequence.
All expanding-window gradient bounds are obtained from closed-strip Hofer rescaling. -/
theorem exists_nonconstant_C1_native_plane_of_derivative_blowup
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (u : ℕ → Floer.Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {z : ℕ → ℂ} {z₀ : ℂ} (hz : ∀ n, z n ∈ complexStrip)
    (hz₀ : z₀.im ∈ Ioo (0 : ℝ) 1) (hlim : Tendsto z atTop (𝓝 z₀))
    (hblow : Tendsto (fun n ↦
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip (z n)‖) atTop atTop) :
    ∃ (σ : ℕ → ℕ) (c : ℕ → ℂ) (ε : ℕ → ℝ) (v : ℂ → M),
      StrictMono σ ∧ (∀ n, 0 < ε n) ∧ Tendsto c atTop (𝓝 z₀) ∧
      Tendsto ε atTop (𝓝 0) ∧ ContMDiff 𝓘(ℝ, ℂ) I 1 v ∧ (∃ x y, v x ≠ v y) ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ (u (σ n)).complexMap ∘
        StableExtraction.planeRescale (c n) (ε n)) (e ∘ v) atTop ∧
      ∀ w a, Tendsto (fun n ↦
        (⟨(u (σ n)).complexMap (c n + ε n • w),
          mfderiv 𝓘(ℝ, ℂ) I ((u (σ n)).complexMap ∘
            StableExtraction.planeRescale (c n) (ε n)) w a⟩ : TangentBundle I M))
        atTop (𝓝 ⟨v w, mfderiv 𝓘(ℝ, ℂ) I v w a⟩) := by
  have hf (n : ℕ) : ContDiffOn ℝ ∞ (e ∘ (u n).complexMap) complexStrip :=
    contMDiffOn_iff_contDiffOn.1 (he'.contMDiff.comp_contMDiffOn (u n).complexMap_smooth)
  obtain ⟨c, ε, R, hcS, hε, hc, hε₀, hR, -, hscale⟩ :=
    exists_normalized_strip_scales
      (fun n ↦ ((hf n).continuousOn_fderivWithin uniqueDiffOn_complexStrip (by simp)).norm)
      (fun _ _ _ ↦ norm_nonneg _) hz (Ioo_subset_Icc_self hz₀) hlim hblow
  obtain ⟨σ, v, hσ, hv, hval, hder, hjets⟩ :=
    exists_C1_native_plane_of_normalized_derivatives he he' u hH hz₀ hc hε hε₀ hR
      (hscale.mono fun _ hn ↦ hn.2)
  let g (n : ℕ) := StableExtraction.planeRescale (c n) (ε n)
  let w (n : ℕ) := (u n).complexMap ∘ g n
  have hm : ∀ᶠ n in atTop, MapsTo (g n) (ball 0 1) complexStrip :=
    (eventually_mapsTo_open_strip hc hε₀ hz₀ zero_le_one).mono
      fun _ hn z hz ↦ Ioo_subset_Icc_self (hn (ball_subset_closedBall hz))
  have hn : ∀ᶠ n in atTop, ‖fderiv ℝ (e ∘ w n) 0‖ = 1 := by
    filter_upwards [hscale, hm] with n hn hmn
    have hd := StableExtraction.norm_fderivWithin_comp_complex
      (isOpen_ball.uniqueDiffOn (0 : ℂ) (mem_ball_self one_pos)) hmn
      (StableExtraction.hasDerivAt_planeRescale (c n) (ε n) 0).differentiableAt
      ((hf n).differentiableOn (by simp) _ (hmn (mem_ball_self one_pos)))
    rw [fderivWithin_of_mem_nhds (ball_mem_nhds _ one_pos),
      (StableExtraction.hasDerivAt_planeRescale (c n) (ε n) 0).deriv,
      norm_real, Real.norm_eq_abs, abs_of_pos (hε n)] at hd
    change ‖fderiv ℝ ((e ∘ (u n).complexMap) ∘ g n) 0‖ = 1
    rw [hd]
    simpa only [g, StableExtraction.planeRescale, smul_zero, add_zero, mul_comm] using hn.1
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
  exact ⟨σ, c ∘ σ, ε ∘ σ, v, hσ, fun n ↦ hε (σ n), hc.comp hσ.tendsto_atTop,
    hε₀.comp hσ.tendsto_atTop, hv, hnc, hval, hder⟩

end JainFirst.StripCompactness
