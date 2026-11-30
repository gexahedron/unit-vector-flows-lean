module

public import JainFirst.StableExtraction3ExhaustingPlane
public import JainFirst.StableExtraction3Cayley
import JainFirst.StableExtraction2HalfPlane
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Nonconstant plane limits of actual Hofer rescalings

In the infinite normalized boundary-distance branch, every fixed source window
eventually lies in the original disc. The relative Hofer estimate gives a bound
of two for the derivatives of the affine rescalings. Extraction on those growing
domains retains the derivative of norm one at the origin.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

/-- The affine source change for the plane branch of Hofer rescaling. -/
@[expose] def planeRescale (c : ℂ) (ε : ℝ) (z : ℂ) : ℂ := c + ε • z

/-- The derivative of the affine rescaling is the positive real scale. -/
theorem hasDerivAt_planeRescale (c : ℂ) (ε : ℝ) (z : ℂ) :
    HasDerivAt (planeRescale c ε) (ε : ℂ) z := by
  change HasDerivAt (fun w : ℂ ↦ c + (ε : ℂ) * w) (ε : ℂ) z
  simpa using ((hasDerivAt_id z).const_mul (ε : ℂ)).const_add c

private theorem contDiff_planeRescale (c : ℂ) (ε : ℝ) :
    ContDiff ℝ ∞ (planeRescale c ε) := by
  change ContDiff ℝ ∞ (fun z : ℂ ↦ c + ε • z)
  fun_prop

private theorem rescaled_derivative_norm
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℂ → W} (hf : ContDiffOn ℝ 1 f Floer.closedDisc)
    {c : ℂ} {ε r : ℝ} (hε : 0 < ε)
    (hm : MapsTo (planeRescale c ε) (ball 0 r) Floer.closedDisc)
    {z : ℂ} (hz : z ∈ ball 0 r) :
    ‖fderiv ℝ (f ∘ planeRescale c ε) z‖ =
      ε * ‖fderivWithin ℝ f Floer.closedDisc (planeRescale c ε z)‖ := by
  rw [← fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)]
  rw [norm_fderivWithin_comp_complex (isOpen_ball.uniqueDiffOn z hz) hm
    (hasDerivAt_planeRescale c ε z).differentiableAt (hf.differentiableOn_one _ (hm hz)),
    (hasDerivAt_planeRescale c ε z).deriv, norm_real, Real.norm_eq_abs, abs_of_pos hε]
  ring

variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Normalized affine rescalings in the infinite-distance branch produce a smooth
nonconstant plane with its limiting equation and embedded local C¹ convergence.
Regularity of the rescaled maps is needed only on their expanding source domains. -/
theorem exists_nonconstant_plane_limit_of_normalized_disc_rescaling
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M}
    (hconv : ∀ p : M, ∀ y ∈ (extChartAt Iₘ p).target,
      TendstoContDiffAt ℝ 1 (fun n ↦ (J n).inChart p) (J₀.inChart p) atTop y)
    {L : Set M} (u : (n : ℕ) → Floer.HolomorphicDisc Iₘ L (J n))
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hR : Tendsto R atTop atTop)
    (hgap : Tendsto (fun n ↦ (1 - ‖c n‖) / ε n) atTop atTop)
    (hscale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ (u n).val) Floer.closedDisc (c n)‖ = 1 ∧
      ∀ y ∈ Floer.closedDisc, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ (u n).val) Floer.closedDisc y‖ ≤ 2) :
    ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧ ContMDiff 𝓘(ℝ, ℂ) Iₘ ∞ v ∧
      (∃ x y, v x ≠ v y) ∧
      (∀ z, mfderiv 𝓘(ℝ, ℂ) Iₘ v z I = J₀ (v z) (mfderiv 𝓘(ℝ, ℂ) Iₘ v z (1 : ℂ))) ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ (u (σ n)).val ∘
        planeRescale (c (σ n)) (ε (σ n))) (e ∘ v) atTop ∧
      TendstoLocallyUniformly (fun n ↦ fderiv ℝ (e ∘ (u (σ n)).val ∘
        planeRescale (c (σ n)) (ε (σ n)))) (fderiv ℝ (e ∘ v)) atTop := by
  let g (n : ℕ) := planeRescale (c n) (ε n)
  let w (n : ℕ) := (u n).val ∘ g n
  have hf (n : ℕ) : ContDiffOn ℝ 1 (e ∘ (u n).val) Floer.closedDisc :=
    contMDiffOn_iff_contDiffOn.1
      ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn
        ((u n).val.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)))
  have hm (r : ℝ) : ∀ᶠ n in atTop, MapsTo (g n) (ball 0 r) Floer.closedDisc :=
    (eventually_mapsTo_rescaled_ball_disc hε hgap r).mono
      (fun _ hn ↦ hn.mono_left ball_subset_closedBall)
  have hlocal : ∀ m : ℕ, ∃ C, ∀ᶠ n in atTop,
      ContMDiffOn 𝓘(ℝ, ℂ) Iₘ 3 (w n) (ball 0 ((m : ℝ) + 2)) ∧
      ∀ z ∈ ball 0 ((m : ℝ) + 2),
        mfderiv 𝓘(ℝ, ℂ) Iₘ (w n) z I =
          J n (w n z) (mfderiv 𝓘(ℝ, ℂ) Iₘ (w n) z (1 : ℂ)) ∧
        ‖fderiv ℝ (e ∘ w n) z‖ ≤ C := by
    intro m
    refine ⟨2, ?_⟩
    filter_upwards [hscale, hm ((m : ℝ) + 2), hR.eventually_ge_atTop ((m : ℝ) + 2)]
      with n hn hmn hRn
    refine ⟨((u n).val.smooth.of_le (by norm_num)).comp
      ((contDiff_planeRescale _ _).of_le (by norm_num)).contMDiff.contMDiffOn hmn,
      fun z hz ↦ ⟨?_, ?_⟩⟩
    · have heq := cauchyRiemann_comp_complex (isOpen_ball.uniqueDiffOn z hz) hmn
        (hasDerivAt_planeRescale _ _ z).differentiableAt
        ((u n).val.smooth.mdifferentiableOn (by simp) _ (hmn hz))
        ((u n).cr_on_closedDisc _ (hmn hz))
      simpa only [mfderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)] using heq
    · rw [show e ∘ w n = (e ∘ (u n).val) ∘ g n from rfl,
        rescaled_derivative_norm (hf n) (hε n) hmn hz]
      apply hn.2 _ (hmn hz)
      calc
        dist (c n) (g n z) = ε n * ‖z‖ := by
          simp [g, planeRescale, dist_eq_norm, abs_of_pos (hε n)]
        _ ≤ ε n * R n := mul_le_mul_of_nonneg_left
          ((mem_ball_zero_iff.1 hz).le.trans hRn) (hε n).le
  obtain ⟨σ, v, hσ, hv, hcr, hval, hder⟩ :=
    exists_smooth_plane_limit_of_exhausting_derivative_bounds he he' hconv hlocal
  have hnorm : ∀ᶠ n in atTop, ‖fderiv ℝ (e ∘ w n) 0‖ = 1 := by
    filter_upwards [hscale, hm 1] with n hn hmn
    rw [show e ∘ w n = (e ∘ (u n).val) ∘ g n from rfl,
      rescaled_derivative_norm (hf n) (hε n) hmn (mem_ball_self one_pos)]
    simpa only [g, planeRescale, smul_zero, add_zero] using hn.1
  have hder₀ := (tendstoLocallyUniformlyOn_univ.2 hder).tendsto_at (mem_univ (0 : ℂ))
  have hnorm₀ : ‖fderiv ℝ (e ∘ v) 0‖ = 1 := tendsto_nhds_unique hder₀.norm
    (tendsto_const_nhds.congr' ((hσ.tendsto_atTop.eventually hnorm).mono
      fun n hn ↦ hn.symm))
  have hnc : ∃ x y, v x ≠ v y := by
    by_contra! hconst
    have heq : e ∘ v = fun _ ↦ e (v 0) := funext fun z ↦ congrArg e (hconst z 0)
    rw [heq, fderiv_const_apply, norm_zero] at hnorm₀
    exact zero_ne_one hnorm₀
  exact ⟨σ, v, hσ, hv, hnc, hcr, hval, hder⟩

end JainFirst.StableExtraction
