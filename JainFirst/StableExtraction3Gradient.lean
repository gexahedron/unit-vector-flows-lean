module

public import JainFirst.StableExtraction3BoundaryRescaling
public import JainFirst.StableExtraction3PlaneRescaling
public import JainFirst.StableExtraction3Convergence
import TauCeti.Topology.Sequences
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Uniform first derivatives from uniform value convergence

A hypothetical gradient blow-up has a nonconstant normalized limit in one of the
two normalized-distance branches. Uniform convergence of the original discs
forces every value of that limit to be the same. This supplies the initial
gradient bound for a later quantitative higher-order bootstrap, without an area
bound or closedness of the ambient form.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

private theorem constant_limit_of_uniform_source_collapse
    {M W : Type*} [MetricSpace M] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (he : IsEmbedding e) {f : ℕ → ℂ → M} {v w : ℂ → M}
    {S D : Set ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ D) (hv : ContinuousOn v D)
    (hval : TendstoUniformlyOn f v atTop D) {g : ℕ → ℂ → ℂ}
    (hg : ∀ z ∈ S, Tendsto (fun n ↦ g n z) atTop (𝓝 z₀))
    (hm : ∀ z ∈ S, ∀ᶠ n in atTop, g n z ∈ D)
    (hlim : TendstoLocallyUniformlyOn (fun n ↦ e ∘ f n ∘ g n) (e ∘ w) atTop S) :
    ∀ x ∈ S, ∀ y ∈ S, w x = w y := by
  have heq (z : ℂ) (hz : z ∈ S) : w z = v z₀ := by
    have hp : Tendsto (fun n ↦ g n z) atTop (𝓝[D] z₀) :=
      tendsto_nhdsWithin_iff.2 ⟨hg z hz, hm z hz⟩
    have hpoint := hval.tendsto_comp (hv z₀ hz₀) hp
    apply he.injective
    exact tendsto_nhds_unique (hlim.tendsto_at hz)
      (he.continuous.continuousAt.tendsto.comp hpoint)
  exact fun x hx y hy ↦ (heq x hx).trans (heq y hy).symm

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {j : N → M}

/-- Uniform value convergence of varying holomorphic discs to a continuous map
gives a uniform bound for their full embedded first derivatives on the closed disc.
No area bound, minimality, closedness or higher-jet estimate is assumed. -/
theorem exists_bound_embedded_disc_derivatives_of_uniform_convergence
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    (hL : hω.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M} (hJ₀ : form.Tames J₀)
    (hconv : Floer.StructuresConverge J J₀)
    (u : (n : ℕ) → Floer.HolomorphicDisc Iₘ (range j) (J n)) {v : ℂ → M}
    (hv : ContinuousOn v Floer.closedDisc)
    (hval : TendstoUniformlyOn (fun n ↦ (u n).val) v atTop Floer.closedDisc) :
    ∃ B, ∀ n, ∀ z ∈ Floer.closedDisc,
      ‖fderivWithin ℝ (e ∘ (u n).val) Floer.closedDisc z‖ ≤ B := by
  classical
  have hvalSub (a : ℕ → ℕ) (ha : StrictMono a) :
      TendstoUniformlyOn (fun n ↦ (u (a n)).val) v atTop Floer.closedDisc :=
    fun U hU ↦ ha.tendsto_atTop.eventually (hval U hU)
  by_contra! hunb
  have huniq : UniqueDiffOn ℝ Floer.closedDisc :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ one_ne_zero]
      exact nonempty_ball.2 one_pos)
  have hf (n : ℕ) : ContDiffOn ℝ 1 (e ∘ (u n).val) Floer.closedDisc :=
    contMDiffOn_iff_contDiffOn.1
      ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn
        ((u n).val.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)))
  obtain ⟨τ, hτ, z, hz, z₀, hz₀, hlim, hblow⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_strictMono_tendsto_atTop
      (fun n ↦ (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
        ((hf n).continuousOn_fderivWithin huniq le_rfl).norm) hunb
  obtain ⟨c, ε, R, hc, hε, hc₀, hε₀, hR, hεR, hscale⟩ :=
    exists_normalized_scales_of_disc_derivative_blowup (fun n ↦ hf (τ n))
      hz hz₀ hlim hblow
  obtain ⟨ψ, hψ, hfinite | hinfinite⟩ := exists_disc_rescaling_dichotomy hc hε
  · obtain ⟨b, hb, hgap⟩ := hfinite
    have ha : StrictMono (τ ∘ ψ) := hτ.comp hψ
    have hcoeff (p : M) (y : E) (hy : y ∈ (extChartAt Iₘ p).target) :
        TendstoContDiffAt ℝ 3 (fun n ↦ (J (τ (ψ n))).inChart p) (J₀.inChart p) atTop y := by
      refine tendstoContDiffAt_iff.2 fun k hk ↦ ?_
      exact ((hconv.tendstoContDiffAt_atTop 3 p hy).tendsto_iteratedFDeriv hk).comp
        (ha.tendsto_atTop.prodMap tendsto_id)
    obtain ⟨σ, w, hσ, _, hnc, _, _, hw, _, _⟩ :=
      exists_nonconstant_halfPlane_limit_of_normalized_disc_rescaling he he' hL hJ₀ hcoeff
        (fun n ↦ u (τ (ψ n))) (fun n ↦ hc (ψ n)) (fun n ↦ hε (ψ n))
        (hε₀.comp hψ.tendsto_atTop) (hR.comp hψ.tendsto_atTop) hb hgap
        (hψ.tendsto_atTop.eventually hscale)
    let g (n : ℕ) := halfPlaneRescale (boundaryDirection (c (ψ (σ n)))) (ε (ψ (σ n)))
    have hg (z : ℂ) (hz : z ∈ boundaryHalfPlane) :
        Tendsto (fun n ↦ g n z) atTop (𝓝 z₀) := by
      have hnear := eventually_halfPlaneRescale_mem_hoferBall
        (fun n ↦ hc (ψ n)) (fun n ↦ norm_boundaryDirection (c (ψ n)))
        (fun n ↦ (norm_smul_boundaryDirection (c (ψ n))).symm)
        (fun n ↦ hε (ψ n)) hgap (hR.comp hψ.tendsto_atTop) ‖z‖
      have hd : Tendsto (fun n ↦ dist (c (ψ (σ n))) (g n z)) atTop (𝓝 0) :=
        squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
          ((hσ.tendsto_atTop.eventually hnear).mono
            fun n hn ↦ hn z ⟨hz, mem_closedBall_zero_iff.2 le_rfl⟩)
          ((hεR.comp hψ.tendsto_atTop).comp hσ.tendsto_atTop)
      exact ((hc₀.comp hψ.tendsto_atTop).comp hσ.tendsto_atTop).congr_dist hd
    have hconst := constant_limit_of_uniform_source_collapse he hz₀ hv
      (hvalSub _ (hτ.comp (hψ.comp hσ))) hg
      (fun z hz ↦ Eventually.of_forall fun n ↦
        mapsTo_halfPlaneRescale (norm_boundaryDirection _) (hε (ψ (σ n))).le hz) hw
    obtain ⟨x, hx, y, hy, hxy⟩ := hnc
    exact hxy (hconst x hx y hy)
  · have ha : StrictMono (τ ∘ ψ) := hτ.comp hψ
    have hcoeff (p : M) (y : E) (hy : y ∈ (extChartAt Iₘ p).target) :
        TendstoContDiffAt ℝ 1 (fun n ↦ (J (τ (ψ n))).inChart p) (J₀.inChart p) atTop y := by
      refine tendstoContDiffAt_iff.2 fun k hk ↦ ?_
      exact ((hconv.tendstoContDiffAt_atTop 1 p hy).tendsto_iteratedFDeriv hk).comp
        (ha.tendsto_atTop.prodMap tendsto_id)
    obtain ⟨σ, w, hσ, _, hnc, _, hw, _⟩ :=
      exists_nonconstant_plane_limit_of_normalized_disc_rescaling he he' hcoeff
        (fun n ↦ u (τ (ψ n))) (fun n ↦ hε (ψ n)) (hR.comp hψ.tendsto_atTop)
        hinfinite (hψ.tendsto_atTop.eventually hscale)
    have hg (z : ℂ) (_ : z ∈ (univ : Set ℂ)) :
        Tendsto (fun n ↦ planeRescale (c (ψ (σ n))) (ε (ψ (σ n))) z) atTop (𝓝 z₀) := by
      simpa only [planeRescale, Function.comp_apply, zero_smul, add_zero] using
        (((hc₀.comp hψ.tendsto_atTop).comp hσ.tendsto_atTop).add
          (((hε₀.comp hψ.tendsto_atTop).comp hσ.tendsto_atTop).smul
            (tendsto_const_nhds (x := z))))
    have hm (z : ℂ) (_ : z ∈ (univ : Set ℂ)) :
        ∀ᶠ n in atTop, planeRescale (c (ψ (σ n))) (ε (ψ (σ n))) z ∈ Floer.closedDisc :=
      (hσ.tendsto_atTop.eventually
        (eventually_mapsTo_rescaled_ball_disc (fun n ↦ hε (ψ n)) hinfinite ‖z‖)).mono
          fun n hn ↦ hn (mem_closedBall_zero_iff.2 le_rfl)
    have hconst := constant_limit_of_uniform_source_collapse he hz₀ hv
      (hvalSub _ (hτ.comp (hψ.comp hσ))) hg hm
      (tendstoLocallyUniformlyOn_univ.2 hw)
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy (hconst x (mem_univ x) y (mem_univ y))

end JainFirst.StableExtraction
