module

public import JainFirst.HigherConvergenceLocal
public import JainFirst.Floer.Disc
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification

/-!
# Higher convergence of uniformly converging reparametrized discs

This file proves the exact chart-jet conclusion needed by the `hsmooth` input of
`MinimalDiscCompactness_of_stable_data`, conditional on local eventual bounds for all
canonical jets in the limit charts. Uniform value convergence supplies the common chart
domains and eventual smoothness on those domains. The analytic bounds remain explicit.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open JainFirst.HigherConvergence

private theorem contDiffOn_reparametrization (f : DiscAutomorphism) :
    ContDiffOn ℝ ∞ f.toFun closedDisc := by
  obtain ⟨c, a, -, h⟩ := exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
    f.holomorphic f.holomorphic_inv f.interior f.interior_inv
    (f.inverse.1.mono ball_subset_closedBall) (f.inverse.2.mono ball_subset_closedBall)
  have hi : EqOn f.toFun (fun z ↦ (c : ℂ) * blaschkeFactor (a : ℂ) z) openDisc := by
    intro z hz
    let w := Complex.UnitDisc.mk z (mem_ball_zero_iff.1 hz)
    simpa [w, coe_unitDiscStandardAutomorphismEquiv_apply,
      blaschkeFactor_of_norm_lt_one a.norm_lt_one] using h w
  have hc : ContinuousOn (fun z ↦ (c : ℂ) * blaschkeFactor (a : ℂ) z) closedDisc :=
    continuousOn_const.mul (analyticOnNhd_blaschkeFactor (a : ℂ)).continuousOn
  have heq := hi.of_subset_closure f.continuous hc ball_subset_closedBall
    (closure_ball _ one_ne_zero).ge
  have hs : ContDiffOn ℝ ∞ (fun z ↦ (c : ℂ) * blaschkeFactor (a : ℂ) z) closedDisc := by
    intro z hz
    exact ((analyticAt_const.mul (analyticOnNhd_blaschkeFactor (a : ℂ) z hz)).restrictScalars
      (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
  exact hs.congr heq

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Uniform convergence of reparametrized smooth discs implies uniform convergence of
every within derivative on every compact subset of every limit chart, provided every
jet is eventually bounded on a relative neighbourhood of each point of that chart.
The bound and eventual threshold may depend on the derivative order and chart point.
This is the full `hsmooth` conclusion; its local elliptic bounds are an open hypothesis. -/
theorem higher_convergence_of_reparametrized_discs_of_local_bounds
    {L : Set M} {u : ℕ → Disc I L} {v : Disc I L} (f : ℕ → DiscAutomorphism)
    (hlim : TendstoUniformlyOn (fun n ↦ u n ∘ (f n).toFun) v atTop closedDisc)
    (hbd : ∀ (x : M) z, z ∈ closedDisc ∩ v ⁻¹' (extChartAt I x).source →
      ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ y ∈ closedDisc ∩ closedBall z r,
        ‖iteratedFDerivWithin ℝ k (extChartAt I x ∘ u n ∘ (f n).toFun) closedDisc y‖ ≤ B) :
    ∀ (x : M) (S : Set ℂ), IsCompact S →
      S ⊆ closedDisc ∩ v ⁻¹' (extChartAt I x).source → ∀ k : ℕ,
        TendstoUniformlyOn
          (fun n ↦ iteratedFDerivWithin ℝ k
            (extChartAt I x ∘ u n ∘ (f n).toFun) closedDisc)
          (iteratedFDerivWithin ℝ k (extChartAt I x ∘ v) closedDisc) atTop S := by
  let w (n : ℕ) : Disc I L :=
    { toFun := u n ∘ (f n).toFun
      smooth := (u n).smooth.comp (contDiffOn_reparametrization (f n)).contMDiffOn
        (f n).mapsTo_closed
      boundary := (u n).boundary.comp (f n).boundary }
  have hwlim : TendstoUniformlyOn (fun n ↦ (w n : ℂ → M)) v atTop closedDisc := hlim
  have huniq : UniqueDiffOn ℝ closedDisc := uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, mem_ball_self one_pos⟩)
  have hthick : closedDisc ⊆ closure (interior closedDisc) := by
    rw [interior_closedBall _ one_ne_zero, closure_ball _ one_ne_zero]
  intro x S hS hSχ k
  let χ := extChartAt I x
  have hχopen : IsOpen χ.source := isOpen_extChartAt_source x
  have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ χ χ.source := by
    simpa only [χ, extChartAt_source] using
      (contMDiffOn_extChartAt (I := I) (x := x) (n := ∞))
  obtain ⟨Ω, hΩ, hΩeq⟩ := (_root_.continuousOn_iff'.1 v.smooth.continuousOn) χ.source hχopen
  have hpatch (z : ℂ) (hz : z ∈ closedDisc ∩ Ω) : v z ∈ χ.source := by
    have hz' : z ∈ Ω ∩ closedDisc := ⟨hz.2, hz.1⟩
    rw [← hΩeq] at hz'
    exact hz'.1
  have hSΩ : S ⊆ closedDisc ∩ Ω := by
    intro z hz
    have hz' : z ∈ v ⁻¹' χ.source ∩ closedDisc := ⟨(hSχ hz).2, (hSχ hz).1⟩
    rw [hΩeq] at hz'
    exact ⟨hz'.2, hz'.1⟩
  have hcv : ∀ z ∈ closedDisc ∩ Ω,
      Tendsto (fun n ↦ (χ ∘ (w n : ℂ → M)) z) atTop (𝓝 ((χ ∘ v) z)) := by
    intro z hz
    exact ((hχ.continuousOn.continuousAt (hχopen.mem_nhds (hpatch z hz))).tendsto).comp
      (hwlim.tendsto_at hz.1)
  have hsm : ∀ z ∈ closedDisc ∩ Ω, ∃ r > 0, ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (χ ∘ (w n : ℂ → M)) (closedDisc ∩ ball z r) := by
    intro z hz
    have hjoint := tendsto_values_of_tendstoLocallyUniformlyOn hz.1
      hwlim.tendstoLocallyUniformlyOn (v.smooth.continuousOn z hz.1)
    obtain ⟨P, hP, V, hV, hnear⟩ := eventually_prod_iff.1
      (hjoint.eventually (hχopen.mem_nhds (hpatch z hz)))
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhdsWithin_iff.1 hV
    refine ⟨r, hr, hP.mono fun n hn ↦ ?_⟩
    have hm : MapsTo (w n) (closedDisc ∩ ball z r) χ.source :=
      fun y hy ↦ hnear hn (hrV ⟨hy.2, hy.1⟩)
    exact contMDiffOn_iff_contDiffOn.1
      (hχ.comp ((w n).smooth.mono inter_subset_left) hm)
  have hbounds : ∀ z ∈ closedDisc ∩ Ω, ∃ r > 0, ∀ j : ℕ, ∃ B, ∀ᶠ n in atTop,
      ∀ y ∈ closedDisc ∩ closedBall z r,
        ‖iteratedFDerivWithin ℝ j (χ ∘ (w n : ℂ → M)) closedDisc y‖ ≤ B := by
    intro z hz
    exact hbd x z ⟨hz.1, hpatch z hz⟩
  have hconv := tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
    isClosed_closedBall (convex_closedBall _ _) huniq hthick hΩ hcv hsm hbounds k
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hS).1 (hconv.mono hSΩ)

end JainFirst.Floer
