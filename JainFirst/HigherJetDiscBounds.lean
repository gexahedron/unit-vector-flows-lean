module

public import JainFirst.HigherJetDiscBoundary
public import JainFirst.HigherJetManifoldInterior
public import JainFirst.StableExtraction3Minimal

/-!
# Uniform disc jets and unconditional closed-form minimal-disc compactness

Uniform value convergence first bounds embedded gradients. Interior and boundary
coordinate estimates then give all canonical jets on fixed relative windows.
This discharges the local-jet and higher-convergence premises of the existing
minimal-disc compactness interfaces for arbitrary smoothly converging tame structures.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.HigherConvergence

variable {E H M F H' N W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Uniformly converging discs with embedded first-derivative bounds have all local
canonical chart jets, including at boundary points, on radii fixed before the order. -/
theorem exists_local_disc_jets_of_embedded_gradient
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {i : N → M}
    (hL : hω.IsLagrangianEmbedding I' i)
    {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M} (hJ₀ : form.Tames J₀)
    {u : ℕ → ℂ → M} {v : ℂ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ (u n) (closedBall 0 1))
    (hCR : ∀ n, ∀ z ∈ closedBall 0 1,
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) (closedBall 0 1) z I =
        J n (u n z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) (closedBall 0 1) z (1 : ℂ)))
    (huL : ∀ n, MapsTo (u n) (sphere 0 1) (range i))
    (hconv : ∀ k : ℕ, ∀ (p : M) y, y ∈ (extChartAt Iₘ p).target →
      TendstoContDiffAt ℝ k (fun n => (J n).inChart p) (J₀.inChart p) atTop y)
    (hv : ContinuousOn v (closedBall 0 1))
    (hval : TendstoUniformlyOn u v atTop (closedBall 0 1))
    (hgrad : ∃ B, ∀ n, ∀ z ∈ closedBall 0 1,
      ‖fderivWithin ℝ (e ∘ u n) (closedBall 0 1) z‖ ≤ B) :
    ∀ (p : M) x, x ∈ closedBall 0 1 ∩ v ⁻¹' (extChartAt Iₘ p).source →
      ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ closedBall 0 1 ∩ closedBall x r,
        ‖iteratedFDerivWithin ℝ k (extChartAt Iₘ p ∘ u n) (closedBall 0 1) z‖ ≤ B := by
  let D := closedBall (0 : ℂ) 1
  intro p x hx
  have hjoint := tendsto_values_of_tendstoLocallyUniformlyOn hx.1
    hval.tendstoLocallyUniformlyOn (hv x hx.1)
  by_cases hxi : x ∈ ball (0 : ℂ) 1
  · have hDx : D ∈ 𝓝 x := mem_of_superset (isOpen_ball.mem_nhds hxi) ball_subset_closedBall
    have hlim : Tendsto (fun q : ℕ × ℂ => u q.1 q.2) (atTop ×ˢ 𝓝 x) (𝓝 (v x)) := by
      rw [← nhdsWithin_eq_nhds.2 hDx]
      exact hjoint
    obtain ⟨B₀, hB₀⟩ := hgrad
    have hcr (n : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
        mfderiv 𝓘(ℝ, ℂ) Iₘ (u n) z I =
          J n (u n z) (mfderiv 𝓘(ℝ, ℂ) Iₘ (u n) z (1 : ℂ)) := by
      have hDz : D ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
      have h := hCR n z (ball_subset_closedBall hz)
      rw [mfderivWithin_of_mem_nhds
        (show closedBall (0 : ℂ) 1 ∈ 𝓝 z from hDz)] at h
      exact h
    obtain ⟨r, hr, hj⟩ := exists_local_interior_jets_of_embedded_gradient he he' isOpen_ball hxi
      (fun n => (hu n).mono ball_subset_closedBall) hcr p (v x) hx.2
      (fun k => hconv k p)
      (fun K hK hKO => ⟨B₀, fun n z hz => by
        have hDz : D ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds (hKO hz))
          ball_subset_closedBall
        rw [← fderivWithin_of_mem_nhds (f := e ∘ u n) hDz]
        exact hB₀ n z (ball_subset_closedBall (hKO hz))⟩)
      (he.continuous.continuousAt.tendsto.comp hlim)
    obtain ⟨s, hs, hsO⟩ := Metric.isOpen_iff.1 isOpen_ball x hxi
    let ρ := min r s / 2
    have hρ : 0 < ρ := half_pos (lt_min hr hs)
    have hρr : ρ ≤ r := (half_le_self (lt_min hr hs).le).trans (min_le_left _ _)
    have hρs : ρ < s := (half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)
    refine ⟨ρ, hρ, fun k => ?_⟩
    obtain ⟨B, hB⟩ := hj k
    refine ⟨B, hB.mono fun n hn z hz => ?_⟩
    have hzO := hsO (closedBall_subset_ball hρs hz.2)
    have hDz : D ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hzO) ball_subset_closedBall
    have hset : D =ᶠ[𝓝 z] univ := by
      filter_upwards [hDz] with y hy
      simp only [mem_univ, hy]
    rw [iteratedFDerivWithin_congr_set hset k, iteratedFDerivWithin_univ]
    exact hn z (closedBall_subset_closedBall hρr hz.2)
  · have hxB : x ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2
      (le_antisymm (mem_closedBall_zero_iff.1 hx.1)
        (not_lt.1 fun h => hxi (mem_ball_zero_iff.2 h)))
    exact exists_local_boundary_disc_jets_of_embedded_gradient he he' hL hJ₀ hu hCR huL
      hconv hv hval hgrad hxB p hx.2

end JainFirst.HigherConvergence

namespace JainFirst.Floer

open JainFirst.HigherConvergence

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {hω : form.IsNondegenerate} {j : N → M}

/-- Uniform value convergence of holomorphic discs implies local bounds for every
canonical jet, with no assumed gradient or higher-jet bound. -/
theorem exists_local_disc_jets_of_uniform_convergence
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hL : hω.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    (hJ₀ : form.Tames J₀) (hconv : StructuresConverge J J₀)
    (u : (n : ℕ) → HolomorphicDisc I (range j) (J n)) {v : ℂ → M}
    (hv : ContinuousOn v closedDisc)
    (hval : TendstoUniformlyOn (fun n => (u n).val) v atTop closedDisc) :
    ∀ (x : M) z, z ∈ closedDisc ∩ v ⁻¹' (extChartAt I x).source →
      ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ y ∈ closedDisc ∩ closedBall z r,
        ‖iteratedFDerivWithin ℝ k (extChartAt I x ∘ (u n).val) closedDisc y‖ ≤ B := by
  exact exists_local_disc_jets_of_embedded_gradient he he' hL hJ₀
    (fun n => (u n).val.smooth) (fun n => (u n).cr_on_closedDisc)
    (fun n => (u n).val.boundary)
    (fun k p y hy => hconv.tendstoContDiffAt_atTop k p hy) hv hval
    (StableExtraction.exists_bound_embedded_disc_derivatives_of_uniform_convergence
      he he' hL hJ₀ hconv u hv hval)

/-- The exact local canonical-jet premise for reparametrized discs follows from the
original geometric data and uniform value convergence, for varying smooth structures. -/
theorem exists_local_reparametrized_disc_jets
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hL : hω.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    (hJ₀ : form.Tames J₀) (hconv : StructuresConverge J J₀)
    (u : (n : ℕ) → HolomorphicDisc I (range j) (J n))
    (v : HolomorphicDisc I (range j) J₀) (ρ : ℕ → DiscAutomorphism)
    (hval : TendstoUniformlyOn (fun n => (u n).val ∘ (ρ n).toFun) v.val atTop closedDisc) :
    ∀ (x : M) z, z ∈ closedDisc ∩ v.val ⁻¹' (extChartAt I x).source →
      ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ y ∈ closedDisc ∩ closedBall z r,
        ‖iteratedFDerivWithin ℝ k
          (extChartAt I x ∘ (u n).val ∘ (ρ n).toFun) closedDisc y‖ ≤ B := by
  simpa only [HolomorphicDisc.reparametrize, Disc.precompose, Function.comp_assoc] using
    exists_local_disc_jets_of_uniform_convergence he he' hL hJ₀ hconv
      (fun n => (u n).reparametrize (ρ n)) v.val.smooth.continuousOn hval

/-- Every canonical within derivative of a uniformly converging reparametrized sequence
converges uniformly on compact limit-chart subsets. The former `hsmooth` jet premise
is discharged by the local coordinate estimates. -/
theorem higher_convergence_of_reparametrized_holomorphic_discs
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hL : hω.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    (hJ₀ : form.Tames J₀) (hconv : StructuresConverge J J₀)
    (u : (n : ℕ) → HolomorphicDisc I (range j) (J n))
    (v : HolomorphicDisc I (range j) J₀) (ρ : ℕ → DiscAutomorphism)
    (hval : TendstoUniformlyOn (fun n => (u n).val ∘ (ρ n).toFun) v.val atTop closedDisc) :
    ∀ (x : M) (S : Set ℂ), IsCompact S →
      S ⊆ closedDisc ∩ v.val ⁻¹' (extChartAt I x).source → ∀ k : ℕ,
        TendstoUniformlyOn
          (fun n => iteratedFDerivWithin ℝ k
            (extChartAt I x ∘ (u n).val ∘ (ρ n).toFun) closedDisc)
          (iteratedFDerivWithin ℝ k (extChartAt I x ∘ v.val) closedDisc) atTop S := by
  exact higher_convergence_of_reparametrized_discs_of_local_bounds ρ hval
    (exists_local_reparametrized_disc_jets he he' hL hJ₀ hconv u v ρ hval)

/-- Minimal-area disc compactness for a closed nondegenerate form and compact
Lagrangian boundary. The varying-structure canonical higher-jet premise is proved,
so no extraction, gradient, higher-jet or smooth-convergence premise remains. -/
theorem MinimalDiscCompactness_of_isClosed
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hclosed : form.IsClosed) (hL : hω.IsLagrangianEmbedding I' j) :
    MinimalDiscCompactness hL := by
  apply MinimalDiscCompactness_of_isClosed_and_local_jet_bounds he he' hclosed hL
  intro J J₀ hJ hJ₀ hconv u v ρ hval
  exact exists_local_reparametrized_disc_jets he he' hL hJ₀.tames hconv u v ρ hval

end JainFirst.Floer
