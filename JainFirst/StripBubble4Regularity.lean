module

public import JainFirst.HigherConvergenceLocal
public import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Smooth limits on closed source windows

Local eventual bounds for every within jet imply smoothness of the value limit,
also on a closed edge. Smoothness of the approximating maps is only required on
window-dependent tails. The Taylor series limit theorem avoids extending the
maps across the edge.
-/

public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

namespace JainFirst.HigherConvergence

/-- Convergence of first within jets is convergence of the canonical within
Fréchet derivatives, with the same source domain and index sequence. -/
theorem tendstoLocallyUniformlyOn_fderivWithin_of_first_jets
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℕ → ℂ → F} {v : ℂ → F} {D U : Set ℂ}
    (hD : ∀ z ∈ U, UniqueDiffWithinAt ℝ D z)
    (h : TendstoLocallyUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ 1 (u n) D)
      (iteratedFDerivWithin ℝ 1 v D) atTop U) :
    TendstoLocallyUniformlyOn (fun n ↦ fderivWithin ℝ (u n) D)
      (fderivWithin ℝ v D) atTop U := by
  let L := continuousMultilinearCurryFin1 ℝ ℂ F
  have heq (f : ℂ → F) (z : ℂ) (hz : z ∈ U) :
      L (iteratedFDerivWithin ℝ 1 f D z) = fderivWithin ℝ f D z := by
    ext a
    simp [L, iteratedFDerivWithin_one_apply (hD z hz)]
  exact ((L.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn h).congr
    (fun n z hz ↦ heq (u n) z hz)).congr_right (fun z hz ↦ heq v z hz)

/-- A pointwise limit with local eventual smoothness and bounds on all within
jets is smooth on a relative open part of a thick closed convex planar source.
In particular this applies to the closed upper half-plane. -/
theorem contDiffOn_of_local_within_jet_bounds
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D U : Set ℂ} (hD : IsClosed D) (hc : Convex ℝ D) (hd : UniqueDiffOn ℝ D)
    (ht : D ⊆ closure (interior D)) (hU : IsOpen U)
    {u : ℕ → ℂ → F} {v : ℂ → F}
    (hlim : ∀ z ∈ D ∩ U, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    (hsm : ∀ x ∈ D ∩ U, ∃ r > 0, ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (u n) (D ∩ ball x r))
    (hbd : ∀ x ∈ D ∩ U, ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop,
      ∀ z ∈ D ∩ closedBall x r, ‖iteratedFDerivWithin ℝ k (u n) D z‖ ≤ B) :
    ContDiffOn ℝ ∞ v (D ∩ U) := by
  have hj := tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
    hD hc hd ht hU hlim hsm hbd
  intro x hx
  obtain ⟨r, hr, hsr⟩ := hsm x hx
  obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.1 hU x hx.2
  let t := min r s
  have htpos : 0 < t := lt_min hr hs
  let T := D ∩ ball x t
  have hTU : T ⊆ D ∩ U := fun z hz ↦
    ⟨hz.1, hsU (ball_subset_ball (min_le_right _ _) hz.2)⟩
  have hTd : UniqueDiffOn ℝ T := hd.inter isOpen_ball
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsr
  have hshift : StrictMono (fun n : ℕ ↦ n + N) :=
    fun _ _ h ↦ Nat.add_lt_add_right h N
  have hsmT (n : ℕ) : ContDiffOn ℝ ∞ (u (n + N)) T :=
    (hN _ (Nat.le_add_left _ _)).mono
      (inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _)))
  have hseries := HasFTaylorSeriesUpToOn.of_tendstoLocallyUniformlyOn_of_convex
    (n := (∞ : ℕ∞ω)) (f := v) (q := ftaylorSeriesWithin ℝ v D)
    (fun y hy ↦ ⟨T, Subset.rfl, hc.inter (convex_ball _ _), self_mem_nhdsWithin⟩)
    (fun n ↦ (hsmT n).ftaylorSeriesWithin hTd)
    (fun k _ ↦ by
      have h := ((hj k).comp_tendsto hshift.tendsto_atTop).mono hTU
      apply h.congr
      exact fun n z hz ↦
        (iteratedFDerivWithin_inter (isOpen_ball.mem_nhds hz.2)).symm)
    (fun y hy ↦ (hlim y (hTU hy)).comp hshift.tendsto_atTop)
  exact (hseries.contDiffOn x ⟨hx.1, mem_ball_self htpos⟩).mono_of_mem_nhdsWithin (by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds x htpos)] with z hz hzb
    exact ⟨hz.1, hzb⟩)

end JainFirst.HigherConvergence
