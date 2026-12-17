module

public import JainFirst.StripBubbleBoundaryWitness
public import JainFirst.HigherJetFixedTransport
public import JainFirst.HigherJetChartChanges
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Uniform local chart-jet bounds from actual boundary convergence

The compact source window is chosen before the derivative order. Smoothness of
the limiting map makes its within jets bounded there, while uniform convergence
on that window gives an eventual bound for the actual rescaled maps.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Joint value convergence and eventual smoothness on a local source window give
one common chart window before the derivative order. -/
theorem exists_eventual_local_smooth_chart_window {S : Set ℂ} {x : ℂ} {m p : M}
    (hmp : m ∈ (extChartAt I p).source) {u : ℕ → ℂ → M}
    (hu : ∃ R > 0, ∀ᶠ n in atTop,
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (u n) (S ∩ ball x R))
    (hlim : Tendsto (fun q : ℕ × ℂ ↦ u q.1 q.2) (atTop ×ˢ 𝓝[S] x) (𝓝 m)) :
    ∃ r > 0, ∀ᶠ n in atTop,
      MapsTo (u n) (S ∩ ball x r) (extChartAt I p).source ∧
      ContDiffOn ℝ ∞ (extChartAt I p ∘ u n) (S ∩ ball x r) := by
  let χ := extChartAt I p
  have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ χ χ.source := by
    simpa only [χ, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := p))
  obtain ⟨P, hP, V, hV, hnear⟩ := eventually_prod_iff.1
    (hlim.eventually ((isOpen_extChartAt_source p).mem_nhds hmp))
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhdsWithin_iff.1 hV
  obtain ⟨R, hR, hsm⟩ := hu
  let ρ := min R r
  have hρ : 0 < ρ := lt_min hR hr
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hP, hsm] with n hn hsn
  have hm : MapsTo (u n) (S ∩ ball x ρ) χ.source :=
    fun z hz ↦ hnear hn (hrV ⟨ball_subset_ball (min_le_right R r) hz.2, hz.1⟩)
  refine ⟨hm, contMDiffOn_iff_contDiffOn.1 (hχ.comp ?_ hm)⟩
  exact hsn.mono (inter_subset_inter_right _ (ball_subset_ball (min_le_left R r)))

/-- Actual canonical-chart convergence of every within jet gives local all-order
bounds on one fixed closed half-plane window. No bounds are assumed for the sequence. -/
theorem exists_local_chart_jets_of_convergence_on {S : Set ℂ}
    (hS : IsClosed S) (hSd : UniqueDiffOn ℝ S) {x : ℂ} (hx : x ∈ S)
    {p : M} {u : ℕ → ℂ → M} {v : ℂ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v S)
    (hp : v x ∈ (extChartAt I p).source)
    (hjets : ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) S)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) S) atTop
      (S ∩ v ⁻¹' (extChartAt I p).source)) :
    ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop,
      ∀ z ∈ S ∩ closedBall x r,
        ‖iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) S z‖ ≤ B := by
  let χ := extChartAt I p
  have hnear : v ⁻¹' χ.source ∈ 𝓝[S] x :=
    (hv.continuousOn x hx).tendsto.eventually
      ((isOpen_extChartAt_source p).mem_nhds hp)
  obtain ⟨R, hR, hRnear⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  let D := S ∩ ball x R
  let K := S ∩ closedBall x (R / 2)
  have hKD : K ⊆ D := fun z hz ↦
    ⟨hz.1, closedBall_subset_ball (half_lt_self hR) hz.2⟩
  have hm : MapsTo v D χ.source := fun z hz ↦ hRnear ⟨hz.2, hz.1⟩
  have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ χ χ.source := by
    simpa only [χ, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := p))
  have hf : ContDiffOn ℝ ∞ (χ ∘ v) D := contMDiffOn_iff_contDiffOn.1
    (hχ.comp (hv.mono inter_subset_left) hm)
  have hD : UniqueDiffOn ℝ D := hSd.inter isOpen_ball
  have hK : IsCompact K := (isCompact_closedBall x (R / 2)).of_isClosed_subset
    (hS.inter isClosed_closedBall)
    inter_subset_right
  have hKS : K ⊆ S ∩ v ⁻¹' χ.source :=
    fun z hz ↦ ⟨hz.1, hm (hKD hz)⟩
  refine ⟨R / 2, half_pos hR, fun k ↦ ?_⟩
  have hc : ContinuousOn (iteratedFDerivWithin ℝ k (χ ∘ v) S) K := by
    apply ((hf.continuousOn_iteratedFDerivWithin (by simp) hD).mono hKD).congr
    intro z hz
    rw [iteratedFDerivWithin_inter_open isOpen_ball (hKD hz).2]
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    ((hjets k).mono hKS)
  refine ⟨B + 1, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU 1 zero_lt_one] with n hn z hz
  have ht := norm_le_norm_add_norm_sub
    (iteratedFDerivWithin ℝ k (χ ∘ v) S z)
    (iteratedFDerivWithin ℝ k (χ ∘ u n) S z)
  rw [← dist_eq_norm] at ht
  exact ht.trans (add_le_add (hB z hz) (hn z hz).le)


/-- The closed half-plane specialization of local canonical jet bounds. -/
theorem exists_local_chart_jets_of_convergence {x : ℂ} (hx : x ∈ boundaryHalfPlane)
    {p : M} {u : ℕ → ℂ → M} {v : ℂ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v boundaryHalfPlane)
    (hp : v x ∈ (extChartAt I p).source)
    (hjets : ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) boundaryHalfPlane)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) boundaryHalfPlane) atTop
      (boundaryHalfPlane ∩ v ⁻¹' (extChartAt I p).source)) :
    ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop,
      ∀ z ∈ boundaryHalfPlane ∩ closedBall x r,
        ‖iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) boundaryHalfPlane z‖ ≤ B := by
  exact exists_local_chart_jets_of_convergence_on
    (isClosed_le continuous_const continuous_im) (uniqueDiffOn_setOfPred_le_im 0)
    hx hv hp hjets

end JainFirst.StripCompactness
