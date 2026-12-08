module

public import JainFirst.Unconditional.ContinuationLevelClass.InteriorLeafCapComparison
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Tactic.Ring

/-! The original normalized maps of a spherical leaf enter one small
convex chart on a true, full annular shell. This follows from fixed
compact convergence and the actual sphere's marked tail. -/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000

/-- The cap can be forced in an arbitrarily small target ball while
retaining the actual chart and its entire convex support. The outer
shell width is fixed in the true rescaled coordinate, never a
truncation parameter substituted for the original scale. -/
theorem exists_native_leaf_shell_in_small_chart
    {M V : Type*} [MetricSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : C(OnePoint ℂ,M)) (f : ℕ → ℂ → M)
    (hF : TendstoLocallyUniformlyOn f (fun z : ℂ ↦ g z) atTop univ)
    (ψ : OpenPartialHomeomorph M V) (hp : g OnePoint.infty ∈ ψ.source)
    (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R δ : ℝ), max A 0 < R ∧ 0 < δ ∧
      ball (ψ (g OnePoint.infty)) δ ⊆ ψ.target ∧
      ψ.symm '' ball (ψ (g OnePoint.infty)) δ ⊆ ball (g OnePoint.infty) ε ∧
      (∀ z : ℂ, R ≤ ‖z‖ → dist (g z) (g OnePoint.infty) < ε) ∧
      ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ∈ Icc R (4*R) →
        f n z ∈ ψ.source ∧ ψ (f n z) ∈ ball (ψ (g OnePoint.infty)) δ := by
  let p := g OnePoint.infty
  have hp' : ψ p ∈ ψ.target := ψ.map_source hp
  have hC : ψ.symm ⁻¹' ball p ε ∈ 𝓝 (ψ p) := by
    apply (ψ.continuousAt_symm hp').preimage_mem_nhds
    rw [ψ.left_inv hp]
    exact ball_mem_nhds p hε
  obtain ⟨δ,hδ,hδS⟩ := Metric.mem_nhds_iff.1 (inter_mem (ψ.open_target.mem_nhds hp') hC)
  have hTarget : ball (ψ p) δ ⊆ ψ.target := fun _ hx ↦ (hδS hx).1
  have hImage : ψ.symm '' ball (ψ p) δ ⊆ ball p ε := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hδS hx).2
  have hψ : ψ.source ∩ ψ ⁻¹' ball (ψ p) δ ∈ 𝓝 p := by
    refine inter_mem (ψ.open_source.mem_nhds hp) ?_
    exact (ψ.continuousAt hp).preimage_mem_nhds (ball_mem_nhds _ hδ)
  obtain ⟨η,hη,hηS⟩ := Metric.mem_nhds_iff.1 hψ
  let e := min (η/2) ε
  have he : 0 < e := lt_min (half_pos hη) hε
  obtain ⟨R,hR,hTail⟩ := native_sphere_exists_mark_tail_radius g A he
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0:ℂ) (4*R))).1 (hF.mono (subset_univ _))
  refine ⟨R,δ,hR,hδ,hTarget,hImage,
    fun z hz ↦ (hTail z hz).trans_le (min_le_right _ _),?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU (η/2) (half_pos hη)] with n hn z hz
  have hN := hn z (mem_closedBall_zero_iff.2 hz.2)
  have hG := (hTail z hz.1).trans_le (min_le_left _ _)
  apply hηS
  apply mem_ball.2
  calc
    dist (f n z) p ≤ dist (f n z) (g z) + dist (g z) p := dist_triangle _ _ _
    _ < η/2 + η/2 := add_lt_add (by simpa only [dist_comm] using hN) hG
    _ = η := by ring

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_native_leaf_shell_in_small_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_native_leaf_shell_in_small_chart
