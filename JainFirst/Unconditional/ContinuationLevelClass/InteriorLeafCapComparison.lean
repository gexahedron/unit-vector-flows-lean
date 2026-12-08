module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A literal finite core and the same marked tail control a capped sphere

For a spherical leaf, the actual rescaled maps converge on every
compact finite-source test. Choose the cap radius after the tolerance
and the genuine marked infinity of the limiting sphere. Then the
compact test and one small marked outer region together control every
point of the one-point compactification. This does not assume interior
uniform convergence through a descendant's puncture.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000

/-- Continuity of the already selected sphere at its actual marked
infinity gives a uniform metric tail beyond a genuine finite radius.
Any supplied lower bound is retained. -/
theorem native_sphere_exists_mark_tail_radius
    {M : Type*} [MetricSpace M] (g : C(OnePoint ℂ,M)) (A : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ R > max A 0, ∀ z : ℂ, R ≤ ‖z‖ →
      dist (g z) (g OnePoint.infty) < η := by
  have hc : Tendsto (fun z : ℂ ↦ g (z : OnePoint ℂ)) (cocompact ℂ)
      (𝓝 (g OnePoint.infty)) := by
    rw [← coclosedCompact_eq_cocompact]
    exact g.continuous.continuousAt.tendsto.comp OnePoint.tendsto_coe_infty
  have hP : {z : ℂ | dist (g (z : OnePoint ℂ)) (g OnePoint.infty) < η} ∈
      cocompact ℂ := hc.eventually (Metric.ball_mem_nhds _ hη)
  obtain ⟨r,hr⟩ := (Metric.mem_cocompact_iff_closedBall_compl_subset (0:ℂ)).1 hP
  refine ⟨max r (max A 0) + 1,by linarith [le_max_right r (max A 0)],?_⟩
  intro z hz
  apply hr
  rw [mem_compl_iff,mem_closedBall_zero_iff,not_le]
  exact lt_of_lt_of_le (by linarith [le_max_left r (max A 0)]) hz

/-- Exact same-scale rescaled convergence on a fixed core, together
with a cap taking values near the identical infinity mark outside it,
gives one uniform estimate on the entire capped sphere. The cap
need not be the original rescaling near the truncation circle.
No finite punctures are silently filled in the convergence premise. -/
theorem native_capped_sphere_uniform_lt_of_core_tail
    {M : Type*} [MetricSpace M] {R ε : ℝ} (hε : 0 < ε)
    (g : C(OnePoint ℂ,M)) (f : ℕ → ℂ → M)
    (cap : ℕ → C(OnePoint ℂ,M))
    (hConv : TendstoLocallyUniformlyOn f (fun z : ℂ ↦ g z) atTop (closedBall 0 R))
    (hCore : ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ R → cap n z = f n z)
    (hTail : ∀ᶠ n in atTop, ∀ z : ℂ, R < ‖z‖ →
      dist (cap n z) (g OnePoint.infty) < ε/2)
    (hg : ∀ z : ℂ, R < ‖z‖ → dist (g z) (g OnePoint.infty) < ε/2)
    (hInf : ∀ᶠ n in atTop, cap n OnePoint.infty = g OnePoint.infty) :
    ∀ᶠ n in atTop, ∀ z : OnePoint ℂ, dist (cap n z) (g z) < ε := by
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0:ℂ) R)).1 hConv
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU ε hε,hCore,hTail,hInf]
    with n hU' hC hT hI z
  induction z using OnePoint.rec with
  | infty => simpa only [hI,dist_self] using hε
  | coe z =>
      by_cases hz : ‖z‖ ≤ R
      · rw [hC z hz,dist_comm]
        exact hU' z (mem_closedBall_zero_iff.2 hz)
      · have hz' := lt_of_not_ge hz
        calc
          dist (cap n (z:OnePoint ℂ)) (g (z:OnePoint ℂ)) ≤
              dist (cap n (z:OnePoint ℂ)) (g OnePoint.infty) +
                dist (g OnePoint.infty) (g (z:OnePoint ℂ)) := dist_triangle _ _ _
          _ < ε/2+ε/2 := add_lt_add (hT z hz') (by rw [dist_comm]; exact hg z hz')
          _ = ε := by ring

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.native_sphere_exists_mark_tail_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.native_sphere_exists_mark_tail_radius
/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.native_capped_sphere_uniform_lt_of_core_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.native_capped_sphere_uniform_lt_of_core_tail
