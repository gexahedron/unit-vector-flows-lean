module

public import JainFirst.Unconditional.ContinuationLevelClass.InteriorAmbientSphereComparison
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorCapScaleHomotopy
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.Ring

/-! Compare the one cap cut in a positively oriented physical rectangle
to the actual signed normalization, and then to the same genuine
fixed spherical leaf. The comparison preserves its marked infinity. -/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- For the cap of any sufficiently late original map, the true
rescaling multiplier may be negative, but is never zero. A fixed
finite core and the entire small mark collar give an actual sphere
homotopy, not a charge- or degree-only argument. -/
theorem native_leaf_cap_homotopic_from_original_core
    {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lo hi K : Set M} (ret : SquareNeighborhoodRetracts M E lo hi) (hK : IsCompact K)
    (g : C(OnePoint ℂ,M)) (hg : range g ⊆ K)
    (f : ℕ → ℂ → M) (hF : TendstoLocallyUniformlyOn f (fun z : ℂ ↦ g z) atTop univ) :
    ∃ ε > 0, ∀ {R : ℝ},
      (∀ z : ℂ, R < ‖z‖ → dist (g z) (g OnePoint.infty) < ε) →
      ∀ᶠ n in atTop, ∀ (cap : C(OnePoint ℂ,M)) (α : ℂ), range cap ⊆ K → α ≠ 0 →
        cap OnePoint.infty = g OnePoint.infty →
        (∀ z : ℂ, ‖z‖ ≤ R → cap (α*z) = f n z) →
        (∀ z : ℂ, R < ‖z‖ → dist (cap (α*z)) (g OnePoint.infty) < ε) →
        cap.Homotopic g := by
  obtain ⟨ε₀,hε,hCompare⟩ := exists_uniform_ambient_homotopy_on_compact (X := OnePoint ℂ) ret hK
  refine ⟨ε₀/2,half_pos hε,?_⟩
  intro R hgTail
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0:ℂ) R)).1 (hF.mono (subset_univ _))
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU ε₀ hε] with n hn
  intro cap α hCap hα hInf hCore hTail
  obtain ⟨w,⟨Hcap,_⟩,hWInf',hW⟩ := exists_native_sphere_signed_scale_homotopy cap α hα
  have hWInf : w OnePoint.infty = g OnePoint.infty := hWInf'.trans hInf
  have hCapW : cap.Homotopic w := ⟨Hcap⟩
  have hwK : range w ⊆ K := by
    rintro _ ⟨z,rfl⟩
    induction z using OnePoint.rec with
    | infty => rw [hWInf]; exact hg ⟨OnePoint.infty,rfl⟩
    | coe z => rw [hW]; exact hCap ⟨(α*z:ℂ),rfl⟩
  have hDist (z : OnePoint ℂ) : dist (w z) (g z) < ε₀ := by
    induction z using OnePoint.rec with
    | infty => simpa only [hWInf,dist_self] using hε
    | coe z =>
      rw [hW]
      by_cases hz : ‖z‖ ≤ R
      · rw [hCore z hz,dist_comm]
        exact hn z (mem_closedBall_zero_iff.2 hz)
      · have hz' := lt_of_not_ge hz
        calc
          _ ≤ dist (cap (α*z)) (g OnePoint.infty) +
              dist (g OnePoint.infty) (g (z:OnePoint ℂ)) := dist_triangle _ _ _
          _ < ε₀/2+ε₀/2 := add_lt_add (hTail z hz') (by
            rw [dist_comm]
            exact hgTail z hz')
          _ = ε₀ := by ring
  obtain ⟨H,_⟩ := hCompare w g hwK hg hDist
  exact hCapW.trans ⟨H⟩

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.native_leaf_cap_homotopic_from_original_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.native_leaf_cap_homotopic_from_original_core
