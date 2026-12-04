module

public import JainFirst.Pairwise.CobordismFixedBoundaryIncomingFrozenPlanar

/-! A same-fibre strip has a uniform planar neighborhood on which the
graph-clear perturbation vanishes for all strip times. -/

public noncomputable section

open Set Metric Manifold TauCeti
open scoped Topology Manifold

namespace JainFirst.Pairwise

set_option autoImplicit false

/-- The uniform radius is independent of every compact factor and the
strip time, including both closed edges. -/
theorem exists_cobordismFixedBoundary_frozenPlanarTube
    {N : Type} [TopologicalSpace N] {C B H a : ℝ} {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hBH : B < H)
    (hFlat : ∀ x ≥ -C - 1, σ x = -H) {c : ℂ} (hc : c.im = σ c.re) :
    ∃ ε > (0 : ℝ), ∀ q : ℝ × CobordismFixedBoundaryAmbient N,
      dist q.2.1.1 c < ε →
      q ∉ closure (cobordismFixedBoundary_upperGraphClearWindow N C B H a) := by
  let U := cobordismFixedBoundary_incomingFrozenPlanar σ B H
  have hU : IsOpen U := isOpen_cobordismFixedBoundary_incomingFrozenPlanar hσ B H
  have hcU : c ∈ U := mem_cobordismFixedBoundary_incomingFrozenPlanar_of_le hBH hc.le
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hcU)
  exact ⟨ε,hε,fun q hq ↦ cobordismFixedBoundary_upperGraphClearWindow_avoids_frozenPlanar
    (σ := σ) hFlat (hball hq)⟩

end JainFirst.Pairwise
