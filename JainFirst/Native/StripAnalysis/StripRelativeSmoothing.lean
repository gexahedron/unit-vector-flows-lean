module

public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.MetricSpace.Thickening

/-! Relative smoothing with a uniform margin inside an open coefficient domain. -/

public noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous map with range in a compact subset of an open set can be
smoothed while fixing any closed set on whose neighborhood it is already
smooth. The smooth map still takes all its values in the same open set. -/
theorem exists_contDiff_mapsTo_open_eqOn_of_compactRange
    (f : E → F) (hf : Continuous f) {K Ω : Set F} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hfK : range f ⊆ K) (hKΩ : K ⊆ Ω) {S U : Set E} (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S)
    (hfU : ContDiffOn ℝ ∞ f U) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ (∀ x, g x ∈ Ω) ∧ EqOn g f S := by
  obtain ⟨ε, hε, hΩε⟩ := hK.exists_thickening_subset_open hΩ hKΩ
  obtain ⟨g, hg, hclose, hEq, _⟩ := hf.exists_contDiff_approx_and_eqOn (⊤ : ℕ∞)
    continuous_const (fun _ ↦ hε) hS hU hfU
  exact ⟨g, hg, fun x ↦ hΩε (mem_thickening_iff.2
    ⟨f x, hfK (mem_range_self x), hclose x⟩), hEq⟩

end JainFirst.Native.StripAnalysis

