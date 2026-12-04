module

public import JainFirst.Pairwise.PlanarOpenMappingBarrier

/-! A planar projection that is holomorphic near a test graph cannot meet
an open window only in that graph, unless its connected-source projection
is constant. Holomorphicity away from the test graph is not required. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace JainFirst.Pairwise

set_option autoImplicit false

/-- A graph over the real coordinate contains no neighborhood, without any
smoothness assumption on its defining function. -/
theorem cobordismFixedBoundary_heightGraph_not_mem_nhds
    (σ : ℝ → ℝ) (c : ℂ) : {w : ℂ | w.im = σ w.re} ∉ 𝓝 c := by
  intro h
  have hc : c.im = σ c.re := mem_of_mem_nhds h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h
  let w : ℂ := c + ⟨0, r / 2⟩
  have hw : w ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm, show w - c = ⟨0, r / 2⟩ by simp [w]]
    have hm : (⟨0, r / 2⟩ : ℂ) = (r / 2 : ℝ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hm, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  have hg : w.im = σ w.re := hball hw
  change (c + ⟨0, r / 2⟩ : ℂ).im = σ (c + ⟨0, r / 2⟩ : ℂ).re at hg
  simp only [Complex.add_im, Complex.add_re, add_zero] at hg
  linarith

/-- From any visit to the window, obtain an actual visit disjoint from the
whole test graph. It suffices that the projection is locally holomorphic
at the points of the test graph. -/
theorem cobordismFixedBoundary_exists_planarVisit_off_heightGraph
    {f : ℂ → ℂ} {O W : Set ℂ} (hO : IsOpen O) (hconn : IsPreconnected O)
    (hf : ContinuousOn f O) (hW : IsOpen W) (σ : ℝ → ℝ)
    (hHit : ∃ z ∈ O, f z ∈ W) (hDifferent : ∃ a ∈ O, ∃ b ∈ O, f a ≠ f b)
    (hA : ∀ z ∈ O, (f z).im = σ (f z).re → AnalyticAt ℂ f z) :
    ∃ z ∈ O, f z ∈ W ∧ (f z).im ≠ σ (f z).re := by
  obtain ⟨z, hz, hzW⟩ := hHit
  by_cases hzGraph : (f z).im = σ (f z).re
  · have hnotConst : ∃ a ∈ O, f a ≠ f z := by
      obtain ⟨a, ha, b, hb, hab⟩ := hDifferent
      by_cases he : f a = f z
      · exact ⟨b, hb, fun hbz ↦ hab (he.trans hbz.symm)⟩
      · exact ⟨a, ha, he⟩
    have him := PlanarBarrier.image_mem_nhds_of_analytic_fiber_on hO hconn hf
      (show f z ∈ f '' O from ⟨z, hz, rfl⟩) hnotConst
      (fun a ha haz ↦ hA a ha (by rw [haz]; exact hzGraph))
    by_contra hNo
    push Not at hNo
    apply cobordismFixedBoundary_heightGraph_not_mem_nhds σ (f z)
    refine mem_of_superset (inter_mem him (hW.mem_nhds hzW)) ?_
    rintro w ⟨⟨a, ha, rfl⟩, hw⟩
    exact hNo a ha hw
  · exact ⟨z, hz, hzW, hzGraph⟩

end JainFirst.Pairwise
