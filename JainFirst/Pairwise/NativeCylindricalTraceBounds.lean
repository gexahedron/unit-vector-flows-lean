module

public import JainFirst.Pairwise.NativeCylindricalTrace
public import JainFirst.Pairwise.PlaneHandlePlanarBound

/-! A compact planar window for the complete cylindrical trace. -/

@[expose] public noncomputable section

open Set Topology TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

/-- The nonpolar trace and its full polar caps lie in one horizontal band. -/
theorem cylindricalTrace_planar_im_bounded {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ p : ℂ × (UnitSphere × UnitSphere),
      p ∈ cylindricalTrace hR → |p.1.im| ≤ B := by
  obtain ⟨B, hB, h⟩ := planeHandle_planar_im_bounded hR hsmall
  obtain ⟨C, hC, h'⟩ := horizontalPlanarSphereArc_im_bounded hR
  refine ⟨max B C, lt_of_lt_of_le hB (le_max_left _ _), fun p hp => ?_⟩
  rcases hp with ⟨⟨a, v⟩, rfl⟩ | ⟨⟨⟨q, b⟩, rfl⟩, _⟩
  · exact (h a.val a.property).trans (le_max_left _ _)
  · exact (h' q).trans (le_max_right _ _)

/-- Outside a compact planar window, every point of the trace belongs to
one of the two regions in the horizontal cylindrical-end formulas. -/
theorem cylindricalTrace_compact_planar_window {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) (C : ℝ) :
    ∃ K : Set ℂ, IsCompact K ∧ ∀ p : ℂ × (UnitSphere × UnitSphere),
      p ∈ cylindricalTrace hR → p.1 ∉ K → p.1.re < -C ∨ C < p.1.re := by
  obtain ⟨B, _, hB⟩ := cylindricalTrace_planar_im_bounded hR hsmall
  refine ⟨Metric.closedBall 0 (C + B), isCompact_closedBall _ _, fun p hp hK => ?_⟩
  by_cases hl : p.1.re < -C
  · exact Or.inl hl
  by_cases hr : C < p.1.re
  · exact Or.inr hr
  exfalso
  apply hK
  have hre : |p.1.re| ≤ C := abs_le.mpr ⟨le_of_not_gt hl, le_of_not_gt hr⟩
  have hn : ‖p.1‖ ≤ C + B :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hre (hB p hp))
  simpa only [Metric.mem_closedBall, dist_zero_right] using hn

end JainFirst.Pairwise.GraphTrace
