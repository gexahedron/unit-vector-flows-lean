module

public import JainFirst.Pairwise.PlaneHandle
public import JainFirst.Pairwise.NativeEdgePolarCompletion

/-! The reduced trace is the unchanged meridian product near either pole. -/

@[expose] public noncomputable section

open Set Topology TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

/-- The surgery core lies strictly inside the middle latitude band. -/
theorem abs_height_le_of_mem_planeHandleCore {b : heightDomain × Circle}
    (hb : b ∈ planeHandleCore) : |(b.1 : ℝ)| ≤ (1 : ℝ) / 4 := by
  obtain ⟨w, rfl⟩ := hb
  change |w.val.im / 2| ≤ (1 : ℝ) / 4
  have hw : ‖w.val‖ ≤ (1 : ℝ) / 2 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using w.property
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [Complex.abs_im_le_norm w.val]

/-- A latitude outside the central quarter band misses the surgery core. -/
theorem not_mem_planeHandleCore_of_height_large {b : heightDomain × Circle}
    (hb : (1 : ℝ) / 4 < |(b.1 : ℝ)|) : b ∉ planeHandleCore := by
  intro hcore
  exact (not_le_of_gt hb) (abs_height_le_of_mem_planeHandleCore hcore)

/-- Near either pole the whole reduced trace is exactly the original
meridian product, with its original planar parameter. -/
theorem mem_planeHandle_iff_meridian_of_height_large {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < (1 : ℝ) / 2) (p : ℂ × (heightDomain × Circle))
    (hp : (1 : ℝ) / 4 < |(p.2.1 : ℝ)|) :
    p ∈ planeHandle hR ↔ p ∈ range (meridianTraceProduct R) := by
  rw [mem_planeHandle_outside_core_iff hR hsmall
    (not_mem_planeHandleCore_of_height_large hp)]
  constructor
  · rintro (⟨⟨q, u⟩, he⟩ | he)
    · have hheight : (p.2.1 : ℝ) = 0 := by
        simpa [equatorTraceProduct, surgeryEquator] using
          (congrArg (fun z : ℂ × (heightDomain × Circle) => (z.2.1 : ℝ)) he).symm
      rw [hheight, abs_zero] at hp
      norm_num at hp
    · exact he
  · exact Or.inr

/-- Membership in the meridian product separates into its two literal factors. -/
theorem mem_range_meridianTraceProduct_iff (R : ℝ)
    (p : ℂ × (heightDomain × Circle)) :
    p ∈ range (meridianTraceProduct R) ↔
      p.1 ∈ range (horizontalPlanarArc R 1 horizontalTraceRotation) ∧ p.2.2 = -1 := by
  constructor
  · rintro ⟨⟨q, h⟩, rfl⟩
    exact ⟨⟨q, rfl⟩, rfl⟩
  · rintro ⟨⟨q, hq⟩, hu⟩
    exact ⟨(q, p.2.1), Prod.ext hq (Prod.ext rfl hu.symm)⟩

/-- The exterior trace is a product of the original planar arc with the
relative-longitude minus-one locus. -/
theorem mem_planeHandle_iff_polar_product_of_height_large {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < (1 : ℝ) / 2) (p : ℂ × (heightDomain × Circle))
    (hp : (1 : ℝ) / 4 < |(p.2.1 : ℝ)|) :
    p ∈ planeHandle hR ↔
      p.1 ∈ range (horizontalPlanarArc R 1 horizontalTraceRotation) ∧ p.2.2 = -1 := by
  rw [mem_planeHandle_iff_meridian_of_height_large hR hsmall p hp,
    mem_range_meridianTraceProduct_iff]

end JainFirst.Pairwise.GraphTrace
