module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestInteriorDisc

/-! Transport the actual interior-in-disc clearance to the original
compact selected horizontal clock. The physical radius is unchanged. -/

@[expose] public noncomputable section

open Complex Filter Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The actual closed ball in the physical open strip gives the desired
literal shifted open ball in the original compact coordinates for any
outer width no larger than that true radius. -/
theorem compact_interior_ghost_shifted_outer_clearance_of_disc_parent
    {c d : ℕ → ℂ} {r : ℕ → ℝ} {S : Set ℂ} {z : ℂ} {top : Bool}
    (h : NativePhysicalChartShape d r S) (he : h.edge = some top)
    (hcoord : Tendsto (fun n ↦ (c n-d n)/(r n : ℂ)) atTop (𝓝 z))
    (hz : 0 < z.im) (hr0 : Tendsto r atTop (𝓝 0))
    (s : ℕ → ℝ) {ρ : ℕ → ℝ}
    (hWidth : ∀ᶠ n in atTop, ρ n ≤ (z.im/2) * |r n|) :
    ∀ᶠ n in atTop, ball (c n-(s n : ℂ)) (ρ n) ⊆ (Complex.im ⁻¹' Ioo (0 : ℝ) 1) := by
  filter_upwards [native_interior_attachment_has_open_strip_ball h he hcoord hz hr0,hWidth]
    with n hBall hR w hw
  have hDist : dist (w+(s n : ℂ)) (c n) = dist w (c n-(s n : ℂ)) := by
    rw [dist_eq_norm,dist_eq_norm]
    congr 1
    ring
  have hNear : dist (w+(s n : ℂ)) (c n) ≤ (z.im/2) * |r n| :=
    hDist.le.trans ((mem_ball.1 hw).le.trans hR)
  have hIn := hBall (w+(s n : ℂ)) hNear
  change w.im ∈ Ioo (0 : ℝ) 1
  exact mem_Ioo.2 (by simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using hIn)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_interior_ghost_shifted_outer_clearance_of_disc_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_interior_ghost_shifted_outer_clearance_of_disc_parent
