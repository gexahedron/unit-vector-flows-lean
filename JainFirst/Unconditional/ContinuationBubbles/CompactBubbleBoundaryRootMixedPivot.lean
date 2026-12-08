module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualMixed
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActualSmallerProbe

/-! Exact geometry for an original planar component rooted at a compact
strip edge. The signed boundary lens is centred at the true projection
of the sphere, not at a fictitious boundary point on the old chart. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

/-- The compact signed source projection is the same literal physical
projection used by the general clearance-scale geometry. -/
theorem compact_boundary_root_mixed_projection_eq
    (top : Bool) (p : R2) (hp : p.2 = if top then 1 else 0)
    (s : ℕ → ℝ) (c : ℕ → ℂ) (n : ℕ) :
    (s n : ℂ) + LInv (boundarySourceAffine top p
      (compactSignedNeckCenter top p (c n))) = cylindricalComparableCentre top s c n := by
  have h := compactSignedNeck_boundaryAffine top hp (c n) (1 : ℝ) (0 : ℂ)
  have he : boundarySourceAffine top p (compactSignedNeckCenter top p (c n)) =
      Complex.equivRealProdCLM (((c n).re : ℂ) + if top then Complex.I else 0) := by
    cases top <;> simpa [StableExtraction.planeRescale,boundaryAffine] using h
  rw [cylindricalComparableCentre,he,Complex.equivRealProdCLM.symm_apply_apply]

/-- On the exact clearance scale, the projected boundary pivot has
signed normalized offset ±I relative to the unchanged sphere centre. -/
theorem compact_boundary_root_mixed_pivot_at_clearance
    (top : Bool) (p : R2) (hp : p.2 = if top then 1 else 0)
    (s : ℕ → ℝ) {c : ℕ → ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hD : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n)) :
    Tendsto (fun n ↦ (((s n : ℂ) + LInv (boundarySourceAffine top p
      (compactSignedNeckCenter top p (c n)))) - ((s n : ℂ)+c n))/(d n:ℂ))
      atTop (𝓝 (if top then Complex.I else -Complex.I)) := by
  simpa only [compact_boundary_root_mixed_projection_eq top p hp s c] using
    cylindrical_comparable_disc_offset top s hd hD

/-- At every strictly wider gap the same physical projection is
negligible at that gap width. This uses the literal clearance. -/
theorem compact_boundary_root_mixed_pivot_above_clearance
    (top : Bool) (p : R2) (hp : p.2 = if top then 1 else 0)
    (s : ℕ → ℝ) {c : ℕ → ℂ} {d r : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hD : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n))
    (hRatio : Tendsto (fun n ↦ d n/r n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (((s n : ℂ) + LInv (boundarySourceAffine top p
      (compactSignedNeckCenter top p (c n)))) - ((s n : ℂ)+c n))/(r n:ℂ))
      atTop (𝓝 0) := by
  have h := compact_boundary_root_mixed_pivot_at_clearance top p hp s hd hD
  have hR : Tendsto (fun n ↦ (d n:ℂ)/(r n:ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero, Complex.ofReal_div] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hRatio
  have hM := h.mul hR
  rw [mul_zero] at hM
  refine hM.congr fun n ↦ ?_
  rw [div_mul_div_comm,mul_comm (d n:ℂ) (r n:ℂ),
    mul_div_mul_right _ _ (Complex.ofReal_ne_zero.2 (hd n).ne')]

/-- The smaller physical plane window uses a fixed fraction of the
actual height, so it lies inside the open strip even though its frozen
root is on the physical boundary. -/
theorem compact_boundary_root_mixed_inner_ball_open
    (top : Bool) {c : ℕ → ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hd₀ : Tendsto d atTop (𝓝 0))
    (hD : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n)) :
    ∀ᶠ n in atTop, ball (c n) (d n/4) ⊆ OpenC := by
  filter_upwards [hD,hd₀.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with n he hn z hz
  have hh : ‖z-c n‖ < d n := by
    have hh := mem_ball.1 hz
    rw [dist_eq_norm] at hh
    exact hh.trans (by linarith [hd n])
  have hi := (Complex.abs_im_le_norm (z-c n)).trans_lt hh
  rw [Complex.sub_im] at hi
  have hp := abs_lt.1 hi
  change z.im ∈ Ioo (0 : ℝ) 1
  cases top <;> simp [cylindricalSphereClearance] at he <;> constructor <;> linarith

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_projection_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_projection_eq

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_pivot_at_clearance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_pivot_at_clearance

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_pivot_above_clearance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_pivot_above_clearance

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_inner_ball_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_inner_ball_open
