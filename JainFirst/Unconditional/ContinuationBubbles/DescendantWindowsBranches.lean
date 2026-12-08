module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantWindowsNative
public import JainFirst.Unconditional.ContinuationBubbles.RescalingWindows
import all JainFirst.StripCompactnessRescaling

/-! In a boundary descendant the actual affine chart is based on the
physical edge, not on the Hofer point. Their difference is negligible
in the parent coordinate because the Hofer scale is genuinely smaller.
The signed boundary chart has the same finite parent attachment. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open StripCompactness StableExtraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

/-- Literal physical base of the signed half-plane chart. -/
def descendantBoundaryAnchor (upper : Bool) (c : ℂ) : ℂ :=
  if upper then (c.re : ℂ) + Complex.I else (c.re : ℂ)

theorem boundaryAffine_eq_descendant_signed_plane (upper : Bool) (c : ℂ) (ε : ℝ) (z : ℂ) :
    boundaryAffine upper c.re ε z =
      planeRescale (descendantBoundaryAnchor upper c) (if upper then -ε else ε) z := by
  cases upper <;>
    simp [boundaryAffine,planeRescale,descendantBoundaryAnchor,Complex.real_smul,sub_eq_add_neg]

private theorem norm_descendant_boundary_anchor_sub (upper : Bool) {c : ℂ} (hc : c ∈ complexStrip) :
    ‖descendantBoundaryAnchor upper c - c‖ = if upper then 1-c.im else c.im := by
  change c.im ∈ Icc (0 : ℝ) 1 at hc
  cases upper with
  | false =>
    have hx : descendantBoundaryAnchor false c - c = (-(c.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [descendantBoundaryAnchor]
    rw [hx,norm_mul,norm_neg,norm_real,norm_I,mul_one,Real.norm_eq_abs,abs_of_nonneg hc.1]
    rfl
  | true =>
    have hx : descendantBoundaryAnchor true c - c = ((1-c.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [descendantBoundaryAnchor]
    rw [hx,norm_mul,norm_real,norm_I,mul_one,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 hc.2)]
    rfl

/-- The boundary anchor determined by the physical strip has the same
parent attachment as the Hofer centre. This also returns the signed
relative scale used in the separated footprint estimate. -/
theorem descendant_boundary_anchor_attachment (upper : Bool)
    {a c : ℕ → ℂ} {r ε : ℕ → ℝ} (hr : ∀ n, r n ≠ 0)
    (hc : ∀ n, c n ∈ complexStrip) (hε : ∀ n, 0 < ε n) {p : ℂ} {b : ℝ}
    (hAtt : Tendsto (fun n ↦ (c n-a n)/(r n : ℂ)) atTop (𝓝 p))
    (hRel : Tendsto (fun n ↦ ε n/|r n|) atTop (𝓝 0))
    (hDist : Tendsto (fun n ↦ (if upper then 1-(c n).im else (c n).im)/ε n) atTop (𝓝 b)) :
    Tendsto (fun n ↦ (descendantBoundaryAnchor upper (c n)-a n)/(r n : ℂ)) atTop (𝓝 p) ∧
    Tendsto (fun n ↦ (if upper then -ε n else ε n)/r n) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun n ↦ (descendantBoundaryAnchor upper (c n)-c n)/(r n : ℂ))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have hNorm : Tendsto (fun n ↦ (ε n / |r n|) *
        ((if upper then 1-(c n).im else (c n).im) / ε n)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hRel.mul hDist
    refine hNorm.congr fun n ↦ ?_
    rw [norm_div,norm_descendant_boundary_anchor_sub upper (hc n),norm_real,Real.norm_eq_abs]
    field_simp [(hε n).ne',abs_ne_zero.2 (hr n)]
  constructor
  · have hSum := h₀.add hAtt
    rw [zero_add] at hSum
    refine hSum.congr fun n ↦ ?_
    rw [← add_div]
    congr 1
    ring
  · apply tendsto_zero_iff_norm_tendsto_zero.2
    refine hRel.congr fun n ↦ ?_
    rw [Real.norm_eq_abs,abs_div]
    cases upper <;> simp [abs_of_pos (hε n)]

/-- Every selected true boundary child window uses the original strip
side and separates from the trimmed parent on the same sequence. -/
theorem descendant_boundary_separated_windows (upper : Bool)
    {a c : ℕ → ℂ} {r ε R : ℕ → ℝ} (hr : ∀ n, r n ≠ 0)
    (hc : ∀ n, c n ∈ complexStrip) (hε : ∀ n, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hR : Tendsto R atTop atTop)
    {p : ℂ} {b : ℝ}
    (hAtt : Tendsto (fun n ↦ (c n-a n)/(r n : ℂ)) atTop (𝓝 p))
    (hRel : Tendsto (fun n ↦ ε n/|r n|) atTop (𝓝 0))
    (hDist : Tendsto (fun n ↦ (if upper then 1-(c n).im else (c n).im)/ε n) atTop (𝓝 b))
    {A : Set ℂ} {δ : ℝ} (hδ : 0 < δ) (hA : Disjoint A (ball p δ)) (L : ℝ) :
    ∀ᶠ n in atTop,
      MapsTo (boundaryAffine upper (c n).re (ε n)) (boundaryHalfPlane ∩ closedBall 0 L) complexStrip ∧
      Disjoint (ContinuationBubbles.affineFootprint (a n) (r n) A)
        (boundaryAffine upper (c n).re (ε n) '' (boundaryHalfPlane ∩ closedBall 0 L)) := by
  obtain ⟨hAnchor,hSigned⟩ := descendant_boundary_anchor_attachment upper hr hc hε hAtt hRel hDist
  have hB : Bornology.IsBounded (boundaryHalfPlane ∩ closedBall (0 : ℂ) L) :=
    isBounded_closedBall.subset inter_subset_right
  have hSep := affineFootprint_disjoint_child_eventually hδ hA hB
    (Eventually.of_forall hr) hAnchor hSigned
  filter_upwards [hSep,boundaryAffine_hofer_windows upper hc hε hε₀ hR hDist L] with n hn hw
  refine ⟨fun z hz ↦ (hw z hz).1,?_⟩
  have he : boundaryAffine upper (c n).re (ε n) '' (boundaryHalfPlane ∩ closedBall 0 L) =
      ContinuationBubbles.affineFootprint (descendantBoundaryAnchor upper (c n))
        (if upper then -ε n else ε n) (boundaryHalfPlane ∩ closedBall 0 L) := by
    unfold ContinuationBubbles.affineFootprint
    apply congrArg (fun f : ℂ → ℂ ↦ f '' (boundaryHalfPlane ∩ closedBall 0 L))
    funext z
    rw [boundaryAffine_eq_descendant_signed_plane,planeRescale,Complex.real_smul]
  rwa [he]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.boundaryAffine_eq_descendant_signed_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.boundaryAffine_eq_descendant_signed_plane

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.descendant_boundary_anchor_attachment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.descendant_boundary_anchor_attachment

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.descendant_boundary_separated_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.descendant_boundary_separated_windows
