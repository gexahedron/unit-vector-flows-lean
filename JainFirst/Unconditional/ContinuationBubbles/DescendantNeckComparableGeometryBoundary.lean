module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckComparableGeometry
import all JainFirst.StripCompactnessRescaling

/-! A comparable boundary chart can change its anchor by a comparable
amount. The actual finite inner attachment is therefore not its raw
Hofer-centre readback: it includes the literal edge correction and the
upper rotation. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

/-- Exact original finite coordinate in a comparable half-plane chart.
On the upper edge the real scale changes sign; for either edge the
finite normal correction is the nonnegative strip distance times I. -/
theorem comparable_neck_boundary_inner_offset
    (upper : Bool) (inner c : ℂ) {ε : ℝ} (hε : ε ≠ 0) :
    (inner-descendantBoundaryAnchor upper c)/((if upper then -ε else ε : ℝ) : ℂ) =
      (if upper then -((inner-c)/(ε : ℂ)) else (inner-c)/(ε : ℂ)) +
        (((if upper then 1-c.im else c.im)/ε : ℝ) : ℂ) * Complex.I := by
  have hεC : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  have hΔ : descendantBoundaryAnchor upper c-c =
      ((if upper then 1-c.im else -c.im : ℝ) : ℂ) * Complex.I := by
    cases upper <;> apply Complex.ext <;> simp [descendantBoundaryAnchor]
  have hsub : inner-descendantBoundaryAnchor upper c =
      (inner-c)-(descendantBoundaryAnchor upper c-c) := by ring
  rw [hsub,hΔ]
  cases upper <;> simp only [Bool.false_eq_true,↓reduceIte,Complex.ofReal_neg,Complex.ofReal_div] <;>
    field_simp <;> ring

/-- The edge-based signed chart keeps the exact finite inner attaching
value. It is generally not zero when its base differs by a comparable
normal displacement. No chart is moved to force a marked point to zero. -/
theorem comparable_neck_boundary_inner_attachment
    (upper : Bool) {inner c : ℕ → ℂ} {ε : ℕ → ℝ} (hε : ∀ n, ε n ≠ 0)
    {q : ℂ} {gap : ℝ}
    (hPoint : Tendsto (fun n ↦ (inner n-c n)/(ε n : ℂ)) atTop (𝓝 q))
    (hGap : Tendsto (fun n ↦ (if upper then 1-(c n).im else (c n).im)/ε n) atTop (𝓝 gap)) :
    Tendsto (fun n ↦
      (inner n-descendantBoundaryAnchor upper (c n))/((if upper then -ε n else ε n : ℝ) : ℂ))
      atTop (𝓝 ((if upper then -q else q)+(gap : ℂ)*Complex.I)) := by
  cases upper with
  | false =>
    exact (hPoint.add (hGap.ofReal.mul_const Complex.I)).congr fun n ↦
      (comparable_neck_boundary_inner_offset false (inner n) (c n) (hε n)).symm
  | true =>
    exact (hPoint.neg.add (hGap.ofReal.mul_const Complex.I)).congr fun n ↦
      (comparable_neck_boundary_inner_offset true (inner n) (c n) (hε n)).symm

/-- The actual original half-plane coordinate of an inner anchor is in
the closed upper half-plane, even though the upper physical strip uses
negative affine scale. -/
theorem comparable_neck_boundary_inner_coordinate_mem
    (upper : Bool) {inner : ℂ} (hInner : inner ∈ complexStrip) (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    (inner-descendantBoundaryAnchor upper c)/((if upper then -ε else ε : ℝ) : ℂ) ∈ boundaryHalfPlane := by
  change inner.im ∈ Icc (0 : ℝ) 1 at hInner
  cases upper with
  | false =>
    change 0 ≤ ((inner-(c.re : ℂ))/(ε : ℂ)).im
    rw [div_eq_mul_inv,← Complex.ofReal_inv]
    exact (by simpa [Complex.mul_im] using mul_nonneg hInner.1 (inv_nonneg.2 hε.le))
  | true =>
    change 0 ≤ ((inner-((c.re : ℂ)+Complex.I))/(((-ε : ℝ)) : ℂ)).im
    rw [div_eq_mul_inv,← Complex.ofReal_inv]
    exact (by simpa [Complex.mul_im] using
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hInner.2) (inv_nonpos.2 (neg_nonpos.2 hε.le)))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.comparable_neck_boundary_inner_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.comparable_neck_boundary_inner_offset

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.comparable_neck_boundary_inner_attachment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.comparable_neck_boundary_inner_attachment

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.comparable_neck_boundary_inner_coordinate_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.comparable_neck_boundary_inner_coordinate_mem
