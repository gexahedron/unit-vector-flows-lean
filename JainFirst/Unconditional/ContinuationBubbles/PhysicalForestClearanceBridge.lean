module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestClearance
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalMixedIntermediarySite

/-! The geometrically forced clearance chart uses the actual signed
boundary parent. Its inner point is exactly i, while projection to the
physical edge leaves the outer attaching point unchanged. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false

/-- On one literal original clock, the signed clearance chart sees the
sphere at i. The same projected centre, when read in the original
larger boundary parent, sees its original real mark z. -/
theorem native_clearance_bridge_inner_and_outer_coordinates
    (top : Bool) (shift : ℕ → ℝ)
    {c parent : ℕ → ℂ} {d r : ℕ → ℝ} {S : Set ℂ} {z : ℂ}
    (shape : NativePhysicalChartShape parent r S)
    (htop : shape.edge = some top)
    (hd : ∀ n, 0 < d n)
    (hClear : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n))
    (hWidth : Tendsto (fun n ↦ d n / |r n|) atTop (𝓝 0))
    (hOuter : Tendsto (fun n ↦ ((shift n : ℂ) + c n - parent n)/(r n : ℂ))
      atTop (𝓝 z)) :
    Tendsto (fun n ↦ ((shift n : ℂ) + c n - cylindricalComparableCentre top shift c n) /
      (cylindricalComparableScale top d n : ℂ)) atTop (𝓝 Complex.I) ∧
    Tendsto (fun n ↦ (cylindricalComparableCentre top shift c n - parent n) /
      (r n : ℂ)) atTop (𝓝 z) := by
  let sphere (n : ℕ) := (shift n : ℂ) + c n
  let middle := cylindricalComparableCentre top shift c
  let w := cylindricalComparableScale top d
  have hInner := cylindrical_comparable_sphere_coordinate top shift hd hClear
  refine ⟨hInner,?_⟩
  have hW : Tendsto (fun n ↦ w n / r n) atTop (𝓝 0) := by
    refine hWidth.congr' ?_
    filter_upwards [shape.signedEdge top htop] with n hn
    cases top
    · simp [w,cylindricalComparableScale,abs_of_pos hn]
    · simp [w,cylindricalComparableScale,abs_of_neg hn,div_neg,neg_div]
  have hW' : Tendsto (fun n ↦ (w n : ℂ)/(r n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_zero, Complex.ofReal_div] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hW
  have hDiff : Tendsto (fun n ↦ (sphere n - middle n)/(r n : ℂ)) atTop (𝓝 0) := by
    have hm := hInner.mul hW'
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards with n
    have hn : (w n : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.2
      cases top <;> simpa [w,cylindricalComparableScale] using (hd n).ne'
    change ((sphere n - middle n)/(w n : ℂ))*((w n : ℂ)/(r n : ℂ)) =
      (sphere n - middle n)/(r n : ℂ)
    rw [div_mul_div_comm,mul_comm (w n : ℂ) (r n : ℂ),mul_div_mul_right _ _ hn]
  have hSub := hOuter.sub hDiff
  rw [sub_zero] at hSub
  refine hSub.congr ?_
  intro n
  change (sphere n - parent n)/(r n : ℂ) - (sphere n - middle n)/(r n : ℂ) =
    (middle n - parent n)/(r n : ℂ)
  rw [← sub_div]
  congr 1
  abel

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_clearance_bridge_inner_and_outer_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_clearance_bridge_inner_and_outer_coordinates
