module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedPivot
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassPackedAnchor

/-! A true finite real attachment in the nearest packed signed disc
implies clearance much smaller than its literal width. Projection
to that same edge preserves the real finite relative site. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm

theorem compact_boundary_root_mixed_packed_projection
    (top : Bool) {p : R2} (hp : p.2 = if top then 1 else 0)
    (s : ℕ → ℝ) (c a : ℕ → ℂ) (r : ℕ → ℝ)
    (hAxis : NativeLiteralEdge a top)
    (hSign : ∀ᶠ n in atTop, (if top then -actualPackedBoundaryWidth r n
      else actualPackedBoundaryWidth r n) = r n)
    {z : ℂ} (hz : z.im = 0)
    (hAt : Tendsto (fun n ↦ (c n-a n)/(r n:ℂ)) atTop (𝓝 z)) :
    let b (n : ℕ) := compactSignedNeckCenter top p (c n-(s n:ℂ))
    let projected (n : ℕ) := LInv (boundarySourceAffine top p (b n))+(s n:ℂ)
    NativeLiteralEdge projected top ∧
      Tendsto (fun n ↦ (projected n-a n)/(r n:ℂ)) atTop (𝓝 z) ∧
      Tendsto (fun n ↦ cylindricalSphereClearance top (c n)/actualPackedBoundaryWidth r n) atTop (𝓝 0) := by
  let b (n : ℕ) := compactSignedNeckCenter top p (c n-(s n:ℂ))
  let a' (n : ℕ) := LInv (boundarySourceAffine top p (b n))+(s n:ℂ)
  have he (n : ℕ) : a' n = ((c n).re:ℂ)+(if top then Complex.I else 0) := by
    have H := compact_boundary_root_mixed_projection_eq top p hp s (fun n ↦ c n-(s n:ℂ)) n
    change (s n:ℂ)+LInv (boundarySourceAffine top p (b n)) = _ at H
    rw [show a' n = (s n:ℂ)+LInv (boundarySourceAffine top p (b n)) by dsimp [a']; abel,H]
    cases top <;> apply Complex.ext <;>
      simp [cylindricalComparableCentre,Complex.sub_re]
  have ha (n : ℕ) : (a' n).im = if top then 1 else 0 := by
    rw [he]; cases top <;> simp
  have hRe (n : ℕ) : (a' n).re = (c n).re := by
    rw [he]; cases top <;> simp
  refine ⟨Eventually.of_forall ha,?_,?_⟩
  · have H := (Complex.continuous_ofReal.tendsto z.re).comp ((Complex.continuous_re.tendsto z).comp hAt)
    have hZ : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hz]
    rw [hZ] at H
    refine H.congr' ?_
    filter_upwards [hAxis] with n hn
    change (((c n-a n)/(r n:ℂ)).re:ℂ) = (a' n-a n)/(r n:ℂ)
    apply Complex.ext
    · simp [Complex.sub_re,hRe]
    · simp [Complex.sub_im,ha,hn]
  · have H := (Complex.continuous_im.tendsto z).comp hAt
    rw [hz] at H
    refine H.congr' ?_
    filter_upwards [hAxis,hSign] with n hn hs
    change ((c n-a n)/(r n:ℂ)).im =
      cylindricalSphereClearance top (c n)/actualPackedBoundaryWidth r n
    rw [Complex.div_ofReal_im,Complex.sub_im,hn,←hs]
    cases top
    · simp [cylindricalSphereClearance]
    · change ((c n).im-1)/(-actualPackedBoundaryWidth r n) =
        (1-(c n).im)/actualPackedBoundaryWidth r n
      rw [div_neg,←neg_div,neg_sub]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_packed_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_packed_projection
