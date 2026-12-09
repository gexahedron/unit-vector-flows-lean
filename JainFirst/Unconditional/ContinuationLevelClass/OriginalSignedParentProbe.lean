module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableNativeAffineReadback

/-! The smaller signed-disc extractor uses precisely the saved parent
coordinates, not a recentered or newly chosen relative curve. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "L" => Complex.equivRealProdCLM
local notation "LI" => Complex.equivRealProdCLM.symm
local notation "R2" => (ℝ × ℝ)
local notation "aff" => StableExtraction.planeRescale

theorem original_signed_parent_probe
    {C : ℕ → ℂ} {s r : ℕ → ℝ} {p : R2} {top : Bool}
    (hPoint : Tendsto (fun n ↦ C n - (s n : ℂ)) atTop (𝓝 (LI p)))
    (hr : Tendsto r atTop (𝓝 0))
    (hsgn : ∀ᶠ n in atTop, if top then r n < 0 else 0 < r n) :
    ∃ (c : ℕ → ℂ) (d : ℕ → ℝ), Tendsto c atTop (𝓝 0) ∧
      (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
      (∀ n, C n = (s n:ℂ) + LI (boundarySourceAffine top p (c n))) ∧
      (∀ᶠ n in atTop, (if top then -d n else d n) = r n) ∧
      (∀ᶠ n in atTop, ∀ z : ℂ, L (aff (C n) (r n) z) =
        boundarySourceAffine top p (aff (c n) (d n) z) + (s n,0)) := by
  let c n := boundarySourceAffineInv top p (L (C n-(s n:ℂ)))
  let d n := if r n = 0 then 1 else |r n|
  have hc : Tendsto c atTop (𝓝 0) := by
    have hL := (Complex.equivRealProdCLM.continuous.tendsto (LI p)).comp hPoint
    rw [ContinuousLinearEquiv.apply_symm_apply] at hL
    have h := ((boundarySourceAffineInv_smooth top p).continuous.tendsto p).comp hL
    rw [show boundarySourceAffineInv top p p = 0 by simp [boundarySourceAffineInv]] at h
    exact h
  have hd (n : ℕ) : 0 < d n := by
    by_cases hn : r n = 0
    · simp only [d,ite_eq_left hn,zero_lt_one]
    · simpa only [d,ite_eq_right hn] using abs_pos.2 hn
  have hdEq : d =ᶠ[atTop] fun n ↦ |r n| := by
    filter_upwards [hsgn] with n hn
    cases top
    · exact ite_eq_right (show r n ≠ 0 from hn.ne')
    · exact ite_eq_right (show r n ≠ 0 from hn.ne)
  have hdlim := (show Tendsto (fun n ↦ |r n|) atTop (𝓝 0) by
    simpa only [abs_zero] using hr.abs).congr' hdEq.symm
  have hC (n : ℕ) : C n = (s n:ℂ) + LI (boundarySourceAffine top p (c n)) := by
    rw [show boundarySourceAffine top p (c n) = L (C n-(s n:ℂ)) from
      boundarySourceAffine_rightInverse top p _,ContinuousLinearEquiv.symm_apply_apply]
    abel
  have hD : ∀ᶠ n in atTop, (if top then -d n else d n) = r n := by
    filter_upwards [hsgn,hdEq] with n hn he
    rw [show d n = |r n| from he]
    cases top
    · simp [abs_of_pos (show 0 < r n from hn)]
    · simp [abs_of_neg (show r n < 0 from hn)]
  refine ⟨c,d,hc,hd,hdlim,hC,hD,?_⟩
  filter_upwards [hD] with n hn
  intro z
  have hNative := congrFun (boundarySourceAffine_comp_planeRescale top p (c n) (d n)) z
  change boundarySourceAffine top p (aff (c n) (d n) z) =
    L (aff (LI (boundarySourceAffine top p (c n))) (if top then -d n else d n) z) at hNative
  calc
    _ = L (aff (LI (boundarySourceAffine top p (c n))) (if top then -d n else d n) z +
      (s n:ℂ)) := congrArg (fun q : ℂ ↦ L q) (by
        rw [← hn,hC n]
        simp only [StableExtraction.planeRescale]
        abel)
    _ = _ := by rw [map_add,← hNative]; simp [Complex.equivRealProdCLM_apply]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.original_signed_parent_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.original_signed_parent_probe
