/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The two-sided residual estimate adapts the `hbounds` argument in
PaperLib/Analysis/Calculus/PointwiseImplicit.lean:138-162,
`ImplicitFunction.exists_unique_zero_newton_contraction`, revision
642cfe616ff9cac7357068d0bb3f4043ef4a7be6.
The upper contraction estimate also exists abstractly in Mathlib as
`ContractingWith.dist_inequality` / `ContractingWith.dist_le_of_fixedPoint`.
This adaptation uses the existing native Picard map and a right-inverse
slice, and does not construct or replace any selected correction.
-/
module

public import JainFirst.Unconditional.Gluing.ParametricNewton

/-! The two-sided residual estimate for an already selected zero in the
original right-inverse slice. This adapts the PaperLib estimate to the
existing Picard map, without choosing a new zero or assuming a global inverse. -/

public noncomputable section

open Function Metric Set

namespace JainFirst.PaperLib

open JainFirst.StripGluing JainFirst.Unconditional.Gluing

set_option autoImplicit false

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The two-sided estimate for an already supplied zero in the SAME
right-inverse slice.  Trial points outside that slice are not covered. -/
theorem norm_sub_slice_zero_bounds
    {f : X → Y} {D : X →L[ℝ] Y} {Q : Y →L[ℝ] X} {M K r : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hDQ : D.comp Q = ContinuousLinearMap.id ℝ Y) (hQ : ‖Q‖ ≤ M)
    (hquadratic : ∀ a ∈ closedBall (0 : X) r, ∀ b ∈ closedBall (0 : X) r,
      ‖remainder f D a - remainder f D b‖ ≤ K * (‖a‖ + ‖b‖) * ‖a - b‖)
    (hsmall : 4 * M * K * r ≤ 1)
    {x y : X} (hx : x ∈ closedBall (0 : X) r) (hxQ : x ∈ Q.range)
    (hfx : f x = 0) (hy : y ∈ closedBall (0 : X) r) (hyQ : y ∈ Q.range) :
    (2 / 3 : ℝ) * ‖Q (f y)‖ ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ 2 * ‖Q (f y)‖ := by
  let Φ := picardMap f D Q
  have hfix : Φ x = x := picardMap_eq_self_of_zero hDQ hxQ hfx
  have hlip : ‖Φ x - Φ y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ :=
    norm_picardMap_sub_le hM hK hQ hsmall hquadratic hx hy
  have hproj : Q (D y) = y := by
    obtain ⟨η, rfl⟩ := hyQ
    exact congrArg Q (DFunLike.congr_fun hDQ η)
  have hres : Φ y - y = -Q (f y) := by
    dsimp [Φ]
    rw [picardMap_eq, map_sub, hproj]
    abel
  have hupper : ‖x - y‖ ≤ 2 * ‖Q (f y)‖ := by
    have htri : ‖x - y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ + ‖Q (f y)‖ := by
      calc
        ‖x - y‖ = ‖(Φ x - Φ y) + (Φ y - y)‖ := by rw [hfix]; congr 1; abel
        _ ≤ ‖Φ x - Φ y‖ + ‖Φ y - y‖ := norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) * ‖x - y‖ + ‖Q (f y)‖ := by rw [hres, norm_neg]; linarith
    linarith
  have hlower : (2 / 3 : ℝ) * ‖Q (f y)‖ ≤ ‖x - y‖ := by
    have hres' : (Φ x - Φ y) + (y - x) = Q (f y) := by
      rw [hfix]
      calc
        (x - Φ y) + (y - x) = -(Φ y - y) := by abel
        _ = Q (f y) := by rw [hres, neg_neg]
    have htri : ‖Q (f y)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ + ‖x - y‖ := by
      calc
        ‖Q (f y)‖ = ‖(Φ x - Φ y) + (y - x)‖ := congrArg norm hres'.symm
        _ ≤ ‖Φ x - Φ y‖ + ‖y - x‖ := norm_add_le _ _
        _ = ‖Φ x - Φ y‖ + ‖x - y‖ := by rw [norm_sub_rev y x]
        _ ≤ (1 / 2 : ℝ) * ‖x - y‖ + ‖x - y‖ := add_le_add hlip le_rfl
    linarith
  exact ⟨hlower, hupper⟩

end JainFirst.PaperLib
