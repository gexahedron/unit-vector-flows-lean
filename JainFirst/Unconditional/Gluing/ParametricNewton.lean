module

public import JainFirst.StripGluingNewton
public import JainFirst.StripGluingInverse

/-!
# Gate 4, package G4-N: continuity of Newton–Picard corrections in the gluing parameter

`StripGluing.exists_unique_zero_in_slice` solves `f x = 0` in the slice `range Q` of a right
inverse `Q` of `D`, for a single equation. A gluing family is a family of such equations
indexed by the gluing parameter. This file proves:

* `exists_continuous_sliceZero`: if `p ↦ Q p` is continuous in operator norm and `p ↦ f p x`,
  `p ↦ D p x` are continuous for each `x` of the ball, with uniform constants, then the slice
  zeros form a **continuous** family. The estimate behind it is
  `‖x p - x q‖ ≤ 2 ‖T_p (x q) - T_q (x q)‖` for the frozen Newton maps `T`, so only pointwise
  continuity of the equations in the parameter is needed.
* `neumannRightInverse D S = S (D S)⁻¹`: an explicit right inverse when `‖D S - 1‖ < 1`, with the
  Neumann bound, which is continuous in the parameter when `D` and `S` are
  (`continuousAt_neumannRightInverse`). Thus the right inverses obtained from a spliced
  approximate inverse can be chosen continuously, as the previous lemma requires.

These are abstract Banach-space statements; applying them on the selected geometry needs the
splice and quadratic estimates in the fixed native norms (Gate 2 inputs G2-SP, G2-Q).
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.Gluing

open JainFirst.StripGluing

set_option autoImplicit false

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The frozen Newton map is `x ↦ -Q (f x - D x)`. -/
theorem picardMap_eq (f : E → F) (D : E →L[ℝ] F) (Q : F →L[ℝ] E) (x : E) :
    picardMap f D Q x = -Q (f x - D x) := by
  rw [picardMap, remainder, show f 0 + (f x - f 0 - D x) = f x - D x by abel]

/-- A zero of `f` in the slice is a fixed point of the frozen Newton map. -/
theorem picardMap_eq_self_of_zero {f : E → F} {D : E →L[ℝ] F} {Q : F →L[ℝ] E}
    (hDQ : D.comp Q = ContinuousLinearMap.id ℝ F) {x : E} (hx : x ∈ Q.range) (hfx : f x = 0) :
    picardMap f D Q x = x := by
  obtain ⟨η, rfl⟩ := hx
  rw [picardMap_eq, hfx, zero_sub, map_neg, neg_neg]
  exact congrArg Q (DFunLike.congr_fun hDQ η)

/-- The frozen Newton map is a contraction with constant `1 / 2` on the ball. -/
theorem norm_picardMap_sub_le {f : E → F} {D : E →L[ℝ] F} {Q : F →L[ℝ] E}
    {B C r : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hQ : ‖Q‖ ≤ B) (hsmall : 4 * B * C * r ≤ 1)
    (hquadratic : ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖remainder f D x - remainder f D y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖)
    {x y : E} (hx : x ∈ closedBall (0 : E) r) (hy : y ∈ closedBall (0 : E) r) :
    ‖picardMap f D Q x - picardMap f D Q y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
  have hx' : ‖x‖ ≤ r := by simpa using hx
  have hy' : ‖y‖ ≤ r := by simpa using hy
  have hcoeff : B * C * (‖x‖ + ‖y‖) ≤ 1 / 2 := by
    calc
      B * C * (‖x‖ + ‖y‖) ≤ B * C * (r + r) := by gcongr
      _ ≤ 1 / 2 := by nlinarith
  have hsub : picardMap f D Q x - picardMap f D Q y = -Q (remainder f D x - remainder f D y) := by
    simp only [picardMap, map_add, map_sub]
    abel
  rw [hsub, norm_neg]
  calc
    ‖Q (remainder f D x - remainder f D y)‖ ≤ B * ‖remainder f D x - remainder f D y‖ :=
      (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
    _ ≤ B * (C * (‖x‖ + ‖y‖) * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (hquadratic x hx y hy) hB
    _ = (B * C * (‖x‖ + ‖y‖)) * ‖x - y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

/-- **Continuity of Newton–Picard corrections in a parameter.** Uniform right inverses `Q p`
continuous in operator norm, a uniform quadratic estimate, a uniformly small defect, and
equations continuous in the parameter pointwise on the ball give a continuous family of slice
zeros, each unique in its slice and ball. -/
theorem exists_continuous_sliceZero [CompleteSpace E] {P : Type*} [TopologicalSpace P]
    (f : P → E → F) (D : P → E →L[ℝ] F) (Q : P → F →L[ℝ] E) {B C r : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hDQ : ∀ p, (D p).comp (Q p) = ContinuousLinearMap.id ℝ F) (hQ : ∀ p, ‖Q p‖ ≤ B)
    (hquadratic : ∀ p, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖remainder (f p) (D p) x - remainder (f p) (D p) y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hsmall : 4 * B * C * r ≤ 1) (hdefect : ∀ p, B * ‖f p 0‖ ≤ r / 2)
    (hfc : ∀ x ∈ closedBall (0 : E) r, Continuous fun p ↦ f p x)
    (hDc : ∀ x, Continuous fun p ↦ D p x) (hQc : Continuous Q) :
    ∃ sol : P → E, Continuous sol ∧ ∀ p, sol p ∈ closedBall (0 : E) r ∧ sol p ∈ (Q p).range ∧
      f p (sol p) = 0 ∧ ‖sol p‖ ≤ 2 * B * ‖f p 0‖ ∧
      ∀ y ∈ closedBall (0 : E) r, y ∈ (Q p).range → f p y = 0 → y = sol p := by
  choose sol hball hslice hzero hnorm huniq _ using fun p ↦
    exists_unique_zero_in_slice (f p) (D p) (Q p) hB hC hr (hDQ p) (hQ p) (hquadratic p)
      hsmall (hdefect p)
  refine ⟨sol, ?_, fun p ↦ ⟨hball p, hslice p, hzero p, hnorm p, huniq p⟩⟩
  have hfix : ∀ p, picardMap (f p) (D p) (Q p) (sol p) = sol p := fun p ↦
    picardMap_eq_self_of_zero (hDQ p) (hslice p) (hzero p)
  have hest : ∀ p q, ‖sol p - sol q‖ ≤
      2 * ‖picardMap (f p) (D p) (Q p) (sol q) - picardMap (f q) (D q) (Q q) (sol q)‖ := by
    intro p q
    have h1 := norm_picardMap_sub_le hB hC (hQ p) hsmall (hquadratic p) (hball p) (hball q)
    have hsplit : sol p - sol q =
        (picardMap (f p) (D p) (Q p) (sol p) - picardMap (f p) (D p) (Q p) (sol q)) +
        (picardMap (f p) (D p) (Q p) (sol q) - picardMap (f q) (D q) (Q q) (sol q)) := by
      rw [hfix p, hfix q]
      abel
    have h2 := norm_add_le
      (picardMap (f p) (D p) (Q p) (sol p) - picardMap (f p) (D p) (Q p) (sol q))
      (picardMap (f p) (D p) (Q p) (sol q) - picardMap (f q) (D q) (Q q) (sol q))
    rw [← hsplit] at h2
    linarith
  refine continuous_iff_continuousAt.2 fun q ↦ ?_
  have hT : Continuous fun p ↦ picardMap (f p) (D p) (Q p) (sol q) := by
    simp only [picardMap_eq]
    exact (hQc.clm_apply ((hfc _ (hball q)).sub (hDc _))).neg
  have hlim : Tendsto (fun p ↦ 2 * ‖picardMap (f p) (D p) (Q p) (sol q) -
      picardMap (f q) (D q) (Q q) (sol q)‖) (𝓝 q) (𝓝 0) := by
    have h := hT.tendsto q
    rw [tendsto_iff_norm_sub_tendsto_zero] at h
    simpa using h.const_mul 2
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ hest p q) hlim

/-! ### A continuous choice of right inverses -/

/-- The Neumann-series right inverse `S (D S)⁻¹` of `D`, from an approximate right inverse `S`. -/
def neumannRightInverse (D : E →L[ℝ] F) (S : F →L[ℝ] E) : F →L[ℝ] E :=
  S.comp (Ring.inverse (D.comp S))

/-- When `‖D S - 1‖ < 1`, `D S` is a unit, so `S (D S)⁻¹` is a right inverse of `D`, with the
Neumann bound. -/
theorem neumannRightInverse_spec [CompleteSpace F] (D : E →L[ℝ] F) (S : F →L[ℝ] E)
    (h : ‖D.comp S - ContinuousLinearMap.id ℝ F‖ < 1) :
    D.comp (neumannRightInverse D S) = ContinuousLinearMap.id ℝ F ∧
      ‖neumannRightInverse D S‖ ≤ ‖S‖ * (1 - ‖D.comp S - ContinuousLinearMap.id ℝ F‖)⁻¹ := by
  set t : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - D.comp S
  have ht : ‖t‖ < 1 := by rwa [norm_sub_rev]
  set U := Units.oneSub t ht
  have hU : (U : F →L[ℝ] F) = D.comp S := by
    rw [Units.val_oneSub, ContinuousLinearMap.one_def, sub_sub_cancel]
  have hinvU : Ring.inverse (D.comp S) = ((U⁻¹ : (F →L[ℝ] F)ˣ) : F →L[ℝ] F) := by
    rw [← hU, Ring.inverse_unit]
  refine ⟨?_, ?_⟩
  · rw [neumannRightInverse, hinvU, ← ContinuousLinearMap.comp_assoc, ← hU,
      ← ContinuousLinearMap.mul_def, Units.mul_inv, ContinuousLinearMap.one_def]
  · rw [norm_sub_rev]
    change ‖S.comp (Ring.inverse (D.comp S))‖ ≤ ‖S‖ * (1 - ‖t‖)⁻¹
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg S))
    rw [← hU, Units.val_oneSub]
    have hinv : ‖Ring.inverse (1 - t)‖ ≤ ‖(1 : F →L[ℝ] F)‖ - 1 + (1 - ‖t‖)⁻¹ := by
      rw [NormedRing.inverse_one_sub t ht]
      exact tsum_geometric_le_of_norm_lt_one t ht
    refine hinv.trans ?_
    have h1 : ‖(1 : F →L[ℝ] F)‖ ≤ 1 := by
      rw [ContinuousLinearMap.one_def]
      exact ContinuousLinearMap.norm_id_le
    linarith

/-- The Neumann right inverse depends continuously on `D` and `S` where `‖D S - 1‖ < 1`. -/
theorem continuousAt_neumannRightInverse [CompleteSpace F] {P : Type*} [TopologicalSpace P]
    {D : P → E →L[ℝ] F} {S : P → F →L[ℝ] E} (hD : Continuous D) (hS : Continuous S) {p : P}
    (h : ‖(D p).comp (S p) - ContinuousLinearMap.id ℝ F‖ < 1) :
    ContinuousAt (fun p ↦ neumannRightInverse (D p) (S p)) p := by
  set t : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - (D p).comp (S p)
  have ht : ‖t‖ < 1 := by rwa [norm_sub_rev]
  have hU : ((Units.oneSub t ht : (F →L[ℝ] F)ˣ) : F →L[ℝ] F) = (D p).comp (S p) := by
    rw [Units.val_oneSub, ContinuousLinearMap.one_def, sub_sub_cancel]
  have hinv : ContinuousAt Ring.inverse ((D p).comp (S p)) := by
    rw [← hU]
    exact NormedRing.inverse_continuousAt _
  have hcomp : ContinuousAt (fun p ↦ (D p).comp (S p)) p := (hD.clm_comp hS).continuousAt
  exact hS.continuousAt.clm_comp (hinv.comp_of_eq hcomp rfl)

end JainFirst.Unconditional.Gluing
