module

public import JainFirst.Floer.BoundaryScaleCayleyReadback
import all JainFirst.Floer.BoundaryScaleDiscCap
import all JainFirst.Floer.BoundaryScaleCayleyReadback
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The normalized rectangular cap has the true forward boundary loop

Cayley readback followed by the actual finite-scale cutoff is a genuine
map of pairs on the normalized rectangle. Its three artificial sides
are constant. On the real edge, the loop `(x - iκ)/(x + iκ)` has an
explicit homotopy to `exp(2πis)` by interpolation of the nonvanishing
upper-half-plane pair `(x,κ)` to `(-cos(πs), sin(πs))`.
-/

public noncomputable section

open Complex Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Floer

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

private def rectangleBottom (R : ℝ) (s : CI) : ℝ := R * (2*(s : ℝ)-1)

/-- The oriented physical rectangle `[-R,R] × [0,R]` in the normalized half-plane. -/
def normalizedBoundaryRectangle (R : ℝ) (p : Square) : ℂ :=
  ⟨rectangleBottom R p.1, R * (p.2 : ℝ)⟩

private theorem normalizedBoundaryRectangle_mem {R : ℝ} (hR : 0 ≤ R) (p : Square) :
    normalizedBoundaryRectangle R p ∈ boundaryHalfPlane := mul_nonneg hR p.2.property.1

private theorem continuous_normalizedBoundaryRectangle (R : ℝ) :
    Continuous (normalizedBoundaryRectangle R) := by
  unfold normalizedBoundaryRectangle rectangleBottom
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.mul ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
      continuous_const)).prodMk (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))

private theorem normalizedBoundaryRectangle_bottom (R : ℝ) (s : CI) :
    normalizedBoundaryRectangle R (s,0) = (rectangleBottom R s : ℂ) := by
  apply Complex.ext <;> simp [normalizedBoundaryRectangle]

/-- The actual oriented compact cap of the normalized physical rectangle. -/
def boundaryRectangleTerminal {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) : C(Square,closedDisc) := by
  let z := normalizedBoundaryRectangle R
  have hz := continuous_normalizedBoundaryRectangle R
  have hP (p : Square) := normalizedBoundaryRectangle_mem (hr.trans hrR.le) p
  let A (p : Square) := boundaryScaleCayley (z p) (hP p)
  have hAc : Continuous A := by
    change Continuous (fun p ↦ (⟨(z p - Complex.I) / (z p + Complex.I), _⟩ : closedDisc))
    exact ((hz.sub continuous_const).div (hz.add continuous_const)
      (fun p ↦ halfPlane_add_I_ne_zero (hP p))).subtype_mk _
  exact (boundaryScaleDeformation hr hrR).comp ((ContinuousMap.const _ (1 : CI)).prodMk ⟨A,hAc⟩)

private theorem boundaryRectangleTerminal_apply {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (p : Square) :
    boundaryRectangleTerminal hr hrR p = boundaryScaleDeformation hr hrR
      (1, boundaryScaleCayley (normalizedBoundaryRectangle R p)
        (normalizedBoundaryRectangle_mem (hr.trans hrR.le) p)) := by
  unfold boundaryRectangleTerminal
  rfl

private theorem rectangleTerminal_far {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) {p : Square}
    (hp : R ≤ ‖normalizedBoundaryRectangle R p‖) : (boundaryRectangleTerminal hr hrR p).val = 1 := by
  rw [boundaryRectangleTerminal_apply]
  apply boundaryScaleDeformation_outside hr hrR
  rw [boundaryScaleCayley_radius]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

/-- Both vertical sides and the nonphysical top are literally the marked
point, through their complete finite lengths. -/
theorem boundaryRectangleTerminal_artificial_sides {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    (∀ t, (boundaryRectangleTerminal hr hrR (0,t)).val = 1) ∧
    (∀ t, (boundaryRectangleTerminal hr hrR (1,t)).val = 1) ∧
    (∀ s, (boundaryRectangleTerminal hr hrR (s,1)).val = 1) := by
  have hR : 0 ≤ R := hr.trans hrR.le
  refine ⟨fun t ↦ rectangleTerminal_far hr hrR ?_, fun t ↦ rectangleTerminal_far hr hrR ?_,
    fun s ↦ rectangleTerminal_far hr hrR ?_⟩
  · have H := Complex.abs_re_le_norm (normalizedBoundaryRectangle R (0,t))
    simpa [normalizedBoundaryRectangle, rectangleBottom, abs_of_nonneg hR] using H
  · have H := Complex.abs_re_le_norm (normalizedBoundaryRectangle R (1,t))
    have h : (2 : ℝ) - 1 = 1 := by norm_num
    simpa [normalizedBoundaryRectangle, rectangleBottom, h, abs_of_nonneg hR] using H
  · have H := Complex.abs_im_le_norm (normalizedBoundaryRectangle R (s,1))
    simpa [normalizedBoundaryRectangle, abs_of_nonneg hR] using H

-- The denominator of the actual Cayley transformation before the source cutoff.
private theorem real_add_I_ne_zero (x : ℝ) : (x : ℂ) + Complex.I ≠ 0 :=
  halfPlane_add_I_ne_zero (show (x : ℂ) ∈ boundaryHalfPlane by simp [boundaryHalfPlane])

private theorem rectangleTerm_real_read {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (s : CI) :
    let x := rectangleBottom R s
    let k := boundaryScaleCutoff r R (((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I))
    (boundaryRectangleTerminal hr hrR (s,0)).val =
      ((x : ℂ) - Complex.I * (k : ℂ)) / ((x : ℂ) + Complex.I * (k : ℂ)) := by
  let x := rectangleBottom R s
  let w := boundaryScaleCayley (x : ℂ) (show (x : ℂ) ∈ boundaryHalfPlane by simp [boundaryHalfPlane])
  let k := boundaryScaleCutoff r R (((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I))
  have hk : capCoefficient r R (1 : CI) w = k := by simp [capCoefficient, w, k, boundaryScaleCayley_coe]
  have hNZ := capDen_ne_zero hr hrR 1 w
  rw [hk] at hNZ
  have hw : w.val = ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) := boundaryScaleCayley_coe _ _
  have hNum : capNum k w.val = 2 * ((x : ℂ) - Complex.I * (k : ℂ)) / ((x : ℂ) + Complex.I) := by
    rw [hw]
    unfold capNum
    field_simp [real_add_I_ne_zero x]
    ring
  have hDen : capDen k w.val = 2 * ((x : ℂ) + Complex.I * (k : ℂ)) / ((x : ℂ) + Complex.I) := by
    rw [hw]
    unfold capDen
    field_simp [real_add_I_ne_zero x]
    ring
  have hKden : (x : ℂ) + Complex.I * (k : ℂ) ≠ 0 := by
    intro h
    apply hNZ
    rw [hDen, h, mul_zero, zero_div]
  have hC : boundaryScaleCayley (normalizedBoundaryRectangle R (s,0))
      (normalizedBoundaryRectangle_mem (hr.trans hrR.le) (s,0)) = w := by
    apply Subtype.ext
    rw [boundaryScaleCayley_coe, hw, normalizedBoundaryRectangle_bottom]
  rw [boundaryRectangleTerminal_apply, hC]
  change boundaryScaleFun r R (1,w) = ((x : ℂ) - Complex.I * (k : ℂ)) /
    ((x : ℂ) + Complex.I * (k : ℂ))
  unfold boundaryScaleFun
  rw [hk,hNum,hDen]
  field_simp [real_add_I_ne_zero x, hKden]

/-- The actual bottom trace of the capped normalized rectangle is a
counterclockwise loop, through a continuous homotopy fixing the node. -/
theorem boundaryRectangleTerminal_bottom_homotopy {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    ∃ H : C(Square,Circle),
      (∀ s, (H (s,0) : ℂ) = (boundaryRectangleTerminal hr hrR (s,0)).val) ∧
      (∀ s, H (s,1) = Circle.expLoop s) ∧
      ∀ τ, H (0,τ) = 1 ∧ H (1,τ) = 1 := by
  let x := rectangleBottom R
  let w (s : CI) : ℂ := ((x s : ℂ) - Complex.I) / ((x s : ℂ) + Complex.I)
  let k (s : CI) : ℝ := boundaryScaleCutoff r R (w s)
  have hR : 0 < R := hr.trans_lt hrR
  have hx : Continuous x := by unfold x rectangleBottom; fun_prop
  have hw : Continuous w := ((Complex.continuous_ofReal.comp hx).sub continuous_const).div
    ((Complex.continuous_ofReal.comp hx).add continuous_const) (fun s ↦ real_add_I_ne_zero (x s))
  have hkc : Continuous k := (continuous_boundaryScaleCutoff hrR).comp hw
  have hk₀ (s : CI) : 0 ≤ k s := (boundaryScaleCutoff_mem hrR _).1
  have hk₁ (s : CI) (hs : x s = 0) : k s = 1 := by
    have hC := boundaryScaleCayley_radius (x s : ℂ) (by simp [boundaryHalfPlane])
    rw [boundaryScaleCayley_coe] at hC
    change ‖1+w s‖ = ‖(x s : ℂ)‖ * ‖1-w s‖ at hC
    apply boundaryScaleCutoff_eq_one hrR
    rw [hC, hs, Complex.ofReal_zero, norm_zero, zero_mul]
    exact mul_nonneg hr (norm_nonneg _)
  have hx₀ : x 0 = -R := by norm_num [x,rectangleBottom]
  have hx₁ : x 1 = R := by norm_num [x,rectangleBottom]
  have hkEnd (s : CI) (hs : |x s| = R) : k s = 0 := by
    have hC := boundaryScaleCayley_radius (x s : ℂ) (by simp [boundaryHalfPlane])
    rw [boundaryScaleCayley_coe] at hC
    change ‖1+w s‖ = ‖(x s : ℂ)‖ * ‖1-w s‖ at hC
    apply boundaryScaleCutoff_eq_zero
    rw [hC, Complex.norm_real, Real.norm_eq_abs, hs]
  have hkzero : k 0 = 0 := hkEnd 0 (by rw [hx₀, abs_neg, abs_of_pos hR])
  have hkone : k 1 = 0 := hkEnd 1 (by rw [hx₁, abs_of_pos hR])
  let θ (s : CI) : ℝ := Real.pi * (s : ℝ)
  have hθ : Continuous θ := by unfold θ; fun_prop
  let X (p : Square) : ℝ := (1-(p.2 : ℝ))*x p.1 + (p.2 : ℝ)*(-Real.cos (θ p.1))
  let Y (p : Square) : ℝ := (1-(p.2 : ℝ))*k p.1 + (p.2 : ℝ)*Real.sin (θ p.1)
  have hXs : Continuous X := by unfold X; fun_prop
  have hYs : Continuous Y := by unfold Y; fun_prop
  have hXleft (τ : CI) : X (0,τ) < 0 := by
    change (1-(τ : ℝ))*x 0 + (τ : ℝ)*(-Real.cos (θ 0)) < 0
    simp only [hx₀, θ, Set.Icc.coe_zero, mul_zero, Real.cos_zero]
    by_cases h : (τ : ℝ) = 1
    · rw [h]; norm_num
    · have hp : (τ : ℝ) < 1 := lt_of_le_of_ne τ.property.2 h
      exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.2 hp) (neg_neg_of_pos hR))
        (mul_nonpos_of_nonneg_of_nonpos τ.property.1 (by norm_num))
  have hXright (τ : CI) : 0 < X (1,τ) := by
    change 0 < (1-(τ : ℝ))*x 1 + (τ : ℝ)*(-Real.cos (θ 1))
    simp only [hx₁, θ, Set.Icc.coe_one, mul_one, Real.cos_pi, neg_neg]
    by_cases h : (τ : ℝ) = 1
    · rw [h]; norm_num
    · have hp : (τ : ℝ) < 1 := lt_of_le_of_ne τ.property.2 h
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hp) hR) τ.property.1
  let A (p : Square) : ℂ := (X p : ℂ) + Complex.I * (Y p : ℂ)
  let B (p : Square) : ℂ := (X p : ℂ) - Complex.I * (Y p : ℂ)
  have hA (p : Square) : A p ≠ 0 := by
    intro h
    have hX0 : X p = 0 := by simpa [A] using congrArg Complex.re h
    have hY0 : Y p = 0 := by simpa [A] using congrArg Complex.im h
    rcases p with ⟨s,τ⟩
    by_cases hs : s = 0
    · subst s; exact (hXleft τ).ne hX0
    by_cases hs' : s = 1
    · subst s; exact (hXright τ).ne' hX0
    by_cases hτ : τ = 0
    · subst τ
      have hxZ : x s = 0 := by simpa [X] using hX0
      have hkZ : k s = 0 := by simpa [Y] using hY0
      exact zero_ne_one (hkZ.symm.trans (hk₁ s hxZ))
    have hp : 0 < (τ : ℝ) := lt_of_le_of_ne τ.property.1 fun h ↦ hτ (Subtype.ext h.symm)
    have hs0 : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 fun h ↦ hs (Subtype.ext h.symm)
    have hs1 : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 fun h ↦ hs' (Subtype.ext h)
    have hSin : 0 < Real.sin (θ s) := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs0)
      (by dsimp [θ]; exact (mul_lt_mul_of_pos_left hs1 Real.pi_pos).trans_eq (mul_one _))
    have hy : 0 < Y (s,τ) := add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 τ.property.2) (hk₀ s)) (mul_pos hp hSin)
    exact hy.ne' hY0
  have hMem (p : Square) : B p / A p ∈ Metric.sphere (0 : ℂ) 1 := by
    apply mem_sphere_zero_iff_norm.2
    have hB : B p = star (A p) := by simp [A,B,Complex.conj_I]; ring
    rw [norm_div, hB, norm_star, div_self (norm_ne_zero_iff.2 (hA p))]
  have hAC : Continuous A := by unfold A; fun_prop
  have hBC : Continuous B := by unfold B; fun_prop
  let H : C(Square,Circle) := ⟨fun p ↦ ⟨B p / A p, hMem p⟩, (hBC.div hAC hA).subtype_mk hMem⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro s
    change B (s,0) / A (s,0) = _
    rw [rectangleTerm_real_read hr hrR]
    simp [B,A,X,Y,k,w,x]
  · intro s
    apply Circle.ext
    change B (s,1) / A (s,1) = (Circle.expLoop s : ℂ)
    have hN : B (s,1) = -Complex.exp ((θ s : ℂ)*Complex.I) := by
      simp [B,X,Y,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
      ring
    have hD : A (s,1) = -Complex.exp (((-(θ s) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I]
      simp [A,X,Y,Complex.ofReal_cos,Complex.ofReal_sin]
      ring
    rw [hN,hD, neg_div_neg_eq, ← Complex.exp_sub, Circle.expLoop_apply, Circle.coe_exp]
    congr 1
    unfold θ
    push_cast
    ring
  · intro τ
    have hYL : Y (0,τ) = 0 := by simp [Y,hkzero,θ]
    have hYR : Y (1,τ) = 0 := by simp [Y,hkone,θ,Real.sin_pi]
    constructor <;> apply Circle.ext
    · change B (0,τ) / A (0,τ) = 1
      rw [show B (0,τ) = A (0,τ) by simp [A,B,hYL], div_self (hA _)]
    · change B (1,τ) / A (1,τ) = 1
      rw [show B (1,τ) = A (1,τ) by simp [A,B,hYR], div_self (hA _)]

end JainFirst.Floer
