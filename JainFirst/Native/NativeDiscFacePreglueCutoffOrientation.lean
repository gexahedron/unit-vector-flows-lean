module

public import JainFirst.Native.NativeDiscFacePreglueCutoff
public import TauCeti.Topology.Circle.Degree
import Mathlib.Tactic

/-! The bottom of the actual finite-cutoff lower disc insertion has the
positive complex orientation. The proof uses the literal original
cutoff and scale, not the cutoff of the normalized comparison cap. -/

@[expose] public noncomputable section

open Complex Metric Set Topology
open scoped ContDiff Topology

namespace JainFirst.NativeDiscFacePreglue

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

set_option maxHeartbeats 4200000 in
/-- A nonnegative real cutoff with no denominator zero at the centre,
vanishing at the two endpoints, gives the positive oriented real Cayley
boundary loop. The cutoff need not be a particular normalized cap. -/
private theorem realCutoffCayley_bottom_homotopy {R : ℝ} (hR : 0 < R)
    (x k : CI → ℝ) (hx : Continuous x) (hkc : Continuous k)
    (hx₀ : x 0 = -R) (hx₁ : x 1 = R)
    (hk₀ : ∀ s, 0 ≤ k s) (hk₁ : ∀ s, x s = 0 → 0 < k s)
    (hkzero : k 0 = 0) (hkone : k 1 = 0) :
    ∃ H : C(Square,Circle),
      (∀ s, (H (s,0) : ℂ) =
        ((x s : ℂ) - Complex.I * (k s : ℂ)) / ((x s : ℂ) + Complex.I * (k s : ℂ))) ∧
      (∀ s, H (s,1) = Circle.expLoop s) ∧
      ∀ τ, H (0,τ) = 1 ∧ H (1,τ) = 1 := by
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
      exact (hk₁ s hxZ).ne' hkZ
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
    simp [B,A,X,Y]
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

/-- At every positive scale, the lower physical attaching edge of the
actual cutoff insertion is homotopic to the positive boundary loop,
fixing both points outside the cutoff. The node only translates the
true physical longitudinal coordinate. -/
theorem discCoordinate_lower_bottom_homotopy
    (node : ℝ) {ε R : ℝ} (hε : 0 < ε) (hR : 1 / 4 ≤ R) :
    ∃ B : C(ChordInterval × ChordInterval, Circle),
      (∀ s, (B (s,0) : ℂ) =
        discCoordinate false node ε (node + R * (2 * (s : ℝ) - 1), 0)) ∧
      (∀ s, B (s,1) = Circle.expLoop s) ∧
      ∀ τ, B (0,τ) = 1 ∧ B (1,τ) = 1 := by
  let x (s : ChordInterval) : ℝ := R * (2 * (s : ℝ) - 1)
  let k (s : ChordInterval) : ℝ := ε * insertionCutoff (x s : ℂ)
  have hRp : 0 < R := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hR
  have hx : Continuous x := by unfold x; fun_prop
  have hk : Continuous k :=
    continuous_const.mul (insertionCutoff_contDiff.continuous.comp
      (Complex.continuous_ofReal.comp hx))
  have hx₀ : x 0 = -R := by norm_num [x]
  have hx₁ : x 1 = R := by norm_num [x]
  have hk₀ (s : ChordInterval) : 0 ≤ k s :=
    mul_nonneg hε.le (insertionCutoff_nonneg _)
  have hkPos (s : ChordInterval) (hs : x s = 0) : 0 < k s := by
    change 0 < ε * insertionCutoff (x s : ℂ)
    rw [hs, Complex.ofReal_zero]
    exact mul_pos hε insertionCutoff_pos_zero
  have hkL : k 0 = 0 := by
    have hL : (1 : ℝ) / 4 ≤ ‖(((-R : ℝ) : ℂ))‖ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hRp] using hR
    change ε * insertionCutoff (x 0 : ℂ) = 0
    rw [hx₀, insertionCutoff_eq_zero hL, mul_zero]
  have hkR : k 1 = 0 := by
    have hU : (1 : ℝ) / 4 ≤ ‖(R : ℂ)‖ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRp] using hR
    change ε * insertionCutoff (x 1 : ℂ) = 0
    rw [hx₁, insertionCutoff_eq_zero hU, mul_zero]
  obtain ⟨B,hBottom,hLoop,hEnds⟩ :=
    realCutoffCayley_bottom_homotopy hRp x k hx hk hx₀ hx₁ hk₀ hkPos hkL hkR
  refine ⟨B, ?_, hLoop, hEnds⟩
  intro s
  have hζ : sideCoordinate false node (node + x s, 0) = (x s : ℂ) := by
    apply Complex.ext
    · simp [sideCoordinate_re]
    · simp [sideCoordinate_im]
  change (B (s,0) : ℂ) = discCoordinate false node ε (node + x s, 0)
  simp only [hBottom s, discCoordinate, hζ, cutoffCayley, k]

end JainFirst.NativeDiscFacePreglue

/-- info: 'JainFirst.NativeDiscFacePreglue.discCoordinate_lower_bottom_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeDiscFacePreglue.discCoordinate_lower_bottom_homotopy
