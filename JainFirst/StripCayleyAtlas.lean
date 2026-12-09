module

public import TauCeti.Geometry.Symplectic.Cayley.Smooth
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.NoncommRing

/-!
# Rational inverses and changes of compatible-structure coordinates

The Cayley formula has a genuine two-sided inverse on open subsets of any real Banach
algebra. Both maps and their changes of base are smooth in the algebra norm. Thus these
identities apply to a Banach algebra of sections as well as to a single endomorphism fibre.
The compatible fibre is identified by the existing `compatibleCayleyEquiv`; constructing
the Banach algebra of bundle sections is a separate step.
-/

public noncomputable section

open Set TauCeti
open scoped Topology

namespace JainFirst.UREG

section Ring

variable {R : Type*} [Ring R]

/-- The inverse rational expression for Cayley coordinates based at `A`. -/
def inverseCayleyFormula (A C : R) : R :=
  A * (1 + C) * Ring.inverse (1 - C)

private theorem cayley_mul_denominator (A B : R) (h : IsUnit (1 - A * B)) :
    cayleyFormula A B * (1 - A * B) = -(1 + A * B) := by
  rw [cayleyFormula_def, neg_mul, mul_assoc, Ring.inverse_mul_cancel _ h, mul_one]

private theorem inverseCayley_mul_denominator (A C : R) (h : IsUnit (1 - C)) :
    inverseCayleyFormula A C * (1 - C) = A * (1 + C) := by
  rw [inverseCayleyFormula, mul_assoc, Ring.inverse_mul_cancel _ h, mul_one]

/-- The Cayley coordinate has an invertible inverse-chart denominator. -/
theorem isUnit_one_sub_cayleyFormula (A B : R) (h₂ : IsUnit (2 : R))
    (h : IsUnit (1 - A * B)) : IsUnit (1 - cayleyFormula A B) := by
  have heq : 1 - cayleyFormula A B = 2 * Ring.inverse (1 - A * B) := by
    apply h.mul_right_cancel
    rw [sub_mul, one_mul, cayley_mul_denominator A B h, sub_neg_eq_add,
      mul_assoc, Ring.inverse_mul_cancel _ h, mul_one]
    noncomm_ring
    norm_num [two_smul]
  rw [heq]
  exact h₂.mul h.ringInverse

/-- The inverse expression has an invertible forward-chart denominator. -/
theorem isUnit_one_sub_mul_inverseCayleyFormula {A : R} (hA : A * A = -1) (C : R)
    (h₂ : IsUnit (2 : R)) (h : IsUnit (1 - C)) :
    IsUnit (1 - A * inverseCayleyFormula A C) := by
  have heq : 1 - A * inverseCayleyFormula A C = 2 * Ring.inverse (1 - C) := by
    apply h.mul_right_cancel
    rw [sub_mul, one_mul, mul_assoc A, inverseCayley_mul_denominator A C h,
      ← mul_assoc A A, hA, neg_one_mul, sub_neg_eq_add,
      mul_assoc, Ring.inverse_mul_cancel _ h, mul_one]
    noncomm_ring
    norm_num [two_smul]
  rw [heq]
  exact h₂.mul h.ringInverse

/-- The inverse Cayley expression recovers the original operator on the forward domain. -/
theorem inverseCayleyFormula_cayleyFormula {A : R} (hA : A * A = -1) (B : R)
    (h₂ : IsUnit (2 : R)) (h : IsUnit (1 - A * B)) :
    inverseCayleyFormula A (cayleyFormula A B) = B := by
  have hC := isUnit_one_sub_cayleyFormula A B h₂ h
  apply hC.mul_right_cancel
  rw [inverseCayley_mul_denominator A _ hC]
  have hrel : (A + B) * (1 + A * B) = (A - B) * (1 - A * B) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, mul_one, ← mul_assoc, hA,
      neg_one_mul]
    abel
  have hkey : (A + B) * cayleyFormula A B = B - A := by
    apply h.mul_right_cancel
    rw [mul_assoc, cayley_mul_denominator A B h, mul_neg, hrel]
    noncomm_ring
  have hkey' : A * (1 + cayleyFormula A B) = B * (1 - cayleyFormula A B) := by
    simp only [add_mul, mul_add, mul_sub, mul_one] at hkey ⊢
    linear_combination (norm := abel) hkey
  exact hkey'

/-- Applying the forward chart to its inverse recovers every coordinate in the target. -/
theorem cayleyFormula_inverseCayleyFormula {A : R} (hA : A * A = -1) (C : R)
    (h₂ : IsUnit (2 : R)) (h : IsUnit (1 - C)) :
    cayleyFormula A (inverseCayleyFormula A C) = C := by
  have hK := isUnit_one_sub_mul_inverseCayleyFormula hA C h₂ h
  apply hK.mul_right_cancel
  rw [cayley_mul_denominator A _ hK]
  apply h.mul_right_cancel
  rw [neg_mul, add_mul, one_mul, mul_assoc A,
    inverseCayley_mul_denominator A C h, ← mul_assoc A A, hA, neg_one_mul,
    mul_assoc C, sub_mul, one_mul, mul_assoc A,
    inverseCayley_mul_denominator A C h, ← mul_assoc A A, hA, neg_one_mul]
  noncomm_ring

/-- Changing the base of a Cayley chart is a rational expression in its coordinate. -/
def cayleyTransition (A B C : R) : R :=
  cayleyFormula B (inverseCayleyFormula A C)

/-- The coordinate change agrees with the two forward charts on their overlap. -/
theorem cayleyTransition_cayleyFormula {A : R} (hA : A * A = -1) (B K : R)
    (h₂ : IsUnit (2 : R)) (h : IsUnit (1 - A * K)) :
    cayleyTransition A B (cayleyFormula A K) = cayleyFormula B K := by
  rw [cayleyTransition, inverseCayleyFormula_cayleyFormula hA K h₂ h]

/-- Cayley coordinate changes satisfy the cocycle identity on their actual overlap. -/
theorem cayleyTransition_cocycle (A : R) {B : R} (hB : B * B = -1) (D C : R)
    (h₂ : IsUnit (2 : R)) (h : IsUnit (1 - B * inverseCayleyFormula A C)) :
    cayleyTransition B D (cayleyTransition A B C) = cayleyTransition A D C := by
  simp only [cayleyTransition]
  rw [inverseCayleyFormula_cayleyFormula hB _ h₂ h]

/-- Algebra isomorphisms commute with the inverse Cayley expression. This is the
compatibility needed on overlaps of symplectic bundle trivializations. -/
theorem map_inverseCayleyFormula {S : Type*} [Ring S] (e : R ≃+* S) (A C : R) :
    e (inverseCayleyFormula A C) = inverseCayleyFormula (e A) (e C) := by
  simp only [inverseCayleyFormula, map_mul, map_add, map_one, map_ringInverse, map_sub]

/-- Changes of base commute with algebra isomorphisms, including conjugation of frames. -/
theorem map_cayleyTransition {S : Type*} [Ring S] (e : R ≃+* S) (A B C : R) :
    e (cayleyTransition A B C) = cayleyTransition (e A) (e B) (e C) := by
  simp only [cayleyTransition, map_cayleyFormula, map_inverseCayleyFormula]

end Ring

section Banach

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

omit [CompleteSpace R] in
private theorem isUnit_two : IsUnit (2 : R) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)).map
    (algebraMap ℝ R)

/-- The forward Cayley expression is smooth in both operators on its open domain. -/
theorem contDiffAt_cayleyFormula {A B : R} {n : WithTop ℕ∞}
    (h : IsUnit (1 - A * B)) :
    ContDiffAt ℝ n (fun p : R × R ↦ cayleyFormula p.1 p.2) (A, B) := by
  simp only [cayleyFormula_def]
  exact ((contDiffAt_const.add (contDiffAt_fst.mul contDiffAt_snd)).mul
    ((contDiffAt_const.sub (contDiffAt_fst.mul contDiffAt_snd)).inverse h)).neg

/-- The inverse Cayley expression is smooth in its base and coordinate in the Banach norm. -/
theorem contDiffAt_inverseCayleyFormula {A C : R} {n : WithTop ℕ∞}
    (h : IsUnit (1 - C)) :
    ContDiffAt ℝ n (fun p : R × R ↦ inverseCayleyFormula p.1 p.2) (A, C) := by
  exact (contDiffAt_fst.mul (contDiffAt_const.add contDiffAt_snd)).mul
    ((contDiffAt_const.sub contDiffAt_snd).inverse h)

/-- The rational Cayley coordinate is an actual local homeomorphism in any real
Banach algebra, with explicit open source and target and a two-sided inverse. -/
def cayleyOpenPartialHomeomorph (A : R) (hA : A * A = -1) :
    OpenPartialHomeomorph R R where
  toFun := cayleyFormula A
  invFun := inverseCayleyFormula A
  source := {B | IsUnit (1 - A * B)}
  target := {C | IsUnit (1 - C)}
  map_source' := fun _ h ↦ isUnit_one_sub_cayleyFormula A _ isUnit_two h
  map_target' := fun _ h ↦ isUnit_one_sub_mul_inverseCayleyFormula hA _ isUnit_two h
  left_inv' := fun _ h ↦ inverseCayleyFormula_cayleyFormula hA _ isUnit_two h
  right_inv' := fun _ h ↦ cayleyFormula_inverseCayleyFormula hA _ isUnit_two h
  open_source := Units.isOpen.preimage (by fun_prop)
  open_target := Units.isOpen.preimage (by fun_prop)
  continuousOn_toFun := fun B h ↦
    ((contDiffAt_cayleyFormula (n := 0) h).comp B
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt
  continuousOn_invFun := fun C h ↦
    ((contDiffAt_inverseCayleyFormula (n := 0) h).comp C
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt

/-- The chart and its inverse are smooth on their respective open domains. -/
theorem contDiffOn_cayleyOpenPartialHomeomorph (A : R) (hA : A * A = -1)
    (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (cayleyOpenPartialHomeomorph A hA)
        (cayleyOpenPartialHomeomorph A hA).source ∧
      ContDiffOn ℝ n (cayleyOpenPartialHomeomorph A hA).symm
        (cayleyOpenPartialHomeomorph A hA).target := by
  constructor
  · intro B h
    exact ((contDiffAt_cayleyFormula h).comp B
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  · intro C h
    exact ((contDiffAt_inverseCayleyFormula h).comp C
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt

/-- Transition maps are smooth on the precise overlap of their Banach algebra charts. -/
theorem contDiffAt_cayleyTransition (A B : R) {C : R} {n : WithTop ℕ∞}
    (hC : IsUnit (1 - C)) (hB : IsUnit (1 - B * inverseCayleyFormula A C)) :
    ContDiffAt ℝ n (cayleyTransition A B) C := by
  have hi : ContDiffAt ℝ n (inverseCayleyFormula A) C :=
    (contDiffAt_inverseCayleyFormula hC).comp C
      (contDiffAt_const.prodMk contDiffAt_id)
  have hf : ContDiffAt ℝ n (cayleyFormula B) (inverseCayleyFormula A C) :=
    (contDiffAt_cayleyFormula hB).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  exact hf.comp C hi

end Banach

end JainFirst.UREG
