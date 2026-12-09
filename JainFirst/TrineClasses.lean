module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relative class arithmetic of the trine

The relative homology calculation uses the exact sequence of the pair, three relative
classes meeting the three diagonals singly, and the intersection matrix on the sphere
classes. The following argument constructs the integral relative basis from those data.
-/

public section

open scoped BigOperators

namespace JainFirst

/-- The matrix whose columns are the intersection vectors of the three sphere classes. -/
abbrev sphereIntersections (x : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![x 1 + x 2, x 2 + x 0, x 0 + x 1]

private theorem sphereIntersections_injective : Function.Injective sphereIntersections := by
  intro x y h
  have h₀ : x 1 + x 2 = y 1 + y 2 := congrFun h 0
  have h₁ : x 2 + x 0 = y 2 + y 0 := congrFun h 1
  have h₂ : x 0 + x 1 = y 0 + y 1 := congrFun h 2
  funext i
  fin_cases i
  · change x 0 = y 0
    omega
  · change x 1 = y 1
    omega
  · change x 2 = y 2
    omega

/-- The sphere intersection matrix has image precisely the lattice of even coordinate sum. -/
theorem exists_sphereIntersections_eq_iff (y : Fin 3 → ℤ) :
    (∃ x, sphereIntersections x = y) ↔ Even (y 0 + y 1 + y 2) := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x 0 + x 1 + x 2, ?_⟩
    change (x 1 + x 2) + (x 2 + x 0) + (x 0 + x 1) = _
    omega
  · rintro ⟨s, hs⟩
    refine ⟨![s - y 0, s - y 1, s - y 2], ?_⟩
    funext i
    fin_cases i <;> simp [sphereIntersections] <;> omega

private theorem map_sum_relative_basis {A : Type*} [AddCommGroup A]
    (I : A →+ (Fin 3 → ℤ)) (B : Fin 3 → A) (hB : ∀ i, I (B i) = Pi.single i 1)
    (x : Fin 3 → ℤ) : I (∑ i, x i • B i) = x := by
  simp only [map_sum, map_zsmul, hB]
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · simp

/-- Under the relative exactness and intersection hypotheses of the trine calculation,
intersection with the three diagonals gives integral coordinates on the relative classes. -/
theorem relative_intersection_bijective {A : Type*} [AddCommGroup A]
    (s : (Fin 3 → ℤ) →+ A) (boundary : A →+ ZMod 2) (I : A →+ (Fin 3 → ℤ))
    (B : Fin 3 → A) (hexact : ∀ a, boundary a = 0 → ∃ x, s x = a)
    (hs : ∀ x, I (s x) = sphereIntersections x)
    (hB : ∀ i, I (B i) = Pi.single i 1) (hboundary : boundary (B 0) = 1) :
    Function.Bijective I := by
  constructor
  · have hker (a : A) (ha : I a = 0) : a = 0 := by
      by_cases h : boundary a = 0
      · obtain ⟨x, rfl⟩ := hexact a h
        have hx : sphereIntersections x = sphereIntersections 0 := by
          rw [← hs, ha]
          funext i
          fin_cases i <;> decide
        rw [sphereIntersections_injective hx, map_zero]
      · have h' : boundary a = 1 := by
          generalize boundary a = j at h ⊢
          fin_cases j
          · exact (h rfl).elim
          · rfl
        obtain ⟨x, hx⟩ := hexact (a - B 0) (by rw [map_sub, h', hboundary, sub_self])
        have hI : sphereIntersections x = -(Pi.single 0 1 : Fin 3 → ℤ) := by
          rw [← hs, hx, map_sub, ha, hB, zero_sub]
        have hEven := (exists_sphereIntersections_eq_iff _).mp ⟨x, hI⟩
        norm_num [Pi.single_apply] at hEven
    intro x y hxy
    exact sub_eq_zero.mp (hker (x - y) (by rw [map_sub, hxy, sub_self]))
  · intro y
    exact ⟨∑ i : Fin 3, y i • B i, map_sum_relative_basis I B hB y⟩

/-- In relative coordinates each factor sphere is the sum of the two other disc classes.
The indices are cyclic in `Fin 3`. -/
theorem sphere_eq_add_discClasses {A : Type*} [AddCommGroup A]
    (s : (Fin 3 → ℤ) →+ A) (I : A →+ (Fin 3 → ℤ)) (B : Fin 3 → A)
    (hI : Function.Injective I) (hs : ∀ x, I (s x) = sphereIntersections x)
    (hB : ∀ i, I (B i) = Pi.single i 1) (i : Fin 3) :
    s (Pi.single i 1) = B (i + 1) + B (i + 2) := by
  apply hI
  rw [hs, map_add, hB, hB]
  funext j
  fin_cases i <;> fin_cases j <;> decide

/-- An additive invariant of relative classes is determined by its values on the disc basis. -/
theorem relative_addHom_eq_sum {A G : Type*} [AddCommGroup A] [AddCommGroup G]
    (I : A →+ (Fin 3 → ℤ)) (B : Fin 3 → A) (hI : Function.Injective I)
    (hB : ∀ i, I (B i) = Pi.single i 1) (f : A →+ G) (a : A) :
    f a = ∑ i, I a i • f (B i) := by
  have h : a = ∑ i, I a i • B i := hI (map_sum_relative_basis I B hB (I a)).symm
  exact (congrArg f h).trans (by simp)

/-- The area and Maslov values on the factor spheres determine them on every relative class.
The input `I` is the injective diagonal-intersection map. -/
theorem relative_area_and_maslov {A : Type*} [AddCommGroup A]
    (s : (Fin 3 → ℤ) →+ A) (I : A →+ (Fin 3 → ℤ)) (B : Fin 3 → A)
    (hI : Function.Injective I) (hs : ∀ x, I (s x) = sphereIntersections x)
    (hB : ∀ i, I (B i) = Pi.single i 1) (area : A →+ ℝ) (maslov : A →+ ℤ)
    (harea : ∀ i, area (s (Pi.single i 1)) = 4 * Real.pi)
    (hmaslov : ∀ i, maslov (s (Pi.single i 1)) = 4) :
    (∀ i, area (B i) = 2 * Real.pi ∧ maslov (B i) = 2) ∧
    ∀ a, area a = Real.pi * (maslov a : ℝ) ∧ maslov a = 2 * ∑ i, I a i := by
  have hArea (i : Fin 3) : area (B (i + 1)) + area (B (i + 2)) = 4 * Real.pi := by
    rw [← map_add, ← sphere_eq_add_discClasses s I B hI hs hB]
    exact harea i
  have hMaslov (i : Fin 3) : maslov (B (i + 1)) + maslov (B (i + 2)) = 4 := by
    rw [← map_add, ← sphere_eq_add_discClasses s I B hI hs hB]
    exact hmaslov i
  have ha₀ : area (B 1) + area (B 2) = 4 * Real.pi := hArea 0
  have ha₁ : area (B 2) + area (B 0) = 4 * Real.pi := hArea 1
  have ha₂ : area (B 0) + area (B 1) = 4 * Real.pi := hArea 2
  have hμ₀ : maslov (B 1) + maslov (B 2) = 4 := hMaslov 0
  have hμ₁ : maslov (B 2) + maslov (B 0) = 4 := hMaslov 1
  have hμ₂ : maslov (B 0) + maslov (B 1) = 4 := hMaslov 2
  have hValues (i : Fin 3) : area (B i) = 2 * Real.pi ∧ maslov (B i) = 2 := by
    have h₀ : area (B 0) = 2 * Real.pi ∧ maslov (B 0) = 2 := ⟨by linarith, by omega⟩
    have h₁ : area (B 1) = 2 * Real.pi ∧ maslov (B 1) = 2 := ⟨by linarith, by omega⟩
    have h₂ : area (B 2) = 2 * Real.pi ∧ maslov (B 2) = 2 := ⟨by linarith, by omega⟩
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  refine ⟨hValues, fun a => ?_⟩
  have hIndex : maslov a = 2 * ∑ i, I a i := by
    rw [relative_addHom_eq_sum I B hI hB, Finset.mul_sum]
    simp only [(hValues _).2, zsmul_eq_mul, Int.cast_id, mul_comm]
  refine ⟨?_, hIndex⟩
  rw [relative_addHom_eq_sum I B hI hB, hIndex, Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
  simp only [(hValues _).1, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul, ← Finset.sum_mul]
  ring

end JainFirst
