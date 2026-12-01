module

public import JainFirst.Pairwise.NativeTrineRotation
public import JainFirst.RelativeMonotonicity
public import JainFirst.TrineIntersectionSphere

/-! # The doubled projection degrees and the trine periods -/

public noncomputable section

namespace JainFirst.Pairwise.NativeTrineWeights

theorem two_mul_intersection (B : IntegralTrineRelativeSecondHomology) (i : Fin 3) :
    2 * trineIntersection B i = nativeTrineDoubleDegrees B (i + 1) +
      nativeTrineDoubleDegrees B (i + 2) := by
  have h := trineIntersection_sphere_projectionDegrees (nativeTrineDoubleLift B) i
  rw [show trinePair.singularHomologyπ (ModuleCat.of ℤ ℤ) 2 (nativeTrineDoubleLift B) =
    (2 : ℕ) • B from nativeTrineDoubleLift_spec B, map_nsmul] at h
  simpa only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, nativeTrineDoubleDegrees_apply] using h

/-- This also identifies the three exponents of every minimal disc weight. -/
theorem doubleDegree_eq_intersections (B : IntegralTrineRelativeSecondHomology) (i : Fin 3) :
    nativeTrineDoubleDegrees B i = trineIntersection B (i + 1) +
      trineIntersection B (i + 2) - trineIntersection B i := by
  have h₀ := two_mul_intersection B 0
  have h₁ := two_mul_intersection B 1
  have h₂ := two_mul_intersection B 2
  fin_cases i <;> norm_num at h₀ h₁ h₂ ⊢ <;> omega

theorem maslov_eq_doubleDegree_sum (B : IntegralTrineRelativeSecondHomology) :
    trineRelativeMaslov B = 2 * ∑ i, nativeTrineDoubleDegrees B i := by
  rw [trineRelativeMaslov_eq_intersection_sum]
  simp only [Fin.sum_univ_three, doubleDegree_eq_intersections]
  norm_num
  ring

theorem area_eq_doubleDegree_sum (B : IntegralTrineRelativeSecondHomology) :
    trineRelativeArea B = 2 * Real.pi * (∑ i, nativeTrineDoubleDegrees B i : ℤ) := by
  rw [trineRelativeArea_eq_pi_mul_maslov, maslov_eq_doubleDegree_sum]
  push_cast
  ring

/-- The arithmetic of either clean-circle filling, once its cyclic invariance
and Maslov index have been identified geometrically. -/
theorem doubleDegrees_eq_one_of_rotate_fixed (B : IntegralTrineRelativeSecondHomology)
    (hrot : trineRelativeRotate B = B) (hμ : trineRelativeMaslov B = 6) (i : Fin 3) :
    nativeTrineDoubleDegrees B i = 1 := by
  have h₀ := nativeTrineDoubleDegrees_rotate B 0
  have h₁ := nativeTrineDoubleDegrees_rotate B 1
  rw [hrot] at h₀ h₁
  rw [maslov_eq_doubleDegree_sum, Fin.sum_univ_three] at hμ
  change nativeTrineDoubleDegrees B 0 = nativeTrineDoubleDegrees B 2 at h₀
  change nativeTrineDoubleDegrees B 1 = nativeTrineDoubleDegrees B 0 at h₁
  change 2 * (nativeTrineDoubleDegrees B 0 + nativeTrineDoubleDegrees B 1 +
    nativeTrineDoubleDegrees B 2) = 6 at hμ
  rw [← h₀, h₁] at hμ
  have hz : nativeTrineDoubleDegrees B 0 = 1 := by omega
  fin_cases i
  · exact hz
  · exact h₁.trans hz
  · exact h₀.symm.trans hz

theorem cleanCircleCharacter {K : Type*} [Field K] (lambda : Fin 3 → Kˣ)
    (B : IntegralTrineRelativeSecondHomology) (hrot : trineRelativeRotate B = B)
    (hμ : trineRelativeMaslov B = 6) : (nativeTrineCharacter lambda B).toMul = ∏ i, lambda i := by
  simp only [nativeTrineCharacter_apply, doubleDegrees_eq_one_of_rotate_fixed B hrot hμ, zpow_one]

end JainFirst.Pairwise.NativeTrineWeights
