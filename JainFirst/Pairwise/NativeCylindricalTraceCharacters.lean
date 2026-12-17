module

public import JainFirst.Pairwise.NativeCylindricalTraceMonotonicity
import all JainFirst.EquatorTorusHomology

/-!
# Integral periods and unit coefficients on the actual cylindrical trace

The geometric half-Maslov character gives the area lattice and the
multiplicative coefficient character. Its incoming restriction is computed
on every relative torus class. Outgoing Hamiltonian identifications are
separate from these statements.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.GraphTrace

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)

/-- Every incoming coordinate hemisphere has half-Maslov value one. -/
theorem cylindricalTraceHalfMaslov_hemisphere {q : ℝ} (hq : 5 * R < q)
    (v : Fin 2 × Bool) :
    cylindricalTraceHalfMaslov hR hsmall
      (cylindricalTraceModelPush hR hsmall hq (hemisphereClass v)) = 1 := by
  have h := cylindricalTraceHalfMaslov_two_mul hR hsmall
    (cylindricalTraceModelPush hR hsmall hq (hemisphereClass v))
  rw [cylindricalTraceMaslov_hemisphere hR hsmall hq v] at h
  omega

/-- The literal integer half-Maslov character is onto. -/
theorem cylindricalTraceHalfMaslov_surjective :
    Function.Surjective (cylindricalTraceHalfMaslov hR hsmall) := by
  have hq : 5 * R < 5 * R + 1 := by linarith
  let b := cylindricalTraceModelPush hR hsmall hq (hemisphereClass (0, false))
  have hb : cylindricalTraceHalfMaslov hR hsmall b = 1 :=
    cylindricalTraceHalfMaslov_hemisphere hR hsmall hq (0, false)
  intro n
  refine ⟨n • b, ?_⟩
  simp [hb]

/-- The geometric half-Maslov character is the area divided by `2π`. -/
theorem cylindricalTraceRelativeArea_eq_two_pi_mul_halfMaslov (b : ↥((cylindricalTracePair hR).singularHomology Zₘ 2)) :
    cylindricalTraceRelativeArea hR hsmall b =
      (2 * Real.pi) * (cylindricalTraceHalfMaslov hR hsmall b : ℝ) := by
  rw [cylindricalTraceRelativeArea_eq_pi_mul_maslov,
    ← cylindricalTraceHalfMaslov_two_mul]
  push_cast
  ring

/-- The exact image of actual trace integration is `2πℤ`. -/
theorem cylindricalTraceRelativeArea_range (s : ℝ) :
    (∃ b : ↥((cylindricalTracePair hR).singularHomology Zₘ 2), cylindricalTraceRelativeArea hR hsmall b = s) ↔
      ∃ n : ℤ, (2 * Real.pi) * (n : ℝ) = s := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨cylindricalTraceHalfMaslov hR hsmall b,
      (cylindricalTraceRelativeArea_eq_two_pi_mul_halfMaslov hR hsmall b).symm⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨b, hb⟩ := cylindricalTraceHalfMaslov_surjective hR hsmall n
    exact ⟨b, (cylindricalTraceRelativeArea_eq_two_pi_mul_halfMaslov hR hsmall b).trans
      (by rw [hb])⟩

/-- Every positive geometric trace period is at least `2π`. -/
theorem cylindricalTraceRelativeArea_ge_two_pi (b : ↥((cylindricalTracePair hR).singularHomology Zₘ 2))
    (hb : 0 < cylindricalTraceRelativeArea hR hsmall b) :
    2 * Real.pi ≤ cylindricalTraceRelativeArea hR hsmall b := by
  rw [cylindricalTraceRelativeArea_eq_two_pi_mul_halfMaslov] at hb ⊢
  have hp : 0 < 2 * Real.pi := by positivity
  have hn : 0 < (cylindricalTraceHalfMaslov hR hsmall b : ℝ) :=
    (mul_pos_iff_of_pos_left hp).mp hb
  have hi : (1 : ℤ) ≤ cylindricalTraceHalfMaslov hR hsmall b := by
    have hpos : (0 : ℤ) < cylindricalTraceHalfMaslov hR hsmall b := by exact_mod_cast hn
    omega
  have hr : (1 : ℝ) ≤ (cylindricalTraceHalfMaslov hR hsmall b : ℝ) := by exact_mod_cast hi
  nlinarith

/-- On every incoming torus class, the exponent is the sum of its four
integral hemisphere coordinates. -/
theorem cylindricalTraceHalfMaslov_incoming {q : ℝ} (hq : 5 * R < q)
    (a : EquatorTorusH₂ 2) :
    cylindricalTraceHalfMaslov hR hsmall (cylindricalTraceModelPush hR hsmall hq a) =
      ∑ v : Fin 2 × Bool, (torusHemisphereDegree v a : ℤ) := by
  have h := ConcreteCategory.congr_hom (cylindricalTraceMaslov_eq_equatorTorus hR hsmall hq) a
  change cylindricalTraceRelativeMaslov hR hsmall
    (cylindricalTraceModelPush hR hsmall hq a) = equatorTorusRelativeMaslov 2 a at h
  rw [← cylindricalTraceHalfMaslov_two_mul, equatorTorusRelativeMaslov_eq_sum] at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h

variable {A : Type*} [CommGroup A]

/-- Unit-valued coefficients on all relative classes of the actual trace. -/
@[expose] def cylindricalTraceWeight (ζ : A) :
    Multiplicative (↥((cylindricalTracePair hR).singularHomology Zₘ 2)) →* A where
  toFun b := ζ ^ cylindricalTraceHalfMaslov hR hsmall (Multiplicative.toAdd b)
  map_one' := by simp
  map_mul' a b := by simp [zpow_add]

@[simp] theorem cylindricalTraceWeight_ofAdd (ζ : A) (b : ↥((cylindricalTracePair hR).singularHomology Zₘ 2)) :
    cylindricalTraceWeight hR hsmall ζ (Multiplicative.ofAdd b) =
      ζ ^ cylindricalTraceHalfMaslov hR hsmall b := rfl

/-- The incoming coefficient is prescribed on the whole relative group,
not only on the four hemisphere generators. -/
theorem cylindricalTraceWeight_incoming (ζ : A) {q : ℝ} (hq : 5 * R < q)
    (a : EquatorTorusH₂ 2) :
    cylindricalTraceWeight hR hsmall ζ
      (Multiplicative.ofAdd (cylindricalTraceModelPush hR hsmall hq a)) =
        ζ ^ (∑ v : Fin 2 × Bool, (torusHemisphereDegree v a : ℤ)) := by
  rw [cylindricalTraceWeight_ofAdd, cylindricalTraceHalfMaslov_incoming]

/-- All four actual incoming hemispheres have coefficient `ζ`. -/
theorem cylindricalTraceWeight_hemisphere (ζ : A) {q : ℝ} (hq : 5 * R < q)
    (v : Fin 2 × Bool) :
    cylindricalTraceWeight hR hsmall ζ
      (Multiplicative.ofAdd (cylindricalTraceModelPush hR hsmall hq (hemisphereClass v))) = ζ := by
  rw [cylindricalTraceWeight_ofAdd, cylindricalTraceHalfMaslov_hemisphere, zpow_one]

/-- Adding the two hemispheres of either factor gives its sphere weight. -/
theorem cylindricalTraceWeight_factorSphere (ζ : A) {q : ℝ} (hq : 5 * R < q)
    (i : Fin 2) :
    cylindricalTraceWeight hR hsmall ζ
      (Multiplicative.ofAdd (cylindricalTraceModelPush hR hsmall hq
        (hemisphereClass (i, false) + hemisphereClass (i, true)))) = ζ ^ (2 : ℕ) := by
  simp only [cylindricalTraceWeight_ofAdd, map_add,
    cylindricalTraceHalfMaslov_hemisphere, one_add_one_eq_two, zpow_ofNat]

end JainFirst.Pairwise.GraphTrace
