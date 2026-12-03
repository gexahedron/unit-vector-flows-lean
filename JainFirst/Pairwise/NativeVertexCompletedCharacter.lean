module

public import JainFirst.Pairwise.NativeVertexSwapIntegerDegrees
public import JainFirst.Pairwise.NativeCoefficientModuli
public import JainFirst.Pairwise.LaurentCoefficientUnits
import all JainFirst.Pairwise.NativeVertexSwapDegrees
import all JainFirst.Pairwise.NativeVertexSwapIntegerDegrees

/-!
# One native integer evaluation for all coefficient fields

Specialize the already constructed integer degree vector, rather than choosing
a new cohomological lift after each coefficient change. Coefficient naturality
then holds on every open class. Completing each degree unit once gives the
whole Laurent monomial, so closed-character comparison supplies one endpoint
unit for both its scalar coefficient and its degree.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.NativeTorusWeights

open DiscreteLaurentCounts

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "P" => PolygonClass (TopCat.of TrineProduct) nativeLabels

variable {K L : Type} [Field K] [Field L]

/-- Specialize the same actual integer evaluation in every coefficient field. -/
def nativeDegreeEvaluation (lambda : Fin 3 → Kˣ) : P →ₗ[ℤ] Additive Kˣ :=
  (CanonicalDoubleWeights.sphereRootCharacter lambda).toIntLinearMap.comp nativePolygonDegrees

/-- The unit character of the common integer evaluation. -/
def nativeDegreeWeight (lambda : Fin 3 → Kˣ) (a : P) : Kˣ :=
  (nativeDegreeEvaluation lambda a).toMul

@[simp] theorem nativeDegreeWeight_apply (lambda : Fin 3 → Kˣ) (a : P) :
    nativeDegreeWeight lambda a = ∏ i, lambda i ^ nativePolygonDegrees a i := rfl

theorem nativeDegreeEvaluation_disc (lambda : Fin 3 → Kˣ) (b : Bool)
    (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)) :
    nativeDegreeEvaluation lambda
      (PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b B) =
        nativeLabelCharacter lambda b B := by
  change CanonicalDoubleWeights.sphereRootCharacter lambda
    (nativePolygonDegrees
      (PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b B)) = _
  rw [nativePolygonDegrees_disc]
  cases b <;> rfl

theorem nativeDegreeWeight_add (lambda : Fin 3 → Kˣ) (a b : P) :
    nativeDegreeWeight lambda (a + b) = nativeDegreeWeight lambda a * nativeDegreeWeight lambda b := by
  change (nativeDegreeEvaluation lambda (a + b)).toMul = _
  rw [map_add]
  rfl

theorem nativeDegreeWeight_sub (lambda : Fin 3 → Kˣ) (a b : P) :
    nativeDegreeWeight lambda (a - b) = nativeDegreeWeight lambda a / nativeDegreeWeight lambda b := by
  change (nativeDegreeEvaluation lambda (a - b)).toMul = _
  rw [map_sub]
  rfl

/-- Coefficient change commutes exactly with the chosen character, including
on open classes. There is no second independently chosen lift to compare. -/
theorem nativeDegreeWeight_map (f : K →+* L) (lambda : Fin 3 → Kˣ) (a : P) :
    Units.map f.toMonoidHom (nativeDegreeWeight lambda a) =
      nativeDegreeWeight (fun i ↦ Units.map f.toMonoidHom (lambda i)) a := by
  simp only [nativeDegreeWeight_apply, map_prod, map_zpow]

/-- The common integer evaluation agrees with the existing native evaluation
on every closed class. -/
theorem nativeDegreeWeight_eq_closed (lambda : Fin 3 → Kˣ) (a : P)
    (ha : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a = 0) :
    nativeDegreeWeight lambda a = nativePolygonWeight lambda a :=
  congrArg Additive.toMul (nativeEvaluation_agree_closed lambda
    (nativeDegreeEvaluation lambda) (nativeDegreeEvaluation_disc lambda) a ha)

/-- One completed degree unit; this does not introduce another series variable. -/
def nativeCompletedUnit (lambda : Kˣ) : (LaurentSeries K)ˣ := monomialUnit 1 lambda

/-- The actual completed native weight, obtained by specializing the original
integer vector directly in the completed field. -/
def nativeCompletedWeight (lambda : Fin 3 → Kˣ) (a : P) : (LaurentSeries K)ˣ :=
  nativeDegreeWeight (fun i ↦ nativeCompletedUnit (lambda i)) a

/-- Reading its monomial recovers exactly the original coefficient and total
integer degree. This identity supplies the geometric summability interface. -/
theorem nativeCompletedWeight_eq_monomial (lambda : Fin 3 → Kˣ) (a : P) :
    nativeCompletedWeight lambda a =
      monomialUnit (nativePolygonTotalDegree a) (nativeDegreeWeight lambda a) := by
  simp only [nativeCompletedWeight, nativeDegreeWeight_apply, nativeCompletedUnit,
    monomialUnit_zpow, mul_one, nativePolygonTotalDegree_apply]
  exact monomialUnit_prod _ _ _

/-- Naturality of the completed units for the original coefficient map. -/
theorem nativeCompletedUnit_map (f : K →+* L) (lambda : Kˣ) :
    Units.map (coefficientMap f).toMonoidHom (nativeCompletedUnit lambda) =
      nativeCompletedUnit (Units.map f.toMonoidHom lambda) :=
  map_monomialUnit f 1 lambda

/-- Closed-class factor-swap covariance of the coherent character. -/
theorem nativeDegreeWeight_swap_closed (lambda : Fin 3 → Kˣ) (a : P)
    (ha : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a = 0) :
    nativeDegreeWeight lambda (nativeSwapLabelledClassMap a) =
      nativeDegreeWeight (lambda ∘ NativeTrineWeights.trineSwapIndex) a := by
  simp only [nativeDegreeWeight_apply, nativePolygonDegrees_swap_closed a ha,
    Fin.prod_univ_three, comp_apply]
  change lambda 0 ^ nativePolygonDegrees a 0 *
      lambda 1 ^ nativePolygonDegrees a 2 * lambda 2 ^ nativePolygonDegrees a 1 =
    lambda 0 ^ nativePolygonDegrees a 0 *
      lambda 2 ^ nativePolygonDegrees a 1 * lambda 1 ^ nativePolygonDegrees a 2
  ac_rfl

/-- Over any field, the actual swap and a matching coefficient automorphism
agree on every closed labelled class. -/
theorem nativeDegreeWeight_swap_semilinear_closed (lambda : Fin 3 → Kˣ) (σ : K ≃+* K)
    (hσ : ∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (NativeTrineWeights.trineSwapIndex i))
    (a : P) (ha : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a = 0) :
    nativeDegreeWeight lambda (nativeSwapLabelledClassMap a) =
      Units.map σ.toMonoidHom (nativeDegreeWeight lambda a) := by
  rw [nativeDegreeWeight_swap_closed lambda a ha, nativeDegreeWeight_map]
  congr 1
  funext i
  exact (hσ i).symm

/-- The full semilinear discrepancy depends only on the actual end chain.
Apply this theorem in the completed field to handle degree and coefficient
together, without a separate integer-shift comparison. -/
theorem nativeDegreeWeight_swap_ratio_same_boundary (lambda : Fin 3 → Kˣ) (σ : K ≃+* K)
    (hσ : ∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (NativeTrineWeights.trineSwapIndex i))
    (a b : P) (hab : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a =
      PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels b) :
    nativeDegreeWeight lambda (nativeSwapLabelledClassMap a) /
        Units.map σ.toMonoidHom (nativeDegreeWeight lambda a) =
      nativeDegreeWeight lambda (nativeSwapLabelledClassMap b) /
        Units.map σ.toMonoidHom (nativeDegreeWeight lambda b) := by
  have hz : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  have h := nativeDegreeWeight_swap_semilinear_closed lambda σ hσ (a - b) hz
  rw [map_sub, nativeDegreeWeight_sub, nativeDegreeWeight_sub, map_div] at h
  apply div_eq_div_iff_mul_eq_mul.mpr
  simpa only [mul_comm] using div_eq_div_iff_mul_eq_mul.mp h

/-- The same endpoint comparison relates the canonical completed character
to the existing native unit evaluation at the completed degree units. -/
theorem nativeCompletedWeight_ratio_same_boundary (lambda : Fin 3 → Kˣ) (a b : P)
    (hab : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a =
      PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels b) :
    nativeCompletedWeight lambda a /
        nativePolygonWeight (fun i ↦ nativeCompletedUnit (lambda i)) a =
      nativeCompletedWeight lambda b /
        nativePolygonWeight (fun i ↦ nativeCompletedUnit (lambda i)) b := by
  exact congrArg Additive.toMul (nativeEvaluation_difference_same_boundary
    (fun i ↦ nativeCompletedUnit (lambda i))
    (nativeDegreeEvaluation (fun i ↦ nativeCompletedUnit (lambda i)))
    (nativeDegreeEvaluation_disc _) a b hab)

end JainFirst.Pairwise.NativeTorusWeights
