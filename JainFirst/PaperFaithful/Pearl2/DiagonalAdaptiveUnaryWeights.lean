module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryClassTable
public import JainFirst.LocalPearlCounts
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryClassTable
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumSelection
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighClasses
import all JainFirst.LocalPearlCounts
import JainFirst.PSSClassCounts

/-! Factor the exact selected counts and specialize them to the manuscript's weights. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Function TauCeti
open JainFirst.Floer JainFirst.FloerCountData
open scoped BigOperators Classical LaurentPolynomial

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryOperationSelection AdaptiveUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- The sum of the three actual minimal diagonal disc classes. -/
def diagonalClassSum : AddMonoidAlgebra (ZMod 2) IntegralTrineRelativeSecondHomology :=
  ∑ j : Fin 3, AddMonoidAlgebra.single (trineDiagonalBasis j) 1

private theorem classCount_eq_fin3_sum (label : Fin 3 → IntegralTrineRelativeSecondHomology) :
    modTwoClassCount label = ∑ j : Fin 3, AddMonoidAlgebra.single (label j) 1 := by
  unfold modTwoClassCount
  rw [Subsingleton.elim (Fintype.ofFinite (Fin 3)) (inferInstance : Fintype (Fin 3))]

private theorem actualUnaryCount_of_equiv (D : Family) (i z : Fin 4)
    (e : (withAdaptivePureUnary D).moduli 1 ![i] z ≃ Fin 3)
    (label : Fin 3 → IntegralTrineRelativeSecondHomology)
    (h : ∀ a, (withAdaptivePureUnary D).relClass 1 ![i] z a = label (e a)) :
    actualUnaryCount D i z = ∑ j : Fin 3, AddMonoidAlgebra.single (label j) 1 := by
  let := minimumSelection_unary_slot_finite D i z
  rw [actualUnaryCount, ← classCount_eq_fin3_sum]
  apply PSS.classCount_equiv ((unaryEquiv D ![i] z).symm.trans e)
  intro a
  have he := unaryEquiv_class D ![i] z ((unaryEquiv D ![i] z).symm a)
  rw [Equiv.apply_symm_apply] at he
  exact he.trans (h _)

theorem actualUnaryCount_one_zero (D : Family) : actualUnaryCount D 1 0 = diagonalClassSum :=
  actualUnaryCount_of_equiv D 1 0 (adaptiveFirstIndex D) trineDiagonalBasis (adaptiveFirstIndex_class D)

theorem actualUnaryCount_three_two (D : Family) : actualUnaryCount D 3 2 = diagonalClassSum :=
  actualUnaryCount_of_equiv D 3 2 (topEquiv D) trineDiagonalBasis (topEquiv_class D)

private def matchedOfIndex : Fin 3 → MatchedIndices :=
  ![⟨(1, 0), Or.inl ⟨rfl, Or.inl rfl⟩⟩,
    ⟨(1, 1), Or.inl ⟨rfl, Or.inr rfl⟩⟩,
    ⟨(2, 1), Or.inr ⟨rfl, rfl⟩⟩]

private def matchedEquivIndex : Fin 3 ≃ MatchedIndices :=
  Equiv.ofBijective matchedOfIndex ⟨by decide, by
    rintro ⟨⟨i, j⟩, h⟩
    have hs : (i = 1 ∧ (j = 0 ∨ j = 1)) ∨ (i = 2 ∧ j = 1) := h
    rcases hs with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩⟩

private theorem matchedEquivIndex_class (j : Fin 3) :
    matchedClass (matchedEquivIndex j) = trineDiagonalBasis 1 + trineDiagonalBasis j := by
  fin_cases j
  · rfl
  · rfl
  · exact add_comm _ _

private def completeHighIndex (D : Family) : (withAdaptivePureUnary D).moduli 1 ![3] 0 ≃ Fin 3 :=
  (completeHighUnaryEquiv D).trans (highTwoDiscEquiv.symm.trans (toMatchedIndices.trans matchedEquivIndex.symm))

private theorem completeHighIndex_class (D : Family) (a : (withAdaptivePureUnary D).moduli 1 ![3] 0) :
    (withAdaptivePureUnary D).relClass 1 ![3] 0 a =
      trineDiagonalBasis 1 + trineDiagonalBasis (completeHighIndex D a) := by
  let b := highTwoDiscEquiv.symm (completeHighUnaryEquiv D a)
  have h₁ : (withAdaptivePureUnary D).relClass 1 ![3] 0 a = matchedClass (toMatchedIndices b) := by
    rw [← completeHighUnaryEquiv_class]
    have he := highTwoDiscEquiv_class b
    rw [show highTwoDiscEquiv b = completeHighUnaryEquiv D a from Equiv.apply_symm_apply _ _] at he
    exact he
  rw [h₁, ← matchedEquivIndex_class (completeHighIndex D a)]
  change matchedClass (toMatchedIndices b) = matchedClass (matchedEquivIndex (matchedEquivIndex.symm _))
  rw [Equiv.apply_symm_apply]

/-- The three actual high two-disc configurations factor by the middle
diagonal class, retaining their full integral classes. -/
theorem actualUnaryCount_three_zero (D : Family) :
    actualUnaryCount D 3 0 = AddMonoidAlgebra.single (trineDiagonalBasis 1) 1 * diagonalClassSum := by
  rw [actualUnaryCount_of_equiv D 3 0 (completeHighIndex D)
      (fun j ↦ trineDiagonalBasis 1 + trineDiagonalBasis j) (completeHighIndex_class D),
    diagonalClassSum, Finset.mul_sum]
  simp only [AddMonoidAlgebra.single_mul_single, mul_one]

/-- Every actual unary entry vanishes after any coefficient specialization
that kills the three-term diagonal sum. -/
theorem actualUnaryCount_map_eq_zero (D : Family) {R : Type*} [Semiring R]
    (φ : AddMonoidAlgebra (ZMod 2) IntegralTrineRelativeSecondHomology →+* R)
    (h : φ diagonalClassSum = 0) (i z : Fin 4) : φ (actualUnaryCount D i z) = 0 := by
  by_cases hs : (i = 1 ∧ z = 0) ∨ (i = 3 ∧ z = 2) ∨ (i = 3 ∧ z = 0)
  · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [actualUnaryCount_one_zero, h]
    · rw [actualUnaryCount_three_two, h]
    · rw [actualUnaryCount_three_zero, map_mul, h, mul_zero]
  · rw [actualUnaryCount_eq_zero_of_off_support D i z hs, map_zero]

variable {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]

theorem diagonalClassSum_weight_zero {q : Fin 3 → Kˣ}
    (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ)) (trineSphereBackground q))
    (hq : ∑ j, ((q j : K)⁻¹) = 0) :
    weightedLaurentSpecialization β.evaluate.toAddMonoidHom trineMaslovExponent diagonalClassSum = 0 := by
  rw [diagonalClassSum, trineLaurent_map_sum_basis β (fun _ ↦ 1)]
  simp only [map_one, one_mul, trineDiscWeight_sum_eq_zero hq β, AddMonoidAlgebra.single_zero]

/-- All weighted unary coefficients of this physical selector are zero,
including the top-to-minimum coefficient, with the Laurent degree retained. -/
theorem actualUnaryLaurent_eq_zero (D : Family) {q : Fin 3 → Kˣ}
    (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ)) (trineSphereBackground q))
    (hq : ∑ j, ((q j : K)⁻¹) = 0) (i z : Fin 4) :
    weightedLaurentSpecialization β.evaluate.toAddMonoidHom trineMaslovExponent (actualUnaryCount D i z) = 0 :=
  actualUnaryCount_map_eq_zero D _ (diagonalClassSum_weight_zero β hq) i z

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
