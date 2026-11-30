module

public import JainFirst.PaperFaithful.Pearl.SourceStatements
public import JainFirst.PSSMaslovCover
public import JainFirst.Native.SliceTriangleCounts
import all JainFirst.LaurentPearl
import all JainFirst.LocalPearlCounts
import all JainFirst.TrineFloerWeights
import all JainFirst.Native.SliceTriangleCounts

/-!
# The class-refinement obligation is mathematically necessary

Buhovsky's source coefficients retain only the Maslov exponent. The graph's trine
character distinguishes actual Maslov-two disc classes with the same exponent.
Consequently no function of the collapsed count, even a nonlinear function, recovers
the weighted count. AD04/AD05 cannot be omitted from a source-faithful root.

The witness below consists of individual positive diagonal classes, not an arbitrary
nonzero Maslov-zero relative class. Thus the obstruction persists on the positive
class support allowed by BC12.
-/

public noncomputable section

open CategoryTheory
open scoped BigOperators LaurentPolynomial

namespace JainFirst.PaperFaithful

section General

variable {Λ k : Type} [AddCommMonoid Λ] [Field k] [CharP k 2]

/-- LI03/AD04: equal Maslov exponents do not identify weighted class monomials.
Both sides are the actual coefficient-specialization homomorphisms already used
by the pearl lane. No arbitrary coefficient map is substituted. -/
theorem weightedMonomials_distinguished_by_character
    (w : Λ →+ Additive kˣ) (exponent : Λ →+ ℤ) (B C : Λ)
    (he : exponent B = exponent C) (hw : w B ≠ w C) :
    FloerCountData.weightedLaurentSpecialization (0 : Λ →+ Additive kˣ) exponent
        (AddMonoidAlgebra.single B (1 : ZMod 2)) =
      FloerCountData.weightedLaurentSpecialization (0 : Λ →+ Additive kˣ) exponent
        (AddMonoidAlgebra.single C (1 : ZMod 2)) ∧
    FloerCountData.weightedLaurentSpecialization w exponent
        (AddMonoidAlgebra.single B (1 : ZMod 2)) ≠
      FloerCountData.weightedLaurentSpecialization w exponent
        (AddMonoidAlgebra.single C (1 : ZMod 2)) := by
  constructor
  · simp only [FloerCountData.weightedLaurentSpecialization_single, he,
      AddMonoidHom.zero_apply]
  · intro h
    have hcoeff := congrArg (fun p : k[T;T⁻¹] ↦ p.coeff (exponent C)) h
    simp only [FloerCountData.weightedLaurentSpecialization_single, he, map_one,
      one_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hcoeff
    exact hw (Additive.toMul.injective (Units.ext hcoeff))

/-- LI03/AD04/AD05: a Maslov-collapsed coefficient has no universal recovery function
when two equally indexed classes have distinct character values. This rules out
recovering the required twist by a later scalar specialization of the collapsed data. -/
theorem no_weightedRecovery_of_sameExponent
    (w : Λ →+ Additive kˣ) (exponent : Λ →+ ℤ) (B C : Λ)
    (he : exponent B = exponent C) (hw : w B ≠ w C) :
    ¬ ∃ recover : k[T;T⁻¹] → k[T;T⁻¹],
      ∀ a : AddMonoidAlgebra (ZMod 2) Λ,
        recover (FloerCountData.weightedLaurentSpecialization
          (0 : Λ →+ Additive kˣ) exponent a) =
            FloerCountData.weightedLaurentSpecialization w exponent a := by
  obtain ⟨heq, hne⟩ := weightedMonomials_distinguished_by_character w exponent B C he hw
  rintro ⟨recover, h⟩
  exact hne ((h (AddMonoidAlgebra.single B 1)).symm.trans
    ((congrArg recover heq).trans (h (AddMonoidAlgebra.single C 1))))

end General

section Trine

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {q : Fin 3 → kˣ}
  (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground q))
  (hq : ∑ i, ((q i : k)⁻¹) = 0)

include hq

/-- AD04/AD05: the three actual positive trine disc classes have equal Maslov
exponent, but at least two have unequal values under every compatible relative lift.
The coefficient units and the compatible-weight equation exclude a zero witness. -/
theorem trine_exists_distinguished_positive_classes :
    ∃ i : Fin 3,
      trineMaslovExponent (trineDiagonalBasis i) =
        trineMaslovExponent (trineDiagonalBasis 0) ∧
      β.evaluate (trineDiagonalBasis i) ≠ β.evaluate (trineDiagonalBasis 0) := by
  have hne : ∃ i : Fin 3,
      β.evaluate (trineDiagonalBasis i) ≠ β.evaluate (trineDiagonalBasis 0) := by
    by_contra! h
    have hs := trineDiscWeight_sum_eq_zero hq β
    change ∑ i, ((Additive.toMul (β.evaluate (trineDiagonalBasis i))) : kˣ).val = 0 at hs
    simp_rw [h] at hs
    rw [Fin.sum_univ_three] at hs
    have hz : (Additive.toMul (β.evaluate (trineDiagonalBasis 0)) : kˣ).val = 0 := by
      simpa only [CharTwo.add_self_eq_zero, zero_add, add_zero] using hs
    exact Units.ne_zero _ hz
  obtain ⟨i, hi⟩ := hne
  refine ⟨i, ?_, hi⟩
  have hB := trineRelativeMaslov_eq_exponent (trineDiagonalBasis i)
  have hC := trineRelativeMaslov_eq_exponent (trineDiagonalBasis 0)
  rw [trineRelativeMaslov_diagonalBasis] at hB hC
  change (2 : ℤ) = 2 * trineMaslovExponent (trineDiagonalBasis i) at hB
  change (2 : ℤ) = 2 * trineMaslovExponent (trineDiagonalBasis 0) at hC
  omega

/-- AD04/AD05: even a nonlinear postprocessing of the source's Maslov-only counts
cannot produce the graph's weighted class counts. The witness uses the actual
compatible trine brane and actual positive Maslov-two classes. -/
theorem trine_no_weightedRecovery_of_Maslov_count :
    ¬ ∃ recover : k[T;T⁻¹] → k[T;T⁻¹],
      ∀ a : AddMonoidAlgebra (ZMod 2) IntegralTrineRelativeSecondHomology,
        recover (FloerCountData.weightedLaurentSpecialization
          (0 : IntegralTrineRelativeSecondHomology →+ Additive kˣ)
          trineMaslovExponent a) =
            FloerCountData.weightedLaurentSpecialization β.evaluate.toAddMonoidHom
              trineMaslovExponent a := by
  obtain ⟨i, he, hw⟩ := trine_exists_distinguished_positive_classes β hq
  exact no_weightedRecovery_of_sameExponent β.evaluate.toAddMonoidHom trineMaslovExponent
    (trineDiagonalBasis i) (trineDiagonalBasis 0) he hw

end Trine

/-- CE04/AD03: count the actual fixed-product one-point evaluation fibre in its
integral diagonal class. Every contributing configuration is an actual marked-disc
orbit; this definition does not use a manufactured finite presentation. -/
def trineEvaluationClassCount (p : Floer.triangle) (i : Fin 3) :
    AddMonoidAlgebra (ZMod 2) IntegralTrineRelativeSecondHomology :=
  Floer.modTwoClassCount
    (fun _ : Floer.DiscEvaluationFiber (L := Floer.triangle) Floer.triangleProductStructure
      (trineDiagonalBasis i) p ↦ trineDiagonalBasis i)

/-- DS08/CE04/AD03: each actual classwise evaluation fibre has one orbit. Thus its
full integral class count is the corresponding monomial, not merely a parity total. -/
theorem trineEvaluationClassCount_eq_single (p : Floer.triangle) (i : Fin 3) :
    trineEvaluationClassCount p i = AddMonoidAlgebra.single (trineDiagonalBasis i) 1 := by
  classical
  let T := Floer.DiscEvaluationFiber (L := Floer.triangle) Floer.triangleProductStructure
    (trineDiagonalBasis i) p
  let := Fintype.ofFinite T
  change (∑ _ : T, AddMonoidAlgebra.single (trineDiagonalBasis i) (1 : ZMod 2)) = _
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Native.Slice.Block.card_triangleClassFiber i p, one_nsmul]

/-- AD04/AD05: the failure of Maslov-only recovery occurs for the actual positive
trine evaluation counts. Both compared count fibres are nonempty genuine geometric
fibres. No nonzero Maslov-zero class or abstract synthetic count table is used. -/
theorem trine_no_weightedRecovery_on_actualEvaluationCounts
    {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {q : Fin 3 → kˣ}
    (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground q))
    (hq : ∑ i, ((q i : k)⁻¹) = 0) (p : Floer.triangle) :
    ¬ ∃ recover : k[T;T⁻¹] → k[T;T⁻¹], ∀ i : Fin 3,
      recover (FloerCountData.weightedLaurentSpecialization
        (0 : IntegralTrineRelativeSecondHomology →+ Additive kˣ)
        trineMaslovExponent (trineEvaluationClassCount p i)) =
          FloerCountData.weightedLaurentSpecialization β.evaluate.toAddMonoidHom
            trineMaslovExponent (trineEvaluationClassCount p i) := by
  obtain ⟨i, he, hw⟩ := trine_exists_distinguished_positive_classes β hq
  obtain ⟨heq, hne⟩ := weightedMonomials_distinguished_by_character
    β.evaluate.toAddMonoidHom trineMaslovExponent
    (trineDiagonalBasis i) (trineDiagonalBasis 0) he hw
  rintro ⟨recover, h⟩
  have hi := h i
  have hzero := h 0
  rw [trineEvaluationClassCount_eq_single] at hi hzero
  exact hne (hi.symm.trans ((congrArg recover heq).trans hzero))

end JainFirst.PaperFaithful
