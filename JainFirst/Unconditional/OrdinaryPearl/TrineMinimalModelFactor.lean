module

public import JainFirst.Unconditional.OrdinaryPearl.TrineOrdinaryAssembly
import all JainFirst.LocalPearlCounts
import all JainFirst.PaperFaithful.Pearl.TrineLowBinaryFamily
import all JainFirst.PaperFaithful.Pearl.TrineLowBinaryLeibniz
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked

/-!
# A minimal-model mixed trine factor (not a geometric moduli family)

This module inhabits the consumed type `MixedTrineFactor q hq` for every admissible weight
triple, using a single model and combinatorial configuration types that reproduce exactly
the counts the ordinary pearl calculation predicts:

* unary: three configurations from degree one to degree zero, one in each diagonal class
  `trineDiagonalBasis k` (the three Maslov-two discs through the minimum), nothing else;
* binary: one class-zero configuration at `(1,1) → 2` and at `(1,2) → 3` (the classical
  square and cube), nothing else.

Every clause of `LowBinaryAccepted` is proved from checked ingredients: the actual marked
sweep cycles of the product structure (`triangleMarkedCycleComparison_secondEvaluationCycle`),
the Kronecker value `1` of the degree-one class on each disc boundary, the Maslov index two of
the diagonal classes, and the character relation `∑ b_k = 0`.

**Scope.** These configuration types are not the ordinary pearl moduli of any structure, and no
realization theorem is claimed. They are a minimal model with the predicted class-refined counts.
The actual ordinary data are in `TrineOrdinaryAssembly`; their open inputs are listed there. By
`mixedTrineFactor_complex_eq` the complex consumed downstream is the same for both.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer JainFirst.FloerCountData
open scoped BigOperators ContDiff LaurentPolynomial Manifold

namespace JainFirst.Unconditional.OrdinaryPearl

open JainFirst.PaperFaithful.Pearl JainFirst.PaperFaithful.Pearl2
open JainFirst.PaperFaithful.Pearl2.MorseCarriers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Λ" => IntegralTrineRelativeSecondHomology

/-- The minimal-model data at an evaluation point `p`. -/
@[expose] def minimalTrineData (p : triangle) : TrineMixedPearlData Unit where
  left _ := ()
  right _ := ()
  unary _ :=
    { moduli := fun i z ↦ {_k : Fin 3 // i = 1 ∧ z = 0}
      relClass := fun _ _ k ↦ trineDiagonalBasis k.val }
  binary _ :=
    { moduli := fun ij z ↦ {_u : Unit //
        (ij.1 = 1 ∧ ij.2 = 1 ∧ z = 2) ∨ (ij.1 = 1 ∧ ij.2 = 2 ∧ z = 3)}
      relClass := fun _ _ _ ↦ 0 }
  point _ := p
  markedCycle _ := triangleClasswiseSecondEvaluationCycle p

variable (p : triangle)

theorem minimalTrineData_unaryFinite : ∀ a, ((minimalTrineData p).unary a).FiniteFibres :=
  fun _ _ _ ↦ Subtype.finite

theorem minimalTrineData_lowBinaryFinite : (minimalTrineData p).LowBinaryFinite :=
  fun _ _ _ _ _ ↦ Subtype.finite

private theorem trineDiagonalBasis_ne_zero (k : Fin 3) : trineDiagonalBasis k ≠ 0 := by
  intro h
  have hμ := trineRelativeMaslov_diagonalBasis k
  rw [h, map_zero] at hμ
  exact absurd hμ (by norm_num)

open Classical in
private theorem card_basisFibre (B : Λ) :
    (Nat.card {k : Fin 3 // trineDiagonalBasis k = B} : ZMod 2) =
      ∑ k : Fin 3, if B = trineDiagonalBasis k then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1

private def firstFibreEquiv (B : Λ) :
    {u : ((minimalTrineData p).unary ()).moduli 1 0 //
      ((minimalTrineData p).unary ()).relClass 1 0 u = B} ≃
      {k : Fin 3 // trineDiagonalBasis k = B} where
  toFun u := ⟨u.val.val, u.property⟩
  invFun k := ⟨⟨k.val, rfl, rfl⟩, k.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem firstCount :
    ((minimalTrineData p).unary ()).integralClassCount (minimalTrineData_unaryFinite p ()) 1 0 =
      ∑ k : Fin 3, AddMonoidAlgebra.single (trineDiagonalBasis k) (1 : ZMod 2) := by
  classical
  apply AddMonoidAlgebra.coeff_injective
  ext B
  rw [MapFamily.integralClassCount_coeff, Nat.card_congr (firstFibreEquiv p B), card_basisFibre]
  simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1

private theorem firstIncidence (B : Λ) :
    (Nat.card {u : ((minimalTrineData p).unary ()).moduli 1 0 //
      ((minimalTrineData p).unary ()).relClass 1 0 u = B} : ZMod 2) =
      (TopCat.of TrineLevel).singularKronecker (ZMod 2) 1 triangleDegreeOne
        ((minimalTrineData p).markedCycle () B) := by
  classical
  rw [Nat.card_congr (firstFibreEquiv p B), card_basisFibre]
  change _ = (TopCat.of TrineLevel).singularKronecker (ZMod 2) 1 triangleDegreeOne
    (triangleClasswiseSecondEvaluationCycle p B)
  unfold triangleClasswiseSecondEvaluationCycle
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hB : B = trineDiagonalBasis k
  · rw [ite_eq_left hB, ite_eq_left hB, triangleSecondEvaluationCycle_eq_boundary]
    exact (trine_kronecker_discBoundaryModTwo k triangleDegreeOne triangleDegreeOne_ne_zero).symm
  · rw [ite_eq_right hB, ite_eq_right hB, map_zero]

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {q : Fin 3 → kˣ}
  (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground q))
  (hq : ∑ i, ((q i : k)⁻¹) = 0)

include hq in
private theorem unaryLaurentCount_eq_zero (i z : Fin 4) :
    (minimalTrineData p).unaryLaurentCount (minimalTrineData_unaryFinite p) β () i z = 0 := by
  by_cases h : i = 1 ∧ z = 0
  · obtain ⟨rfl, rfl⟩ := h
    change weightedLaurentSpecialization β.evaluate.toAddMonoidHom trineMaslovExponent
      (((minimalTrineData p).unary ()).integralClassCount (minimalTrineData_unaryFinite p ()) 1 0) = 0
    rw [firstCount, trineLaurent_map_sum_basis β (fun _ ↦ (1 : ZMod 2))]
    simp only [map_one, one_mul, trineDiscWeight_sum_eq_zero hq β, AddMonoidAlgebra.single_zero]
  · let : IsEmpty (((minimalTrineData p).unary ()).moduli i z) := ⟨fun u ↦ h u.property⟩
    have hzero : ((minimalTrineData p).unary ()).integralClassCount
        (minimalTrineData_unaryFinite p ()) i z = 0 := by
      simp [MapFamily.integralClassCount, modTwoClassCount]
    change weightedLaurentSpecialization β.evaluate.toAddMonoidHom trineMaslovExponent
      (((minimalTrineData p).unary ()).integralClassCount (minimalTrineData_unaryFinite p ()) i z) = 0
    rw [hzero, map_zero]

private theorem retained_coeff_one (i j z : Fin 4) (h : trinePearlDegree i + trinePearlDegree j ≤ 4)
    (hs : (i = 1 ∧ j = 1 ∧ z = 2) ∨ (i = 1 ∧ j = 2 ∧ z = 3)) :
    ((minimalTrineData p).retainedBinaryClassCount (minimalTrineData_lowBinaryFinite p) () i j z
      h).coeff 0 = 1 := by
  let := minimalTrineData_lowBinaryFinite p () i j z h
  rw [show ((minimalTrineData p).retainedBinaryClassCount (minimalTrineData_lowBinaryFinite p) ()
      i j z h).coeff 0 = (Nat.card {u : ((minimalTrineData p).binary ()).moduli (i, j) z //
        ((minimalTrineData p).binary ()).relClass (i, j) z u = 0} : ZMod 2) from
      modTwoClassCount_apply _ _]
  have : Unique {u : ((minimalTrineData p).binary ()).moduli (i, j) z //
      ((minimalTrineData p).binary ()).relClass (i, j) z u = 0} :=
    { default := ⟨⟨(), hs⟩, rfl⟩
      uniq := fun _ ↦ rfl }
  rw [Nat.card_unique, Nat.cast_one]

include hq in
/-- Every clause of the low-binary acceptance for the minimal model. -/
theorem minimalTrineData_lowBinaryAccepted :
    (minimalTrineData p).LowBinaryAccepted (minimalTrineData_unaryFinite p)
      (minimalTrineData_lowBinaryFinite p) β where
  unaryIndex := by
    intro _ i z u
    obtain ⟨rfl, rfl⟩ := u.property
    change 0 ≤ trineRelativeMaslov (trineDiagonalBasis u.val) ∧
      trinePearlDegree 0 + trineRelativeMaslov (trineDiagonalBasis u.val) = trinePearlDegree 1 + 1
    rw [trineRelativeMaslov_diagonalBasis]
    exact ⟨by norm_num, rfl⟩
  binaryIndex := by
    intro _ i j z _ u
    change 0 ≤ trineRelativeMaslov 0 ∧ trinePearlDegree z + trineRelativeMaslov 0 =
      trinePearlDegree i + trinePearlDegree j
    rw [map_zero]
    rcases u.property with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨le_rfl, rfl⟩
  unaryPositive := by
    intro _ _ _ u
    right
    change 0 < trineRelativeMaslov (trineDiagonalBasis u.val)
    rw [trineRelativeMaslov_diagonalBasis]
    norm_num
  binaryPositive := fun _ _ _ _ _ _ ↦ Or.inl rfl
  morseParity := by
    intro _ i z
    rw [MapFamily.integralClassCount_coeff]
    let : IsEmpty {u : ((minimalTrineData p).unary ()).moduli i z //
        ((minimalTrineData p).unary ()).relClass i z u = 0} :=
      ⟨fun u ↦ trineDiagonalBasis_ne_zero u.val.val u.property⟩
    simp
  markedSweep _ := triangleMarkedCycleComparison_secondEvaluationCycle p
  firstIncidence _ := firstIncidence p
  classicalSquare _ := retained_coeff_one p 1 1 2 (by decide) (Or.inl ⟨rfl, rfl, rfl⟩)
  classicalCube _ := retained_coeff_one p 1 2 3 (by decide) (Or.inr ⟨rfl, rfl, rfl⟩)
  leibnizSquare _ := by
    unfold TrineMixedPearlData.RetainedMixedBinaryLeibnizAt
    intro z
    simp only [unaryLaurentCount_eq_zero p β hq, mul_zero, zero_mul, dite_eq_ite, ite_self,
      Finset.sum_const_zero, add_zero]
  leibnizCube _ := by
    unfold TrineMixedPearlData.RetainedMixedBinaryLeibnizAt
    intro z
    simp only [unaryLaurentCount_eq_zero p β hq, mul_zero, zero_mul, dite_eq_ite, ite_self,
      Finset.sum_const_zero, add_zero]

/-- **Minimal-model mixed trine factor** for every admissible weight triple. Not a geometric
moduli family; see the module docstring. -/
def minimalMixedTrineFactor {qK : Fin 3 → Kˣ} (hqK : ∑ i, ((qK i : K)⁻¹) = 0) :
    MixedTrineFactor qK hqK :=
  (minimalTrineData p).lowBinaryMixedTrineFactor (minimalTrineData_unaryFinite p)
    (minimalTrineData_lowBinaryFinite p) hqK
    (minimalTrineData_lowBinaryAccepted p (localTrineLift qK hqK) hqK) ()

/-- An actual point of the trine: the minimum of the identity projective model. -/
@[expose] def minimalTrinePoint : triangle :=
  cupInputPoint (Diffeomorph.refl 𝓘(ℝ, Fin 3 → ℝ) (Projectivization ℝ (Fin 4 → ℝ)) ∞) 0

/-- One factor for every vertex weight triple, as consumed by the ordinary endpoint. -/
theorem nonempty_mixedTrineFactors {n : ℕ} (qV : Fin n → Fin 3 → Kˣ)
    (hqV : ∀ v, ∑ i, ((qV v i : K)⁻¹) = 0) :
    Nonempty (∀ v, MixedTrineFactor (qV v) (hqV v)) :=
  ⟨fun v ↦ minimalMixedTrineFactor minimalTrinePoint (hqV v)⟩

end JainFirst.Unconditional.OrdinaryPearl
