module

public import JainFirst.PaperFaithful.Pearl.UnaryPearlComplex
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryWeights
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryClassTable
import all JainFirst.PaperFaithful.Pearl.UnaryPearlComplex

/-!
# The periodic complex of the selected actual unary trine family

The configurations are the same physical solutions used in the class count
calculation. This supplies the input complex for comparison by geometric PSS.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.FloerCountData JainFirst.PaperFaithful.Pearl
open scoped BigOperators LaurentPolynomial

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryOperationSelection

set_option backward.isDefEq.respectTransparency false

/-- The full unary rows of the selected local family, with their original class labels. -/
@[expose] def selectedUnaryFamily (D : Family) :
    MapFamily (Fin 4) (Fin 4) IntegralTrineRelativeSecondHomology where
  moduli i z := (withMinimumCollisions D).moduli 1 ![i] z
  relClass i z := (withMinimumCollisions D).relClass 1 ![i] z

theorem selectedUnaryFamily_finite (D : Family) : (selectedUnaryFamily D).FiniteFibres :=
  minimumSelection_unary_slot_finite D

theorem selectedUnaryFamily_integralClassCount (D : Family) (i z : Fin 4) :
    (selectedUnaryFamily D).integralClassCount (selectedUnaryFamily_finite D) i z =
      actualUnaryCount D i z := by
  unfold MapFamily.integralClassCount actualUnaryCount
  rfl

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {q : Fin 3 → kˣ}
  (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground q))
  (hq : ∑ i, ((q i : k)⁻¹) = 0) (D : Family)

include hq in
theorem selectedUnaryFamily_specialized_eq_zero (i z : Fin 4) :
    weightedUnaryCount (selectedUnaryFamily D) (selectedUnaryFamily_finite D)
      β.evaluate.toAddMonoidHom i z = 0 := by
  change weightSpecialization _ ((selectedUnaryFamily D).integralClassCount _ i z) = 0
  rw [selectedUnaryFamily_integralClassCount]
  have h := congrArg (LaurentPolynomial.eval₂ (RingHom.id k) 1) (actualUnaryLaurent_eq_zero D β hq i z)
  simpa only [← RingHom.comp_apply, evalOne_comp_weightedLaurentSpecialization, map_zero] using h

/-- The count complex at the chosen relative character. -/
abbrev selectedTrineUnaryComplex : FloerTensor.PeriodicComplex k :=
  unaryPearlComplex (selectedUnaryFamily D) (selectedUnaryFamily_finite D) β.evaluate.toAddMonoidHom
    (fun i ↦ (trinePearlDegree i : ZMod 2)) (selectedUnaryFamily_specialized_eq_zero β hq D)

theorem selectedTrineUnaryComplex_even_nonzero :
    Nontrivial ((selectedTrineUnaryComplex β hq D).homology 0) :=
  unaryPearlComplex_homology_nontrivial _ _ _ (fun i : Fin 4 ↦ (trinePearlDegree i : ZMod 2)) _
    (p := 0) 0 (by decide)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
