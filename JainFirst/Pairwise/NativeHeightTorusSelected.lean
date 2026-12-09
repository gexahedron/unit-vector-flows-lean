module

public import JainFirst.Pairwise.NativeHeightTorusFibre
public import JainFirst.Pairwise.TrineHeightCriticalDiscSelection

/-!
# The torus fibre for the same selected height datum

Only the already proved round time-boundary equality is used.  The frozen
structure is the actual time-one structure of `F.data a`, for the same
family and parameter.  The transport retains every original integral class,
marked quotient and physical evaluation point, rather than choosing a new
round datum or replacing the full fibre by a finite model.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeHeightTorus

open JainFirst.Analysis
open Floer Floer.V4 TrineAmbient Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxErrors 1

/-- Equality of the actual frozen structure transports the original full
fibre, with the original native determinant Maslov function. -/
def structureEvaluationEquiv
    (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ : J = triangleProductStructure) (p : globalEquators) :
    (Fin 3 × Bool) ≃ MaslovTwoEvaluationFiber J (trineNativeBoundaryMaslov true) p := by
  subst J
  exact evaluationEquiv p

theorem structureEvaluationEquiv_class
    (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ : J = triangleProductStructure) (p : globalEquators) (j : Fin 3 × Bool) :
    (structureEvaluationEquiv J hJ p j).1.val = trineNativeEquatorHemisphereClass j := by
  subst J
  exact evaluationEquiv_class p j

/-- The complete original time-one fibre of a datum with its prescribed
round boundaries, not an independently selected structure. -/
def frozenEvaluationEquiv (D : StripData trineProductForm)
    (hBoundary : ∀ side : Bool, ∀ p : TrineProduct,
      D.complexStructure.tangentEndomorphism ((if side then 1 else 0), p) =
        triangleProductStructure.toEndomorphism p) (p : globalEquators) :
    (Fin 3 × Bool) ≃
      MaslovTwoEvaluationFiber (D.complexStructure.freezeSmooth 1)
        (trineNativeBoundaryMaslov true) p :=
  structureEvaluationEquiv _
    (by simpa using trineHeightBoundaryFreeze_eq_round D hBoundary true) p

theorem frozenEvaluationEquiv_class (D : StripData trineProductForm)
    (hBoundary : ∀ side : Bool, ∀ p : TrineProduct,
      D.complexStructure.tangentEndomorphism ((if side then 1 else 0), p) =
        triangleProductStructure.toEndomorphism p) (p : globalEquators)
    (j : Fin 3 × Bool) :
    (frozenEvaluationEquiv D hBoundary p j).1.val = trineNativeEquatorHemisphereClass j :=
  structureEvaluationEquiv_class _ _ p j

/-- Finiteness of the complete actual frozen fibre follows from the same
boundary equality; no finiteness hypothesis is introduced. -/
theorem finite_frozenEvaluationFiber (D : StripData trineProductForm)
    (hBoundary : ∀ side : Bool, ∀ p : TrineProduct,
      D.complexStructure.tangentEndomorphism ((if side then 1 else 0), p) =
        triangleProductStructure.toEndomorphism p) (p : globalEquators) :
    Finite (MaslovTwoEvaluationFiber (D.complexStructure.freezeSmooth 1)
      (trineNativeBoundaryMaslov true) p) :=
  Finite.of_equiv _ (frozenEvaluationEquiv D hBoundary p)

theorem card_frozenEvaluationFiber (D : StripData trineProductForm)
    (hBoundary : ∀ side : Bool, ∀ p : TrineProduct,
      D.complexStructure.tangentEndomorphism ((if side then 1 else 0), p) =
        triangleProductStructure.toEndomorphism p) (p : globalEquators) :
    Nat.card (MaslovTwoEvaluationFiber (D.complexStructure.freezeSmooth 1)
      (trineNativeBoundaryMaslov true) p) = 6 := by
  rw [← Nat.card_congr (frozenEvaluationEquiv D hBoundary p)]
  simp

/-- The same retained height family and parameter have the full original
six-disc fibre at time one, with their actual frozen structure. -/
def selectedEvaluationEquiv {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (a : HilbertParameters) (p : globalEquators) :
    (Fin 3 × Bool) ≃
      MaslovTwoEvaluationFiber ((F.data a).complexStructure.freezeSmooth 1)
        (trineNativeBoundaryMaslov true) p :=
  frozenEvaluationEquiv (F.data a) (F.roundBoundary a) p

theorem selectedEvaluationEquiv_class {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (a : HilbertParameters) (p : globalEquators) (j : Fin 3 × Bool) :
    (selectedEvaluationEquiv F a p j).1.val = trineNativeEquatorHemisphereClass j :=
  frozenEvaluationEquiv_class (F.data a) (F.roundBoundary a) p j

instance finite_selectedEvaluationFiber {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (a : HilbertParameters) (p : globalEquators) :
    Finite (MaslovTwoEvaluationFiber ((F.data a).complexStructure.freezeSmooth 1)
      (trineNativeBoundaryMaslov true) p) :=
  finite_frozenEvaluationFiber (F.data a) (F.roundBoundary a) p

theorem card_selectedEvaluationFiber {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (a : HilbertParameters) (p : globalEquators) :
    Nat.card (MaslovTwoEvaluationFiber ((F.data a).complexStructure.freezeSmooth 1)
      (trineNativeBoundaryMaslov true) p) = 6 :=
  card_frozenEvaluationFiber (F.data a) (F.roundBoundary a) p

/-- Every class-dependent weight is summed over the complete original
frozen fibre of this same selected datum. -/
theorem sum_selectedEvaluationFiber {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (a : HilbertParameters) (p : globalEquators) {R : Type*} [AddCommMonoid R]
    (weight : DiscClass globalEquators → R) :
    (letI := Fintype.ofFinite
      (MaslovTwoEvaluationFiber ((F.data a).complexStructure.freezeSmooth 1)
        (trineNativeBoundaryMaslov true) p)
      ∑ u : MaslovTwoEvaluationFiber ((F.data a).complexStructure.freezeSmooth 1)
        (trineNativeBoundaryMaslov true) p, weight u.1.val) =
      ∑ j : Fin 3 × Bool, weight (trineNativeEquatorHemisphereClass j) :=
  sum_maslovTwoEvaluationFiber_eq_sum ((F.data a).complexStructure.freezeSmooth 1)
    (trineNativeBoundaryMaslov true) p (selectedEvaluationEquiv F a p)
    trineNativeEquatorHemisphereClass (selectedEvaluationEquiv_class F a p) weight

/-- The actual selected time-one potential is the full original
class-refined six-disc sum for any fixed background brane. -/
theorem selectedPotential_eq_sum {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (a : HilbertParameters) {K : Type} [Field K]
    {χ : CohomologyTwo (ModuleCat.of ℤ (Additive Kˣ)) (TopCat.of TrineProduct)}
    (β : BackgroundBrane
      (TopPair.ofSubset (X := TopCat.of TrineProduct) globalEquators)
      (ModuleCat.of ℤ (Additive Kˣ)) χ) (p : globalEquators) :
    discPotential ((F.data a).complexStructure.freezeSmooth 1) β
      (trineNativeBoundaryMaslov true) p =
      ∑ j : Fin 3 × Bool,
        (Additive.toMul (β.evaluate (trineNativeEquatorHemisphereClass j)) : Kˣ).val :=
  discPotential_eq_sum_of_classEquiv ((F.data a).complexStructure.freezeSmooth 1)
    (trineNativeBoundaryMaslov true) p (selectedEvaluationEquiv F a p)
    trineNativeEquatorHemisphereClass (selectedEvaluationEquiv_class F a p) β

end JainFirst.Pairwise.NativeHeightTorus
