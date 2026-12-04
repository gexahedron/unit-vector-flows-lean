module

public import JainFirst.Pairwise.NativeHeightTrineCounts
public import JainFirst.Pairwise.TrineHeightCriticalDiscSelection

/-!
# True native lower disc counts for the same retained height datum

The lower structure is the actual frozen time-zero structure of the same
datum F.data a. Its proved round boundary equality transports the complete
original fibre, with its genuine determinant index and every original
relative class unchanged. The existing native brane and prescribed units
therefore compute the actual lower potential without a second selection.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeHeightTrine

open JainFirst.Analysis Floer Floer.V4 TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Equality to the prescribed round structure retains the entire
native fibre and every original class and quotient point. -/
def structureEvaluationEquiv
    (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ : J = triangleProductStructure) (p : globalTrine) :
    Fin 3 ≃ MaslovTwoEvaluationFiber J (trineNativeBoundaryMaslov false) p := by
  subst J
  exact evaluationEquiv p

theorem structureEvaluationEquiv_class
    (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ : J = triangleProductStructure) (p : globalTrine) (i : Fin 3) :
    (structureEvaluationEquiv J hJ p i).1.val = trineDiagonalBasis i := by
  subst J
  exact evaluationEquiv_class p i

/-- The complete original fibre at the actual frozen time-zero structure. -/
def frozenEvaluationEquiv (D : StripData trineProductForm)
    (hBoundary : ∀ side : Bool, ∀ p : TrineProduct,
      D.complexStructure.tangentEndomorphism ((if side then 1 else 0), p) =
        triangleProductStructure.toEndomorphism p) (p : globalTrine) :
    Fin 3 ≃ MaslovTwoEvaluationFiber (D.complexStructure.freezeSmooth 0)
      (trineNativeBoundaryMaslov false) p :=
  structureEvaluationEquiv _
    (by simpa using trineHeightBoundaryFreeze_eq_round D hBoundary false) p

theorem frozenEvaluationEquiv_class (D : StripData trineProductForm)
    (hBoundary : ∀ side : Bool, ∀ p : TrineProduct,
      D.complexStructure.tangentEndomorphism ((if side then 1 else 0), p) =
        triangleProductStructure.toEndomorphism p) (p : globalTrine) (i : Fin 3) :
    (frozenEvaluationEquiv D hBoundary p i).1.val = trineDiagonalBasis i :=
  structureEvaluationEquiv_class _ _ p i

theorem finite_frozenEvaluationFiber (D : StripData trineProductForm)
    (hBoundary : ∀ side : Bool, ∀ p : TrineProduct,
      D.complexStructure.tangentEndomorphism ((if side then 1 else 0), p) =
        triangleProductStructure.toEndomorphism p) (p : globalTrine) :
    Finite (MaslovTwoEvaluationFiber (D.complexStructure.freezeSmooth 0)
      (trineNativeBoundaryMaslov false) p) :=
  Finite.of_equiv _ (frozenEvaluationEquiv D hBoundary p)

theorem card_frozenEvaluationFiber (D : StripData trineProductForm)
    (hBoundary : ∀ side : Bool, ∀ p : TrineProduct,
      D.complexStructure.tangentEndomorphism ((if side then 1 else 0), p) =
        triangleProductStructure.toEndomorphism p) (p : globalTrine) :
    Nat.card (MaslovTwoEvaluationFiber (D.complexStructure.freezeSmooth 0)
      (trineNativeBoundaryMaslov false) p) = 3 := by
  rw [← Nat.card_congr (frozenEvaluationEquiv D hBoundary p)]
  simp

variable {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (a : HilbertParameters)

/-- The same retained family and parameter have their entire three-orbit
lower native fibre, using their own frozen structure. -/
def selectedEvaluationEquiv (p : globalTrine) :
    Fin 3 ≃ MaslovTwoEvaluationFiber ((F.data a).complexStructure.freezeSmooth 0)
      (trineNativeBoundaryMaslov false) p :=
  frozenEvaluationEquiv (F.data a) (F.roundBoundary a) p

theorem selectedEvaluationEquiv_class (p : globalTrine) (i : Fin 3) :
    (selectedEvaluationEquiv F a p i).1.val = trineDiagonalBasis i :=
  frozenEvaluationEquiv_class (F.data a) (F.roundBoundary a) p i

instance finite_selectedEvaluationFiber (p : globalTrine) :
    Finite (MaslovTwoEvaluationFiber ((F.data a).complexStructure.freezeSmooth 0)
      (trineNativeBoundaryMaslov false) p) :=
  finite_frozenEvaluationFiber (F.data a) (F.roundBoundary a) p

theorem card_selectedEvaluationFiber (p : globalTrine) :
    Nat.card (MaslovTwoEvaluationFiber ((F.data a).complexStructure.freezeSmooth 0)
      (trineNativeBoundaryMaslov false) p) = 3 :=
  card_frozenEvaluationFiber (F.data a) (F.roundBoundary a) p

theorem card_selectedClassFiber (i : Fin 3) (p : globalTrine) :
    Nat.card (DiscEvaluationFiber ((F.data a).complexStructure.freezeSmooth 0)
      (trineDiagonalBasis i) p) = 1 := by
  have hJ : (F.data a).complexStructure.freezeSmooth 0 = triangleProductStructure := by
    simpa using trineHeightBoundaryFreeze_eq_round (F.data a) (F.roundBoundary a) false
  rw [hJ]
  exact card_classFiber i p

theorem selectedClassFiber_nonempty_iff (B : DiscClass globalTrine)
    (hB : trineNativeBoundaryMaslov false B = 2) (p : globalTrine) :
    Nonempty (DiscEvaluationFiber ((F.data a).complexStructure.freezeSmooth 0) B p) ↔
      ∃ i : Fin 3, B = trineDiagonalBasis i := by
  have hJ : (F.data a).complexStructure.freezeSmooth 0 = triangleProductStructure := by
    simpa using trineHeightBoundaryFreeze_eq_round (F.data a) (F.roundBoundary a) false
  rw [hJ]
  exact classFiber_nonempty_iff B hB p

/-- Sum every original full-class weight over this same selected lower fibre. -/
theorem sum_selectedEvaluationFiber {R : Type*} [AddCommMonoid R]
    (p : globalTrine) (weight : DiscClass globalTrine → R) :
    (letI := Fintype.ofFinite
      (MaslovTwoEvaluationFiber ((F.data a).complexStructure.freezeSmooth 0)
        (trineNativeBoundaryMaslov false) p)
      ∑ u : MaslovTwoEvaluationFiber ((F.data a).complexStructure.freezeSmooth 0)
        (trineNativeBoundaryMaslov false) p, weight u.1.val) =
      ∑ i : Fin 3, weight (trineDiagonalBasis i) :=
  sum_maslovTwoEvaluationFiber_eq_sum ((F.data a).complexStructure.freezeSmooth 0)
    (trineNativeBoundaryMaslov false) p (selectedEvaluationEquiv F a p)
    trineDiagonalBasis (selectedEvaluationEquiv_class F a p) weight

variable {K : Type} [Field K]

theorem selectedPotential_eq_sum
    {χ : CohomologyTwo (ModuleCat.of ℤ (Additive Kˣ)) (TopCat.of TrineProduct)}
    (β : BackgroundBrane
      (TopPair.ofSubset (X := TopCat.of TrineProduct) globalTrine)
      (ModuleCat.of ℤ (Additive Kˣ)) χ) (p : globalTrine) :
    discPotential ((F.data a).complexStructure.freezeSmooth 0) β
      (trineNativeBoundaryMaslov false) p =
      ∑ i : Fin 3, (Additive.toMul (β.evaluate (trineDiagonalBasis i)) : Kˣ).val :=
  discPotential_eq_sum_of_classEquiv ((F.data a).complexStructure.freezeSmooth 0)
    (trineNativeBoundaryMaslov false) p (selectedEvaluationEquiv F a p)
    trineDiagonalBasis (selectedEvaluationEquiv_class F a p) β

/-- The unchanged original native coefficient on the complete lower
fibre of the same selected physical datum. -/
def selectedNativeWeightedCount (lambda : Fin 3 → Kˣ) (p : globalTrine) : K :=
  letI := Fintype.ofFinite
    (MaslovTwoEvaluationFiber ((F.data a).complexStructure.freezeSmooth 0)
      (trineNativeBoundaryMaslov false) p)
  ∑ u : MaslovTwoEvaluationFiber ((F.data a).complexStructure.freezeSmooth 0)
    (trineNativeBoundaryMaslov false) p,
      (trineNativeBoundaryWeight lambda false u.1.val : K)

theorem selectedNativeWeightedCount_eq_sum (lambda : Fin 3 → Kˣ) (p : globalTrine) :
    selectedNativeWeightedCount F a lambda p =
      ∑ i : Fin 3, (chosenTrineUnits lambda i : K) := by
  calc
    _ = ∑ i : Fin 3, (trineNativeBoundaryWeight lambda false (trineDiagonalBasis i) : K) :=
      sum_selectedEvaluationFiber F a p (fun B ↦ (trineNativeBoundaryWeight lambda false B : K))
    _ = _ := Finset.sum_congr rfl fun i _ ↦
      congrArg (fun z : Kˣ ↦ (z : K)) (boundaryWeight_diagonalBasis lambda i)

theorem selectedNativeWeightedCount_eq_round (lambda : Fin 3 → Kˣ) (p : globalTrine) :
    selectedNativeWeightedCount F a lambda p = nativeWeightedCount lambda p := by
  rw [selectedNativeWeightedCount_eq_sum, nativeWeightedCount_eq_sum]

theorem selectedPotential_eq_nativeWeightedCount (lambda : Fin 3 → Kˣ) (p : globalTrine) :
    discPotential ((F.data a).complexStructure.freezeSmooth 0) (boundaryBrane lambda)
      (trineNativeBoundaryMaslov false) p = selectedNativeWeightedCount F a lambda p := by
  calc
    _ = ∑ i : Fin 3,
        (Additive.toMul ((boundaryBrane lambda).evaluate (trineDiagonalBasis i)) : Kˣ).val :=
      selectedPotential_eq_sum F a (boundaryBrane lambda) p
    _ = ∑ i : Fin 3, (chosenTrineUnits lambda i : K) :=
      Finset.sum_congr rfl fun i _ ↦
        congrArg (fun z : Kˣ ↦ (z : K)) (boundaryBrane_diagonalBasis lambda i)
    _ = _ := (selectedNativeWeightedCount_eq_sum F a lambda p).symm

theorem selectedNativeWeightedCount_eq_zero [CharP K 2] (lambda : Fin 3 → Kˣ)
    (hflow : ∑ i : Fin 3, ((lambda i : K)⁻¹) = 0) (p : globalTrine) :
    selectedNativeWeightedCount F a lambda p = 0 :=
  (selectedNativeWeightedCount_eq_round F a lambda p).trans
    (nativeWeightedCount_eq_zero lambda hflow p)

/-- The original lower potential vanishes for this same F and a at the
same compatible original coefficient units. -/
theorem selectedPotential_eq_zero [CharP K 2] (lambda : Fin 3 → Kˣ)
    (hflow : ∑ i : Fin 3, ((lambda i : K)⁻¹) = 0) (p : globalTrine) :
    discPotential ((F.data a).complexStructure.freezeSmooth 0) (boundaryBrane lambda)
      (trineNativeBoundaryMaslov false) p = 0 :=
  (selectedPotential_eq_nativeWeightedCount F a lambda p).trans
    (selectedNativeWeightedCount_eq_zero F a lambda hflow p)

theorem selectedPotential_inverse_circulation_eq_zero [CharP K 2]
    (f : Fin 3 → Kˣ) (hflow : ∑ i : Fin 3, (f i : K) = 0) (p : globalTrine) :
    discPotential ((F.data a).complexStructure.freezeSmooth 0)
      (boundaryBrane (fun i ↦ (f i)⁻¹)) (trineNativeBoundaryMaslov false) p = 0 := by
  apply selectedPotential_eq_zero
  simpa only [Units.val_inv_eq_inv_val, inv_inv] using hflow

end JainFirst.Pairwise.NativeHeightTrine
