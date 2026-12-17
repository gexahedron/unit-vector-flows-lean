module

public import JainFirst.SmithFilteredComparison
public import JainFirst.ClosedOpenGeneration
public import JainFirst.KoszulJacobian
public import JainFirst.PeriodicCohomologyBaseChange
public import JainFirst.EquatorJacobianCompletion

/-!
# The completed Smith square and the equator Jacobian

The filtered comparison discharges the `hInto` premise of
`JainFirst.closedOpen_injective_of_completed_comparison`. The square is Smith's (1.4):
`H(Theta) ∘ completedCOZero = H(Phi_*) ∘ CO`. Its domain is quantum cohomology over the
ground field. It is not quantum cohomology tensored over the field with the power-series ring.

The existing Koszul calculation, flat periodic base change, and Jacobian completion
equivalence identify the completed algebraic torus model with the completed Jacobian.
Geometrically identifying that model and its length-zero map is a separate premise.

## Open inputs for the geometric application

* Construct the actual weighted Theta and Phi maps and prove the square using the weighted
  curve identities (Smith Theorem B and Remark 1.16(iii)).
* Identify every graded piece of Theta with `id tensor theta` (Lemmas 4.2 and 4.3), and prove
  the cohomologically unital A-infinity comparison of Appendix B (Proposition 4.6).
  The latter is an algebraic theorem, not a geometric fact supplied by this file.
* Identify the geometric torus complex and length-zero map with the Koszul/Jacobian model
  (Proposition C.7); characteristic two permits the non-reduced Jacobian.
* For generation, the adjointness, pairing, annulus, and finite bar realization inputs of
  `splitGenerator_of_cardy` remain. For the mirror functor, Proposition 7.1(ii) and
  compatibility of auxiliary data remain. Flatness alone gives base change, not that every
  module equals its base change; support of the cohomology at the chosen point is also needed.
-/

public noncomputable section

open LinearMap
open scoped TensorProduct

namespace JainFirst.SmithComparison

section Square

variable {K M N QH HH V : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup QH] [Module K QH] [AddCommGroup HH] [Module K HH]

/-- **Smith's injectivity transfer with the comparison premise discharged.** Only the
actual completed square, injectivity of its length-zero side, and the associated graded
quasi-isomorphisms remain as inputs. No injectivity of `H(Theta)` is assumed. -/
theorem closedOpen_injective_of_filtered_comparison
    (F : ℕ → Submodule K M) (G : ℕ → Submodule K N)
    (hF : TauCeti.IsCompleteFiltration F) (hG : TauCeti.IsCompleteFiltration G)
    (hF0 : F 0 = ⊤) (hG0 : G 0 = ⊤)
    (d : Module.End K M) (e : Module.End K N) (Theta : M →ₗ[K] N)
    (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hTheta : Theta ∘ₗ d = e ∘ₗ Theta)
    (hdf : ∀ n, F n ≤ (F n).comap d) (hef : ∀ n, G n ≤ (G n).comap e)
    (hTf : ∀ n, F n ≤ (G n).comap Theta)
    (hgr : ∀ n, Function.Bijective (homologyMap (gradedMap F G Theta hTf n)
      (gradedMap_square F d hd hdf n) (gradedMap_square G e he hef n)
      (gradedMap_comm F G d e Theta hTheta hdf hef hTf n)))
    (completedCOZero : QH →ₗ[K] d.homology hd) (CO : QH →ₗ[K] HH)
    (Phi : HH →ₗ[K] e.homology he)
    (hCompleted : Function.Injective completedCOZero)
    (hSquare : homologyMap Theta hd he hTheta ∘ₗ completedCOZero = Phi ∘ₗ CO) :
    Function.Injective CO :=
  JainFirst.closedOpen_injective_of_completed_comparison completedCOZero
    (homologyMap Theta hd he hTheta) CO Phi hCompleted
    (homologyMap_bijective_of_complete F G hF hG hF0 hG0 d e Theta hd he hTheta
      hdf hef hTf hgr).injective hSquare

end Square

section AdicSquare

variable {K S M N QH HH : Type*} [Field K] [CommRing S] [Algebra K S]
  [AddCommGroup M] [Module S M] [Module K M] [IsScalarTower K S M]
  [AddCommGroup N] [Module S N] [Module K N] [IsScalarTower K S N]
  [AddCommGroup QH] [Module K QH] [AddCommGroup HH] [Module K HH]

/-- The same transfer for an adic comparison over a coefficient algebra `S`, with
quantum cohomology and closed-open maps retained over `K`. This applies to characteristic
two power-series coefficients; no reducedness or nondegeneracy assumption is present. -/
theorem closedOpen_injective_of_adic_comparison (I : Ideal S)
    [IsAdicComplete I M] [IsAdicComplete I N]
    (d : Module.End S M) (e : Module.End S N) (Theta : M →ₗ[S] N)
    (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hTheta : Theta ∘ₗ d = e ∘ₗ Theta)
    (hgr : ∀ n, Function.Bijective
      (homologyMap
        (gradedMap (adicFiltration I M) (adicFiltration I N) Theta
          (preserves_adicFiltration I Theta) n)
        (gradedMap_square _ d hd (preserves_adicFiltration I d) n)
        (gradedMap_square _ e he (preserves_adicFiltration I e) n)
        (gradedMap_comm _ _ d e Theta hTheta (preserves_adicFiltration I d)
          (preserves_adicFiltration I e) (preserves_adicFiltration I Theta) n)))
    (completedCOZero : QH →ₗ[K] d.homology hd) (CO : QH →ₗ[K] HH)
    (Phi : HH →ₗ[K] e.homology he)
    (hCompleted : Function.Injective completedCOZero)
    (hSquare : (homologyMap Theta hd he hTheta).restrictScalars K ∘ₗ completedCOZero =
      Phi ∘ₗ CO) : Function.Injective CO :=
  JainFirst.closedOpen_injective_of_completed_comparison completedCOZero
    ((homologyMap Theta hd he hTheta).restrictScalars K) CO Phi hCompleted
    (homologyMap_bijective_of_adic I d e Theta hd he hTheta hgr).injective hSquare

end AdicSquare

section Jacobian

open EquatorJacobian

variable {K ι : Type*} [Field K] [CharP K 2] [Fintype ι]

local notation "S" => Laurent ι K

/-- The canonical completed Jacobian comparison, retaining linearity over the ground field. -/
def completedJacobianLinearEquiv (roots : ι → Kˣ) {q : ι → K}
    (hroot : ∀ i, (roots i : K) ^ 2 = q i) :
    LaurentJacobian q ≃ₗ[K] CompletedJacobian roots q :=
  (jacobianBaseChangeEquiv roots hroot).toLinearEquiv.restrictScalars K

/-- Completion preserves injectivity of the length-zero map into the equator Jacobian.
This uses nilpotent support via `jacobianBaseChangeEquiv`, not a reducedness hypothesis. -/
theorem completedLengthZero_injective (roots : ι → Kˣ) {q : ι → K}
    (hroot : ∀ i, (roots i : K) ^ 2 = q i)
    {QH : Type*} [AddCommGroup QH] [Module K QH]
    (COZero : QH →ₗ[K] LaurentJacobian q) (hCOZero : Function.Injective COZero) :
    Function.Injective ((completedJacobianLinearEquiv roots hroot).toLinearMap ∘ₗ COZero) :=
  (completedJacobianLinearEquiv roots hroot).injective.comp hCOZero

end Jacobian

section Koszul

open EquatorJacobian

variable {K ι : Type} [Field K] [CharP K 2] [Fintype ι] [DecidableEq ι]

local notation "S" => Laurent ι K

/-- The even cohomology of the completed logarithmic Koszul complex is the completed
Jacobian. This composes the existing Koszul calculation, flat cohomology base change,
and the tensor-quotient comparison, all over the actual critical completion. -/
def completedKoszulEvenEquiv (roots : ι → Kˣ) {q : ι → K}
    (hq : ∀ i, q i ≠ 0) :
    (((periodicBaseChange S (Completion roots)).obj (Floer.koszulComplex ι q)).homology 0)
      ≃ₗ[Completion roots] CompletedJacobian roots q :=
  ((periodicCohomologyBaseChangeIso S (Completion roots)
    (Floer.koszulComplex ι q) 0).symm).toLinearEquiv ≪≫ₗ
      (Floer.koszulComplexHomologyZeroEquiv hq).baseChange S (Completion roots) ≪≫ₗ
        jacobianTensorEquiv roots q

/-- The completed length-zero algebraic model is injective into actual completed Koszul
cohomology once the uncompleted length-zero map has been identified with the Jacobian map.
The map goes from `QH` over `K`, as in the paper, rather than from `S tensor[K] QH`. -/
theorem completedLengthZeroKoszul_injective (roots : ι → Kˣ) {q : ι → K}
    (hroot : ∀ i, (roots i : K) ^ 2 = q i) (hq : ∀ i, q i ≠ 0)
    {QH : Type*} [AddCommGroup QH] [Module K QH]
    (COZero : QH →ₗ[K] LaurentJacobian q) (hCOZero : Function.Injective COZero) :
    Function.Injective (fun x ↦ (completedKoszulEvenEquiv roots hq).symm
      (completedJacobianLinearEquiv roots hroot (COZero x))) :=
  (completedKoszulEvenEquiv roots hq).symm.injective.comp
    (completedLengthZero_injective roots hroot COZero hCOZero)

/-- The project's actual scalar-extension map on the Koszul torus model is bijective
once its uncompleted length-zero map is bijective. The `HasLaurentJacobian` premise of
`Floer.completedClosedOpen_bijective` is discharged by the existing Koszul theorem. -/
theorem completedClosedOpen_koszul_bijective (roots : ι → Kˣ) {q : ι → K}
    (hroot : ∀ i, (roots i : K) ^ 2 = q i) (hq : ∀ i, q i ≠ 0)
    {QH : Type} (COZero : QH → (Floer.koszulComplex ι q).homology 0)
    (hCOZero : Function.Bijective COZero) :
    Function.Bijective (Floer.completedClosedOpen roots (Floer.koszulComplex ι q) COZero) :=
  Floer.completedClosedOpen_bijective roots hroot (Floer.koszulComplex ι q) COZero
    (Floer.hasLaurentJacobian_koszulComplex hq) hCOZero

end Koszul

end JainFirst.SmithComparison
