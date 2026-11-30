module

public import JainFirst.CliffordGeometricClosedOpen
public import JainFirst.PaperFaithful.CO.Comparison
public import JainFirst.EquatorJacobianCompletion
import all JainFirst.CliffordTotalCompletion
import all JainFirst.CliffordClosedOpenCompletion
import all JainFirst.CliffordQuantumJacobian
import all JainFirst.KoszulJacobian
import all JainFirst.EquatorJacobianCompletion
import all JainFirst.EquatorJacobian
import all JainFirst.ParityAInfinityFunctor
import all TauCeti.Algebra.Homology.SquareZero

/-!
# Torus normalization, self-nonvanishing and same-functor comparison

LI07 (literature): Smith C.7 states the twisted toric length-zero CO is an algebra
isomorphism. AD08 (adaptation) must identify its source and actual counted target.
Here the latter target is obtained from a chain equivalence with the completed Koszul
complex. Multiplicativity and the divisor formula for the transported ACTUAL map then
prove bijectivity, and hence torus self-nonvanishing. No nonvanishing conclusion is an
input and no reducedness or nondegenerate-critical-point assumption is made.

AD11 (adaptation): the special pearl map of Smith 7.1(ii)/7.2 and its counted comparison
to the chord model give bijectivity of the SAME functor's torus cohomology map, by the
chain-homotopy square proved in `Comparison`. The special map and its source are explicit
arguments; identifying them with Smith's geometric maps remains an open requirement.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open JainFirst.EquatorJacobian JainFirst.Floer JainFirst.CliffordClosedOpen

namespace JainFirst.PaperFaithful.CO

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section TorusNormalization

variable {k ι M : Type} [Field k] [CharP k 2] [Fintype ι] [DecidableEq ι]
  (q : ι → k) (roots : ι → kˣ) (hroot : ∀ i, (roots i : k) ^ 2 = q i)
  [AddCommGroup M] [Module (Completion roots) M] [Module k M]
  [IsScalarTower k (Completion roots) M]
  (d : Module.End (Completion roots) M) (hd : d ∘ₗ d = 0)

/-- AD08, adaptation: the explicit completed Koszul target obtained from a chain
equivalence to the actual ring-torus differential. This is not a free cohomology isomorphism. -/
def koszulTarget
    (E : PeriodicTotal (completedTorusComplex roots (koszulComplex ι q))
      ≃ₗ[Completion roots] M)
    (hE : E.toLinearMap ∘ₗ
      periodicTotalDifferential (completedTorusComplex roots (koszulComplex ι q)) =
        d ∘ₗ E.toLinearMap) :
    CompletedJacobian roots q ≃ₗ[Completion roots] d.homology hd :=
  transportedCompletedTarget roots (koszulComplex ι q)
    (koszulComplexHomologyZeroEquiv (nonzeroWeights_of_roots roots hroot))
    (subsingleton_koszulComplex_homology_one (nonzeroWeights_of_roots roots hroot)) d hd E hE

/-- AD08, adaptation: multiplicativity and the point-divisor formula determine the
ACTUAL completed count map once its complex is identified with the Koszul complex.
The displayed remaining premises concern that map, rather than assuming its bijectivity. -/
theorem torusCO_bijective_of_divisor_normalization
    (E : PeriodicTotal (completedTorusComplex roots (koszulComplex ι q))
      ≃ₗ[Completion roots] M)
    (hE : E.toLinearMap ∘ₗ
      periodicTotalDifferential (completedTorusComplex roots (koszulComplex ι q)) =
        d ∘ₗ E.toLinearMap)
    (actualCO : SphereQuantumPresentation q →ₗ[k] d.homology hd)
    (COAlg : SphereQuantumPresentation q →ₐ[k] CompletedJacobian roots q)
    (halg : ∀ a, (koszulTarget q roots hroot d hd E hE).symm (actualCO a) = COAlg a)
    (hdiv : ∀ i, COAlg (pointClass q i) =
      Ideal.Quotient.mk _ (algebraMap (Laurent ι k) (Completion roots)
        (laurentCoordinate (K := k) i : Laurent ι k))) :
    Function.Bijective actualCO := by
  have hAlg : COAlg = (completedQuantumJacobianEquiv roots hroot).toAlgHom := by
    apply quantumPresentation_algHom_ext
    intro i
    exact (hdiv i).trans (completedQuantumJacobianEquiv_pointClass roots hroot i).symm
  have heq : (fun a ↦ actualCO a) = (fun a ↦
      koszulTarget q roots hroot d hd E hE (completedQuantumJacobianEquiv roots hroot a)) := by
    funext a
    apply (koszulTarget q roots hroot d hd E hE).symm.injective
    rw [LinearEquiv.symm_apply_apply, halg, hAlg]
    rfl
  change Function.Bijective (fun a ↦ actualCO a)
  rw [heq]
  exact (koszulTarget q roots hroot d hd E hE).bijective.comp
    (completedQuantumJacobianEquiv roots hroot).bijective

include hroot in
omit [Fintype ι] [DecidableEq ι] in
/-- AD08, adaptation: an injective actual torus CO map has a nonzero target. The quantum
presentation is nontrivial by its critical local algebra, including in zero variables. -/
theorem torusSelfNonzero_of_CO_injective
    (actualCO : SphereQuantumPresentation q →ₗ[k] d.homology hd)
    (hCO : Function.Injective actualCO) : Nontrivial (d.homology hd) := by
  let := (criticalQuotient_isLocalRing (fun i ↦ (roots i : k)) q hroot).toNontrivial
  exact hCO.nontrivial

end TorusNormalization

section SameFunctor

universe u' v'

variable {k O A : Type} [Field k] [CharP k 2] {O' : Type u'}
  {Q : ParityLinearQuiver.{0, 0, 0} k O} {Q' : ParityLinearQuiver.{u', v', 0} k O'}
  (C : AInfinityCategory Q) (B : AInfinityCategory Q') (F : C.ParityFunctor B)
  (T : O) [AddCommGroup A] [Module k A]
  (d : Module.End k A) (hd : d ∘ₗ d = 0)

/-- AD11 / LI08, adaptation: the same functor's torus map is bijective from a counted
pearl/chord comparison square. `s` is Smith's special completed pearl unary map; its
quasi-isomorphism is the exact source assertion of Corollary 7.2, after the explicit
twisting and model identifications. No statement about `F`'s bijectivity is a premise. -/
theorem torusMap_bijective_of_pearl_square
    (p : A →ₗ[k] Q.hom T T) (s : A →ₗ[k] Q'.hom (F.obj T) (F.obj T))
    (h : A →ₗ[k] Q'.hom (F.obj T) (F.obj T))
    (hp : p ∘ₗ d = C.m.differential T T ∘ₗ p)
    (hs : s ∘ₗ d = B.m.differential (F.obj T) (F.obj T) ∘ₗ s)
    (hnat : F.component.first T T ∘ₗ p - s =
      B.m.differential (F.obj T) (F.obj T) ∘ₗ h + h ∘ₗ d)
    (hpqi : Function.Bijective (homologyMap p hd (C.differential_sq T T) hp))
    (hSmith72 : Function.Bijective
      (homologyMap s hd (B.differential_sq (F.obj T) (F.obj T)) hs)) :
    Function.Bijective (F.cohomologyMap T T) :=
  homologyMap_bijective_of_comparison_homotopy d (C.m.differential T T)
    (B.m.differential (F.obj T) (F.obj T)) hd (C.differential_sq T T)
    (B.differential_sq (F.obj T) (F.obj T)) p s (F.component.first T T) h hp hs
    (LinearMap.ext (F.chain T T)) hnat hpqi hSmith72

end SameFunctor

end JainFirst.PaperFaithful.CO
