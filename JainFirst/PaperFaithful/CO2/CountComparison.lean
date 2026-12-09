module

public import JainFirst.PaperFaithful.CO2.DivisorNormalization
public import JainFirst.PaperFaithful.CO.Torus
import all JainFirst.PaperFaithful.CO2.DivisorNormalization
import all JainFirst.CliffordTotalCompletion
import all JainFirst.CliffordClosedOpenCompletion
import all JainFirst.KoszulJacobian
import all JainFirst.Floer.CliffordCompletion
import all TauCeti.Algebra.Homology.SquareZero

/-!
# Count comparison through a Koszul quasi-isomorphism

The explicit source presentation, local algebra map and its divisor values are
constructed. To transfer them to actual chord counts it suffices to supply a chain
map from the completed Koszul model, prove that it is a quasi-isomorphism, and check
the square on incidence basis cells. An isomorphism of the underlying chain modules
would exclude harmless acyclic chord pairs, so it is not required here.
-/

public noncomputable section

open CategoryTheory LinearMap
open JainFirst.EquatorJacobian JainFirst.CliffordClosedOpen JainFirst.Floer

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k ι : Type} [Field k] [CharP k 2] [Fintype ι] [DecidableEq ι]
  (q : ι → k) (roots : ι → kˣ) (hroot : ∀ i, (roots i : k) ^ 2 = q i)

local notation "CK" => completedTorusComplex roots (koszulComplex ι q)
local notation "dK" => periodicTotalDifferential CK
local notation "hdK" => periodicTotalDifferential_sq CK

local instance comparisonGroundModule (N : ModuleCat (Completion roots)) : Module k N :=
  Module.compHom N (algebraMap k (Completion roots))

local instance comparisonGroundTower (N : ModuleCat (Completion roots)) :
    IsScalarTower k (Completion roots) N :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

private def completedKoszulIdentification :
    (dK).homology hdK ≃ₗ[Completion roots] CompletedJacobian roots q :=
  completedTotalIdentification roots (koszulComplex ι q)
    (koszulComplexHomologyZeroEquiv (nonzeroWeights_of_roots roots hroot))
    (subsingleton_koszulComplex_homology_one (nonzeroWeights_of_roots roots hroot))

/-- The computed incidence source identifies with the actual completed Koszul homology. -/
def koszulIncidenceEquiv : (Finset ι →₀ k) ≃ₗ[k] (dK).homology hdK :=
  completedIncidenceEquiv q roots hroot ≪≫ₗ
    (completedKoszulIdentification q roots hroot).symm.restrictScalars k

section Actual

variable {M : Type} [AddCommGroup M] [Module (Completion roots) M]
  [Module k M] [IsScalarTower k (Completion roots) M]
  (d : Module.End (Completion roots) M) (hd : d ∘ₗ d = 0)

include hroot in
omit [Module k M] [IsScalarTower k (Completion roots) M] in
/-- Torus nonvanishing needs only injectivity of the Koszul comparison on homology.
It needs no CO count, incidence normalization, or surjectivity of the comparison. -/
theorem koszulTarget_nontrivial_of_injective
    (p : PeriodicTotal CK →ₗ[Completion roots] M)
    (hp : p ∘ₗ dK = d ∘ₗ p)
    (hinj : Function.Injective (homologyMap p hdK hd hp)) : Nontrivial (d.homology hd) :=
  (hinj.comp (koszulIncidenceEquiv q roots hroot).injective).nontrivial

/-- A counted map agrees with the completed local calculation everywhere if the same
chain comparison agrees on every quantum incidence cell. -/
theorem countedMap_eq_of_basis_comparison
    (p : PeriodicTotal CK →ₗ[Completion roots] M)
    (hp : p ∘ₗ dK = d ∘ₗ p)
    (counted : (Finset ι →₀ k) →ₗ[k] d.homology hd)
    (hsame : ∀ a, counted (Finsupp.single a 1) = homologyMap p hdK hd hp
      (koszulIncidenceEquiv q roots hroot (Finsupp.single a 1))) :
    counted = (homologyMap p hdK hd hp).restrictScalars k ∘ₗ
      (koszulIncidenceEquiv q roots hroot).toLinearMap := by
  apply Finsupp.basisSingleOne.ext
  exact hsame

/-- The actual counted map is bijective from a Koszul quasi-isomorphism and the
basis comparison. No algebra map, nonvanishing, divisor formula, or chain-module
equivalence of the actual target is supplied as an independent hypothesis. -/
theorem countedMap_bijective_of_Koszul_comparison
    (p : PeriodicTotal CK →ₗ[Completion roots] M)
    (hp : p ∘ₗ dK = d ∘ₗ p)
    (hqi : Function.Bijective (homologyMap p hdK hd hp))
    (counted : (Finset ι →₀ k) →ₗ[k] d.homology hd)
    (hsame : ∀ a, counted (Finsupp.single a 1) = homologyMap p hdK hd hp
      (koszulIncidenceEquiv q roots hroot (Finsupp.single a 1))) :
    Function.Bijective counted := by
  rw [countedMap_eq_of_basis_comparison q roots hroot d hd p hp counted hsame]
  exact hqi.comp (koszulIncidenceEquiv q roots hroot).bijective

/-- The actual torus target is nonzero under the same chain comparison. -/
theorem countedTarget_nontrivial_of_Koszul_comparison
    (p : PeriodicTotal CK →ₗ[Completion roots] M)
    (hp : p ∘ₗ dK = d ∘ₗ p)
    (hqi : Function.Bijective (homologyMap p hdK hd hp))
    (counted : (Finset ι →₀ k) →ₗ[k] d.homology hd)
    (hsame : ∀ a, counted (Finsupp.single a 1) = homologyMap p hdK hd hp
      (koszulIncidenceEquiv q roots hroot (Finsupp.single a 1))) :
    Nontrivial (d.homology hd) :=
  (countedMap_bijective_of_Koszul_comparison q roots hroot d hd p hp hqi counted
    hsame).injective.nontrivial

end Actual

end JainFirst.PaperFaithful.CO2
