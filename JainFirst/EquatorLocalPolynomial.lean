module

public import JainFirst.EquatorCompletion
public import JainFirst.MatrixDerivativeHomotopy
public import JainFirst.RegularParameterDescent
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.Localization.LocalizationLocalization
import all JainFirst.EquatorCompletion
import all JainFirst.EquatorJacobian

/-! # The ordinary polynomial local ring at the critical torus (§3.2) -/

@[expose] public noncomputable section
open MvPolynomial
namespace JainFirst.EquatorJacobian

variable {k ι : Type} [Field k] (roots : ι → kˣ)
local notation "P" => MvPolynomial ι k
local notation "S" => Laurent ι k
local notation "Loc" => Localization.AtPrime (criticalPointIdeal roots)

abbrev polynomialPoint := RingHom.ker (eval (fun i => (roots i : k)))

instance polynomialPoint_isPrime : (polynomialPoint roots).IsPrime := RingHom.ker_isPrime _

abbrev LocalPolynomial := Localization.AtPrime (polynomialPoint roots)

theorem localPolynomial_regular [Fintype ι] : IsRegularLocalRing (LocalPolynomial roots) := inferInstance

theorem comap_criticalPoint : (criticalPointIdeal roots).comap (algebraMap P S) = polynomialPoint roots := by
  rw [criticalPointIdeal_eq_ker]
  ext f
  change evaluation roots (algebraMap P S f) = 0 ↔ eval (fun i => (roots i : k)) f = 0
  rw [evaluation, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

/-- Inverting the coordinates first gives the same local ring at a unit-valued point. -/
def laurentLocalEquiv : LocalPolynomial roots ≃ₐ[P] Loc := by
  letI : IsLocalization.AtPrime Loc (polynomialPoint roots) := by
    simpa only [comap_criticalPoint roots] using
      (IsLocalization.isLocalization_atPrime_localization_atPrime (variableDenominators ι k) (criticalPointIdeal roots))
  exact IsLocalization.algEquiv (polynomialPoint roots).primeCompl _ _

/-- The Laurent coefficient change used in the localized potential. -/
def laurentToLocalPolynomial : S →+* LocalPolynomial roots :=
  (laurentLocalEquiv roots).symm.toRingEquiv.toRingHom.comp (algebraMap S Loc)

instance laurentLocalAlgebra : Algebra S (LocalPolynomial roots) := (laurentToLocalPolynomial roots).toAlgebra

/-- The ordinary local polynomial ring localizes the Laurent ring at the same point. -/
theorem laurentLocal_isLocalization : IsLocalization.AtPrime (LocalPolynomial roots) (criticalPointIdeal roots) := by
  let e : Loc ≃ₐ[S] LocalPolynomial roots :=
    { (laurentLocalEquiv roots).symm.toRingEquiv with commutes' := fun _ => rfl }
  exact IsLocalization.isLocalization_of_algEquiv _ e

instance localPolynomial_charP [CharP k 2] : CharP (LocalPolynomial roots) 2 :=
  charP_of_injective_algebraMap (algebraMap k (LocalPolynomial roots)).injective 2

def localPotential [Fintype ι] (q : ι → k) : LocalPolynomial roots :=
  laurentToLocalPolynomial roots (laurentPotential q)

end JainFirst.EquatorJacobian
