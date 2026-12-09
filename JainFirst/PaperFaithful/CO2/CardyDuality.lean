module

public import JainFirst.PaperFaithful.CO2.CanonicalDuality
public import JainFirst.PaperFaithful.CO2.QuantumPairing
public import JainFirst.ClosedOpenGeneration
import all JainFirst.PaperFaithful.CO2.CanonicalDuality
import all JainFirst.PaperFaithful.CO2.QuantumPairing
import all JainFirst.ParityHomologyContraction
import all JainFirst.ClosedOpenGeneration
import all TauCeti.Algebra.Homology.SquareZero

/-!
# Algebraic duality and adjointness in the Cardy deduction

The quantum pairing is constructed. A chain comparison from Hochschild cochains
to the full dual cyclic complex gives the separating Hochschild pairing on homology.
Adjointness is required only on the fixed incidence basis. The remaining native
inputs are the actual chain comparison, its quasi-isomorphism, and that count formula;
perfect or separating homology pairings are not independent assumptions.
-/

public noncomputable section

open LinearMap TauCeti

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k ι W A : Type} [Field k] [Fintype ι] [DecidableEq ι]
  [AddCommGroup W] [Module k W] [AddCommGroup A] [Module k A]
  (q : ι → k) (d : Module.End k W) (hd : d ∘ₗ d = 0)
  (e : Module.End k A) (he : e ∘ₗ e = 0)

local instance cardyDualGroup : AddCommGroup (Module.Dual k W) := inferInstance
local instance cardyDualModule : Module k (Module.Dual k W) := inferInstance

/-- The Hochschild pairing obtained from the actual dual-complex chain comparison. -/
def pairingFromDualModel (p : A →ₗ[k] Module.Dual k W)
    (hp : p ∘ₗ e = d.dualMap ∘ₗ p) :
    e.homology he →ₗ[k] Module.Dual k (d.homology hd) :=
  (canonicalDualHomologyEquiv d hd).toLinearMap ∘ₗ
    homologyMap p he (dualDifferential_sq d hd) hp

/-- A quasi-isomorphism into the full dual cyclic complex makes the derived pairing
separating. No finite-dimensionality of Hochschild or cyclic homology is required. -/
theorem pairingFromDualModel_injective (p : A →ₗ[k] Module.Dual k W)
    (hp : p ∘ₗ e = d.dualMap ∘ₗ p)
    (hqi : Function.Injective (homologyMap p he (dualDifferential_sq d hd) hp)) :
    Function.Injective (pairingFromDualModel d hd e he p hp) :=
  (canonicalDualHomologyEquiv d hd).injective.comp hqi

/-- Basis adjointness of the actual CO and OC maps extends to the whole quantum source. -/
theorem adjointness_of_incidence_basis
    (p : A →ₗ[k] Module.Dual k W) (hp : p ∘ₗ e = d.dualMap ∘ₗ p)
    (co : (Finset ι →₀ k) →ₗ[k] e.homology he)
    (oc : d.homology hd →ₗ[k] (Finset ι →₀ k))
    (hbasis : ∀ a z, incidencePairing q (Finsupp.single a 1) (oc z) =
      pairingFromDualModel d hd e he p hp (co (Finsupp.single a 1)) z)
    (a : Finset ι →₀ k) (z : d.homology hd) :
    incidencePairing q a (oc z) = pairingFromDualModel d hd e he p hp (co a) z := by
  have h : oc.dualMap ∘ₗ (incidencePairing q).toLinearMap =
      pairingFromDualModel d hd e he p hp ∘ₗ co := by
    apply Finsupp.basisSingleOne.ext
    intro b
    apply LinearMap.ext
    intro y
    change incidencePairing q (Finsupp.single b 1) (oc y) =
      pairingFromDualModel d hd e he p hp (co (Finsupp.single b 1)) y
    exact hbasis b y
  exact LinearMap.congr_fun (LinearMap.congr_fun h a) z

/-- The actual OC is surjective once Smith injectivity, the chain duality comparison,
and the incidence-basis count identity are supplied. Both homology pairings and full
adjointness are algebraic conclusions rather than free proof fields. -/
theorem openClosed_surjective_of_dual_model
    (p : A →ₗ[k] Module.Dual k W) (hp : p ∘ₗ e = d.dualMap ∘ₗ p)
    (hqi : Function.Injective (homologyMap p he (dualDifferential_sq d hd) hp))
    (co : (Finset ι →₀ k) →ₗ[k] e.homology he)
    (oc : d.homology hd →ₗ[k] (Finset ι →₀ k))
    (hco : Function.Injective co)
    (hbasis : ∀ a z, incidencePairing q (Finsupp.single a 1) (oc z) =
      pairingFromDualModel d hd e he p hp (co (Finsupp.single a 1)) z) :
    Function.Surjective oc :=
  JainFirst.openClosed_surjective_of_closedOpen_injective oc co (incidencePairing q)
    (pairingFromDualModel d hd e he p hp)
    (adjointness_of_incidence_basis q d hd e he p hp co oc hbasis)
    ((pairingFromDualModel_injective d hd e he p hp hqi).comp hco)

end JainFirst.PaperFaithful.CO2
