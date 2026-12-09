module

public import JainFirst.PaperFaithful.CO2.CardyDuality
public import JainFirst.PaperFaithful.CO.Comparison
import all JainFirst.PaperFaithful.CO2.CardyDuality
import all JainFirst.PaperFaithful.CO.Comparison

/-!
# The native annulus obligation after algebraic duality

The unit has a finite-bar preimage once the actual annulus realizes the displayed
Cardy count. The quantum pairing, Hochschild separation and full adjointness have
already been constructed or reduced to the explicit dual-chain/basis comparison.
-/

public noncomputable section

open TauCeti LinearMap
open JainFirst.AInfinityCategory

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false

variable {k ι W A O : Type} [Field k] [CharP k 2] [Fintype ι] [DecidableEq ι]
  [AddCommGroup W] [Module k W] [AddCommGroup A] [Module k A]
  {Q : ParityLinearQuiver.{0, 0, 0} k O}
  (C : AInfinityCategory Q) (U : C.CohomologicalUnits) (T : O)
  (q : ι → k) (d : Module.End k W) (hd : d ∘ₗ d = 0)
  (e : Module.End k A) (he : e ∘ₗ e = 0)

/-- The exact annulus equation that remains after the algebraic pairing construction.
It implies the intrinsic bar-unit criterion; neither a bar preimage nor generation
is assumed. The empty incidence cell is the fixed quantum unit. -/
theorem barUnit_mem_range_of_dual_model
    (p : A →ₗ[k] Module.Dual k W) (hp : p ∘ₗ e = d.dualMap ∘ₗ p)
    (hqi : Function.Injective (homologyMap p he (dualDifferential_sq d hd) hp))
    (co : (Finset ι →₀ k) →ₗ[k] e.homology he)
    (oc : d.homology hd →ₗ[k] (Finset ι →₀ k))
    (hco : Function.Injective co)
    (hbasis : ∀ a z, incidencePairing q (Finsupp.single a 1) (oc z) =
      pairingFromDualModel d hd e he p hp (co (Finsupp.single a 1)) z)
    (coZero : ∀ X, (Finset ι →₀ k) →ₗ[k] C.HomCohomology X X)
    (annulus : ∀ X, d.homology hd →ₗ[k] TwoSidedBar.HomologyZero C X T X)
    (hunit : ∀ X, coZero X (Finsupp.single ∅ 1) = (U.unitClass X).val)
    (hcardy : ∀ X z, (TwoSidedBar.evaluateHomology C X T X (annulus X z)).val =
      coZero X (oc z)) :
    ∀ X, U.unitClass X ∈ Set.range (TwoSidedBar.evaluateHomology C X T X) := by
  obtain ⟨z, hz⟩ := openClosed_surjective_of_dual_model q d hd e he
    p hp hqi co oc hco hbasis (Finsupp.single ∅ 1)
  intro X
  refine ⟨annulus X z, Subtype.ext ?_⟩
  rw [hcardy, hz, hunit]

end JainFirst.PaperFaithful.CO2
