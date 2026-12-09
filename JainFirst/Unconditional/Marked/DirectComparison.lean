module

public import JainFirst.Unconditional.Marked.MinimalFields
public import JainFirst.Unconditional.Marked.BaseUnits
public import JainFirst.PaperFaithful.CO2.SmithTransfer
import all JainFirst.PaperFaithful.CO.Comparison
import all JainFirst.HomotopyUnitFunctorAssembly

/-!
# The Gate 8 output for the direct endpoint

The direct endpoint consumes only
`∃ U W, V4.UnitPreservingHomotopy (Tw C) (Tw B) (twistedFunctor F) U W ∧ TorusSplitGenerates C U A`.
`directComparison_of_units` produces exactly this from the four Gate 8 statements:

* D-U: some cohomological units `U₀` of `C` (argument);
* D-S: `UnitPairStrictification C U₀` (pure algebra, package P-STRICT);
* D-G: `∀ X, U₀.unitClass X ∈ range (evaluateHomology C X A X)` (generation, geometric);
* D-P: `TwistedUnitPreservation C B F` (algebra P-TWU from base unit preservation).

`injective_of_completed_basis_square` is the C19 transfer: an injective completed count and
a commuting square on the incidence basis give injectivity of the restricted count.
These are conditional assemblies; D-U, D-S, D-G and D-P are open.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.PaperFaithful
open JainFirst.AInfinityCategory JainFirst.AInfinityCategory.OneSidedTwistedComplex

namespace JainFirst.Unconditional.Marked

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Direct

universe u' v'

variable {k : Type} [Field k] [CharP k 2] {O : Type}
  {Q : ParityLinearQuiver.{0, 0, 0} k O} (C : AInfinityCategory Q)
  {O' : Type u'} {Q' : ParityLinearQuiver.{u', v', 0} k O'} (B : ParityDGCategory Q')
  (F : C.ParityFunctor B.toAInfinity) (A : O) [∀ X, Module.Finite k (Q.hom A X)]

/-- The Gate 8 part of the direct endpoint from D-U, D-S, D-G and D-P. The source twisted
units are the unit-pair units of the strict model; the target units are the DG ones. -/
theorem directComparison_of_units (U₀ : C.CohomologicalUnits)
    (hS : UnitPairStrictification C U₀)
    (hG : ∀ X, U₀.unitClass X ∈ Set.range (TwoSidedBar.evaluateHomology C X A X))
    (hP : TwistedUnitPreservation C B F) :
    ∃ (U : (twistedCategory C).CohomologicalUnits)
      (W : (twistedCategory B.toAInfinity).CohomologicalUnits),
      V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory B.toAInfinity)
        (twistedFunctor C B.toAInfinity F) U W ∧
      TorusSplitGenerates C U A := by
  obtain ⟨Cp, Up, hdp, hop, pback, hpobj, hpfirst⟩ := hS
  obtain ⟨U', hU'⟩ := hP
  refine ⟨CO.unitPairTwistedUnits C U₀ Cp Up hdp hop, V4.twistedDgUnits B,
    unitPreservingHomotopy_of_source_units _ _ _ U' _ _ hU', ?_⟩
  exact V3.torusSplitGenerates_of_unit_mem_image_of_unitPairModel C U₀ Cp hdp hop Up pback
    hpobj hpfirst A hG

/-- With the bijectivity of Gate 9 added, the full nonlocal output of the counted comparison
(`comparison_of_countedAcceptance`) on the same functor. -/
theorem directComparison_of_units_of_bijective (U₀ : C.CohomologicalUnits)
    (hS : UnitPairStrictification C U₀)
    (hG : ∀ X, U₀.unitClass X ∈ Set.range (TwoSidedBar.evaluateHomology C X A X))
    (hP : TwistedUnitPreservation C B F) (hbij : Function.Bijective (F.cohomologyMap A A)) :
    ∃ (U : (twistedCategory C).CohomologicalUnits)
      (W : (twistedCategory B.toAInfinity).CohomologicalUnits),
      V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory B.toAInfinity)
        (twistedFunctor C B.toAInfinity F) U W ∧
      TorusSplitGenerates C U A ∧ Function.Bijective (F.cohomologyMap A A) := by
  obtain ⟨U, W, h1, h2⟩ := directComparison_of_units C B F A U₀ hS hG hP
  exact ⟨U, W, h1, h2, hbij⟩

end Direct

section Transfer

/-- C19 transfer square on the incidence basis: an injective completed count, an injective
bottom comparison `theta` and one equality per incidence cell give injectivity of the
restricted count. No condition on `phi`. -/
theorem injective_of_completed_basis_square {k I B H Z : Type} [Field k]
    [AddCommGroup B] [Module k B] [AddCommGroup H] [Module k H]
    [AddCommGroup Z] [Module k Z]
    (completed : (I →₀ k) →ₗ[k] B) (co : (I →₀ k) →ₗ[k] H)
    (theta : B →ₗ[k] Z) (phi : H →ₗ[k] Z) (hTheta : Function.Injective theta)
    (hsame : ∀ a, theta (completed (Finsupp.single a 1)) = phi (co (Finsupp.single a 1)))
    (hc : Function.Injective completed) : Function.Injective co :=
  CO.injective_of_smithCTransfer completed co
    (CO2.smithCTransfer_of_basis_square completed co theta phi hTheta hsame) hc

end Transfer

end JainFirst.Unconditional.Marked
