module

public import JainFirst.PaperFaithful.CO.Fields
public import JainFirst.PaperFaithful.CO.Smith
import all JainFirst.PaperFaithful.CO.Fields
import all JainFirst.PaperFaithful.CO.Smith
import all JainFirst.PaperFaithful.CO.Counted
import all JainFirst.PaperFaithful.CO.OpenClosed
import all JainFirst.PaperFaithful.CO.Units
import all JainFirst.PaperFaithful.CO.Comparison
import all JainFirst.HomotopyUnitFunctorAssembly
import all JainFirst.Floer.V4.Cards.AlgebraUnits
import all JainFirst.Floer.V4.Envelope
import all JainFirst.TwistedTransportCategory
import all JainFirst.TwistedComplexShifts
import all JainFirst.ParityAInfinityFunctor

/-!
# The exact lower counted-comparison interface

CE07/CE08/CE09 and AD09/AD10/AD11. This is an existential proposition on the actual
marked counts of one fixed geometry and one fixed functor. It has no generation,
functor-unit-preservation, or mirror-map bijectivity endpoint among its conjuncts.

The Smith-C transfer rule is stated on the actual completed and restricted maps.
The special pearl map still requires its source-model identification when discharging
this proposition. Native annulus and unit-pair constructions remain explicit open work.
This file packages the exact COC interface; it does not relabel it as literature.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open scoped ContDiff Manifold
open JainFirst.Floer JainFirst.Floer.V3
open JainFirst.AInfinityCategory JainFirst.AInfinityCategory.OneSidedTwistedComplex

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

universe u' v'

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) [∀ X Y, Fintype (D.Generators X Y)]
  {k A : Type} [Field k] [CharP k 2] [Fintype A]
  (incidence : A → Set M) (a0 : A)
  (w : PolygonClass (TopCat.of M) L →+ Additive kˣ)
  (C : AInfinityCategory (FloerCountData.cochainQuiver (R := k) D.degree)) (T : O)
  {O' : Type u'} {Q' : ParityLinearQuiver.{u', v', 0} k O'} (B : ParityDGCategory Q')
  (F : C.ParityFunctor B.toAInfinity)
  {Qhat : Type} [AddCommGroup Qhat] [Module k Qhat]
  (completed : (A →₀ k) →ₗ[k] Qhat)

/-- CE07/CE08/CE09 and AD09/AD10/AD11, construction-existence/adaptation, OPEN.
All CO/OC arrows are the counts of `D` with the displayed character. The last homology
bijection is on the special pearl map `s`, not on the requested map of `F`. Identifying
`s` with Smith's actual special map and realizing the annular map remain obligations. -/
def CountedComparisonAcceptance : Prop :=
  ∃ (P : CO.DiscChoices D) (fCO : CO.IncidenceFinite D P incidence)
    (hpar : CO.CountParity D P incidence fCO w)
    (hb : ∀ X, CO.ClosedOpenBoundary D P incidence fCO w C X)
    (κL κR : ∀ X Y, Module.End k (D.Generators X Y →₀ k))
    (hu : CO.UnitActionBoundary D P incidence a0 fCO w hpar C hb κL κR)
    (POC : CO.DiscChoices D) (opposite : A → Set M)
    (fOC : CO.OpenClosedFinite D T POC opposite)
    (hsq : CO.HochschildSquare D T C)
    (hbOC : CO.OpenClosedBoundary D T POC opposite w fOC C)
    (quantumPairing : (A →₀ k) ≃ₗ[k] Module.Dual k (A →₀ k))
    (hochPairing : (CO.restrictedComplex D C T).homology 0 →ₗ[k]
      Module.Dual k (CO.countedChainHomology D C T hsq)),
    CO.SmithCTransfer completed (CO.closedOpen D P incidence fCO w hpar C T (hb T)) ∧
    Set.InjOn hochPairing
      (Set.range (CO.closedOpen D P incidence fCO w hpar C T (hb T))) ∧
    (∀ q z,
      quantumPairing q (CO.openClosed D T POC opposite w fOC C hsq hbOC z) =
        hochPairing (CO.closedOpen D P incidence fCO w hpar C T (hb T) q) z) ∧
    ∃ (annulus : ∀ X, CO.countedChainHomology D C T hsq →ₗ[k]
        TwoSidedBar.HomologyZero C X T X),
      (∀ X z, (TwoSidedBar.evaluateHomology C X T X (annulus X z)).val =
        CO.closedOpenZero D P incidence fCO w hpar C X (hb X)
          (CO.openClosed D T POC opposite w fOC C hsq hbOC z)) ∧
    ∃ (Cp : AInfinityCategory (HomotopyUnitExtension.quiver C)) (Up : Cp.StrictUnits)
      (hdp : ∀ X Y, Cp.m.differential X Y = HomotopyUnitExtension.unary C
        (CO.sourceCountedUnits D P incidence a0 fCO w hpar C hb κL κR hu) X Y)
      (hop : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
        (x : ∀ j : Fin n, D.Generators (X j.castSucc) (X j.succ) →₀ k),
        HomotopyUnitExtension.includeHom C (X 0) (X (Fin.last n)) (C.m n X x) =
          Cp.m n X (fun j ↦ HomotopyUnitExtension.includeHom C _ _ (x j)))
      (pback : Cp.ParityFunctor C),
      pback.obj = id ∧
      (∀ X Y, HEq (pback.component.first X Y) (HomotopyUnitExtension.projectHom C
        (CO.sourceCountedUnits D P incidence a0 fCO w hpar C hb κL κR hu) X Y)) ∧
    ∃ (κF : ∀ X, Module.End k ((homQuiver B.toAInfinity).hom
      ((twistedFunctor C B.toAInfinity F).obj X)
      ((twistedFunctor C B.toAInfinity F).obj X))),
      (∀ X a,
        (twistedCategory B.toAInfinity).m.differential _ _ (κF X a) +
            κF X ((twistedCategory B.toAInfinity).m.differential _ _ a) =
          (twistedCategory B.toAInfinity).m.comp _ _ _
            ((twistedFunctor C B.toAInfinity F).component.first X X
              ((CO.unitPairTwistedUnits C
                (CO.sourceCountedUnits D P incidence a0 fCO w hpar C hb κL κR hu)
                Cp Up hdp hop).cycle X).val) a - a) ∧
    ∃ (AP : Type) (iAP : AddCommGroup AP), letI := iAP
    ∃ mAP : Module k AP, letI := mAP
    ∃
      (dp : Module.End k AP) (hd : dp ∘ₗ dp = 0)
      (p : AP →ₗ[k] (D.Generators T T →₀ k))
      (s h : AP →ₗ[k] Q'.hom (F.obj T) (F.obj T))
      (hp : p ∘ₗ dp = C.m.differential T T ∘ₗ p)
      (hs : s ∘ₗ dp = B.toAInfinity.m.differential _ _ ∘ₗ s),
      F.component.first T T ∘ₗ p - s =
        B.toAInfinity.m.differential _ _ ∘ₗ h + h ∘ₗ dp ∧
      Function.Bijective (homologyMap p hd (C.differential_sq T T) hp) ∧
      Function.Bijective (homologyMap s hd (B.toAInfinity.differential_sq _ _) hs)

/-- AD09/AD10/AD11, adaptation. Apply Smith-C transfer and the COC counted-comparison
lemmas to the same datum and functor. The target universes also include matrix
factorizations. No residual endpoint is an input. -/
theorem comparison_of_countedAcceptance (hc : Function.Injective completed)
    (h : CountedComparisonAcceptance D incidence a0 w C T B F completed) :
    ∃ (U : (twistedCategory C).CohomologicalUnits)
      (W : (twistedCategory B.toAInfinity).CohomologicalUnits),
      V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory B.toAInfinity)
        (twistedFunctor C B.toAInfinity F) U W ∧
      TorusSplitGenerates C U T ∧ Function.Bijective (F.cohomologyMap T T) := by
  obtain ⟨P, fCO, hpar, hb, κL, κR, hu, POC, opposite, fOC, hsq, hbOC,
    quantumPairing, hochPairing, hsmith, hpair, hadj, annulus, hcardy,
    Cp, Up, hdp, hop, pback, hpobj, hpfirst, κF, hκF,
    AP, iAP, mAP, dp, hd, p, s, hh, hp, hs, hnat, hpqi, hSmith72⟩ := h
  let := iAP
  let := mAP
  have hco := CO.injective_of_smithCTransfer completed
    (CO.closedOpen D P incidence fCO w hpar C T (hb T)) hsmith hc
  let U := CO.sourceCountedUnits D P incidence a0 fCO w hpar C hb κL κR hu
  let UT := CO.unitPairTwistedUnits C U Cp Up hdp hop
  let WT := V4.twistedDgUnits B
  let (X : O) : Module.Finite k
      ((FloerCountData.cochainQuiver (R := k) D.degree).hom T X) :=
    inferInstanceAs (Module.Finite k (D.Generators T X →₀ k))
  have hgen : TorusSplitGenerates C UT T :=
    CO.torusSplitGenerates_of_cardy_unitPair C U T Cp Up hdp hop pback hpobj hpfirst
      (Finsupp.single a0 1) (CO.closedOpen D P incidence fCO w hpar C T (hb T))
      (CO.openClosed D T POC opposite w fOC C hsq hbOC) quantumPairing hochPairing hco
      hpair hadj (fun X ↦ CO.closedOpenZero D P incidence fCO w hpar C X (hb X)) annulus
      (fun X ↦ CO.countedUnits_normalization D P incidence a0 fCO w hpar C hb κL κR hu X)
      hcardy
  have hunit := CO.unitPreservingHomotopy_of_action_homotopy (twistedCategory C)
    (twistedCategory B.toAInfinity) (twistedFunctor C B.toAInfinity F) UT WT κF hκF
  have htorus : Function.Bijective (F.cohomologyMap T T) :=
    CO.homologyMap_bijective_of_comparison_homotopy dp (C.m.differential T T)
      (B.toAInfinity.m.differential _ _) hd (C.differential_sq T T)
      (B.toAInfinity.differential_sq _ _) p s (F.component.first T T) hh hp hs
      (LinearMap.ext (F.chain T T)) hnat hpqi hSmith72
  exact ⟨UT, WT, hunit, hgen, htorus⟩

end JainFirst.PaperFaithful
