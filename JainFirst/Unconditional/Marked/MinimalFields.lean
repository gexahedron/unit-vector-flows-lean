module

public import JainFirst.Unconditional.Marked.AlgebraicReductions
public import JainFirst.PaperFaithful.RootUnits
public import JainFirst.PaperFaithful.CO2.CountedCyclic
import all JainFirst.PaperFaithful.ClassesComparison
import all JainFirst.PaperFaithful.CO.Fields
import all JainFirst.PaperFaithful.CO.Counted
import all JainFirst.PaperFaithful.CO.OpenClosed
import all JainFirst.PaperFaithful.CO.Units
import all JainFirst.PaperFaithful.CO.Comparison
import all JainFirst.PaperFaithful.CO2.CountedUnits
import all JainFirst.PaperFaithful.RootUnits
import all JainFirst.Floer.V4.Envelope

/-!
# The minimal content of the Gate 8 counted comparison acceptance

`PaperFaithful.CountedComparisonAcceptance` is an existential over disc choices, counts,
pairings, an annulus map, a unit-pair strict model, a twisted unit-action homotopy and a
special-map tail. This file proves that, on any geometry and for any functor, it is
equivalent (once the completed comparison is injective) to `MinimalComparisonFields`:

1. closed–open disc choices `P` with finiteness, parity and boundary at every object
   (actual counts of `P`);
2. the cyclewise unit laws of the actual nullary closed–open count of `a0`;
3. open–closed disc choices `POC`, `opposite` with finiteness and boundary
   (actual counts of `POC`; Hochschild square zero is `CO2.countedHochschildSquare`);
4. injectivity of the actual restricted closed–open map at `T`;
5. surjectivity of the actual open–closed map;
6. for every object `X`, the length-zero closed–open image of every open–closed output lies
   in the image of two-sided bar evaluation through `T`;
7. an e⁺/f strictification of the counted units (pure algebra, `UnitPairStrictification`);
8. unit preservation, up to homotopy, of the twisted extension of `F`
   (`TwistedUnitPreservation`), for some and hence every family of source units;
9. bijectivity of `F.cohomologyMap T T` (Gate 9).

Sufficiency (`countedComparisonAcceptance_of_minimal`) needs no hypothesis on `completed`.
Necessity (`minimal_of_countedComparisonAcceptance`) uses injectivity of `completed`,
which the route obtains from the sound torus premise. Everything here is algebra on the
displayed actual maps; the geometric items 1–6 and 8 remain open.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.PaperFaithful
open JainFirst.AInfinityCategory JainFirst.AInfinityCategory.OneSidedTwistedComplex

namespace JainFirst.Unconditional.Marked

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

section Strict

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q) (U : C.CohomologicalUnits)

/-- The e⁺/f strict model of the given cohomological units: an A∞ structure with strict
units on the unit-pair quiver whose unary operation is the fixed unit-pair differential,
whose positive operations restrict to those of `C`, together with a reverse parity functor
with identity object map and the unit-pair projection as first component. This is exactly
the strictification part of the counted acceptance; it is pure A∞ algebra. -/
@[expose] def UnitPairStrictification : Prop :=
  ∃ (Cp : AInfinityCategory (HomotopyUnitExtension.quiver C)) (_Up : Cp.StrictUnits)
    (_hdp : ∀ X Y, Cp.m.differential X Y = HomotopyUnitExtension.unary C U X Y)
    (_hop : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ j : Fin n, Q.hom (X j.castSucc) (X j.succ)),
      HomotopyUnitExtension.includeHom C (X 0) (X (Fin.last n)) (C.m n X x) =
        Cp.m n X (fun j ↦ HomotopyUnitExtension.includeHom C _ _ (x j)))
    (pback : Cp.ParityFunctor C),
    pback.obj = id ∧
      ∀ X Y, HEq (pback.component.first X Y) (HomotopyUnitExtension.projectHom C U X Y)

end Strict

section TwistedUnits

universe u v u' v' w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} K O} {Q' : ParityLinearQuiver.{u', v', w} K O'}
  (C : AInfinityCategory Q) (B : ParityDGCategory Q') (F : C.ParityFunctor B.toAInfinity)

/-- The twisted extension of `F` preserves cohomological units up to homotopy, for some
family of source twisted units. By `unitPreservingHomotopy_of_source_units` this does not
depend on the family. -/
@[expose] def TwistedUnitPreservation : Prop :=
  ∃ U : (twistedCategory C).CohomologicalUnits,
    V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory B.toAInfinity)
      (twistedFunctor C B.toAInfinity F) U (V4.twistedDgUnits B)

/-- Twisted unit preservation gives the all-cochain mixed unit-action homotopy for any
family of source twisted units, in the exact form of the counted acceptance. -/
theorem exists_twistedUnitAction (h : TwistedUnitPreservation C B F)
    (U : (twistedCategory C).CohomologicalUnits) :
    ∃ κF : ∀ X, Module.End K ((homQuiver B.toAInfinity).hom
        ((twistedFunctor C B.toAInfinity F).obj X)
        ((twistedFunctor C B.toAInfinity F).obj X)),
      ∀ X a,
        (twistedCategory B.toAInfinity).m.differential _ _ (κF X a) +
            κF X ((twistedCategory B.toAInfinity).m.differential _ _ a) =
          (twistedCategory B.toAInfinity).m.comp _ _ _
            ((twistedFunctor C B.toAInfinity F).component.first X X (U.cycle X).val) a - a := by
  obtain ⟨U', hU'⟩ := h
  have hU := unitPreservingHomotopy_of_source_units _ _ _ U' U _ hU'
  have hX : ∀ X, ∃ κ : Module.End K ((homQuiver B.toAInfinity).hom
      ((twistedFunctor C B.toAInfinity F).obj X)
      ((twistedFunctor C B.toAInfinity F).obj X)), ∀ a,
        (twistedCategory B.toAInfinity).m.differential _ _ (κ a) +
            κ ((twistedCategory B.toAInfinity).m.differential _ _ a) =
          (twistedCategory B.toAInfinity).m.comp _ _ _
            ((twistedFunctor C B.toAInfinity F).component.first X X (U.cycle X).val) a - a := by
    intro X
    obtain ⟨b, hb⟩ := hU X
    exact exists_unitAction_homotopy_of_cohomologous (twistedCategory B.toAInfinity)
      (V4.twistedDgUnits B) _ _ ⟨b, hb⟩
  choose κF hκF using hX
  exact ⟨κF, hκF⟩

/-- Conversely the mixed unit-action homotopy gives twisted unit preservation. -/
theorem twistedUnitPreservation_of_action (U : (twistedCategory C).CohomologicalUnits)
    (κF : ∀ X, Module.End K ((homQuiver B.toAInfinity).hom
        ((twistedFunctor C B.toAInfinity F).obj X)
        ((twistedFunctor C B.toAInfinity F).obj X)))
    (hκF : ∀ X a,
        (twistedCategory B.toAInfinity).m.differential _ _ (κF X a) +
            κF X ((twistedCategory B.toAInfinity).m.differential _ _ a) =
          (twistedCategory B.toAInfinity).m.comp _ _ _
            ((twistedFunctor C B.toAInfinity F).component.first X X (U.cycle X).val) a - a) :
    TwistedUnitPreservation C B F :=
  ⟨U, CO.unitPreservingHomotopy_of_action_homotopy _ _ _ U (V4.twistedDgUnits B) κF hκF⟩

end TwistedUnits

section Minimal

universe u' v'

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ⊤ M]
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

/-- The minimal statements equivalent to the counted comparison acceptance. All maps are
the actual counted maps of the displayed disc choices; nothing is an abstract arrow. -/
@[expose] def MinimalComparisonFields : Prop :=
  ∃ (P : CO.DiscChoices D) (fCO : CO.IncidenceFinite D P incidence)
    (hpar : CO.CountParity D P incidence fCO w)
    (hb : ∀ X, CO.ClosedOpenBoundary D P incidence fCO w C X)
    (hcycle : CO2.CountedCycleUnitLaws D P incidence a0 fCO w hpar C hb)
    (POC : CO.DiscChoices D) (opposite : A → Set M)
    (fOC : CO.OpenClosedFinite D T POC opposite)
    (hbOC : CO.OpenClosedBoundary D T POC opposite w fOC C),
    Function.Injective (CO.closedOpen D P incidence fCO w hpar C T (hb T)) ∧
    Function.Surjective (CO.openClosed D T POC opposite w fOC C
      (CO2.countedHochschildSquare D T C) hbOC) ∧
    (∀ X, LinearMap.range (CO.closedOpenZero D P incidence fCO w hpar C X (hb X) ∘ₗ
        CO.openClosed D T POC opposite w fOC C (CO2.countedHochschildSquare D T C) hbOC) ≤
      LinearMap.range ((C.HomCohomologyZero X X).subtype ∘ₗ
        TwoSidedBar.evaluateHomology C X T X)) ∧
    UnitPairStrictification C
      (CO2.countedCohomologicalUnits D P incidence a0 fCO w hpar C hb hcycle) ∧
    TwistedUnitPreservation C B F ∧
    Function.Bijective (F.cohomologyMap T T)

/-- Sufficiency: the minimal statements supply every conjunct of the counted acceptance,
for any completed comparison. Pairings, annulus, Smith transfer, unit-action primitives,
the mixed homotopy and the special tail are all constructed algebraically from them. -/
theorem countedComparisonAcceptance_of_minimal
    (h : MinimalComparisonFields D incidence a0 w C T B F) :
    CountedComparisonAcceptance D incidence a0 w C T B F completed := by
  obtain ⟨P, fCO, hpar, hb, hcycle, POC, opposite, fOC, hbOC, hco, hoc, hcardy,
    hstrict, htw, hbij⟩ := h
  obtain ⟨κL, κR, hu, hU⟩ :=
    exists_sourceCountedUnits_of_cycleLaws D P incidence a0 fCO w hpar C hb hcycle
  obtain ⟨qp, hp, hpair, hadj⟩ := exists_pairings_of_surjective
    (CO.closedOpen D P incidence fCO w hpar C T (hb T))
    (CO.openClosed D T POC opposite w fOC C (CO2.countedHochschildSquare D T C) hbOC) hco hoc
  obtain ⟨annulus, hann⟩ := (exists_annulus_iff_range_le C T
    (fun X ↦ CO.closedOpenZero D P incidence fCO w hpar C X (hb X))
    (CO.openClosed D T POC opposite w fOC C (CO2.countedHochschildSquare D T C) hbOC)).mpr
    hcardy
  obtain ⟨Cp, Up, hdp, hop, pback, hpobj, hpfirst⟩ := hstrict
  obtain ⟨κF, hκF⟩ := exists_twistedUnitAction C B F htw
    (CO.unitPairTwistedUnits C
      (CO.sourceCountedUnits D P incidence a0 fCO w hpar C hb κL κR hu) Cp Up hdp hop)
  exact ⟨P, fCO, hpar, hb, κL, κR, hu, POC, opposite, fOC,
    CO2.countedHochschildSquare D T C, hbOC, qp, hp,
    smithCTransfer_of_injective completed _ hco, hpair, hadj, annulus, hann,
    Cp, Up, hdp, hop, pback, hpobj, hpfirst, κF, hκF,
    specialTail_of_bijective D C T B F hbij⟩

/-- Necessity: given an injective completed comparison (the consumed consequence of the
torus premise), the counted acceptance implies the minimal statements. Hence these are
exactly the literal content of the acceptance on the route. -/
theorem minimal_of_countedComparisonAcceptance (hc : Function.Injective completed)
    (h : CountedComparisonAcceptance D incidence a0 w C T B F completed) :
    MinimalComparisonFields D incidence a0 w C T B F := by
  obtain ⟨P, fCO, hpar, hb, κL, κR, hu, POC, opposite, fOC, hsq, hbOC,
    quantumPairing, hochPairing, hsmith, hpair, hadj, annulus, hcardy,
    Cp, Up, hdp, hop, pback, hpobj, hpfirst, κF, hκF,
    AP, iAP, mAP, dp, hd, p, s, hh, hp, hs, hnat, hpqi, hSmith72⟩ := h
  let := iAP
  let := mAP
  have hco := CO.injective_of_smithCTransfer completed _ hsmith hc
  have hcycle : CO2.CountedCycleUnitLaws D P incidence a0 fCO w hpar C hb := by
    constructor
    · intro X Y a
      refine ⟨κL X Y a.val, ?_⟩
      have h := hu.1 X Y a.val
      rw [LinearMap.mem_ker.mp a.property, map_zero, add_zero] at h
      exact h
    · intro X Y a
      refine ⟨κR X Y a.val, ?_⟩
      have h := hu.2 X Y a.val
      rw [LinearMap.mem_ker.mp a.property, map_zero, add_zero] at h
      exact h
  refine ⟨P, fCO, hpar, hb, hcycle, POC, opposite, fOC, hbOC, hco, ?_, ?_,
    ⟨Cp, Up, hdp, hop, pback, hpobj, hpfirst⟩,
    twistedUnitPreservation_of_action C B F _ κF hκF, ?_⟩
  · exact (pairings_iff_surjective _ _ hco).mp ⟨quantumPairing, hochPairing, hpair, hadj⟩
  · exact (exists_annulus_iff_range_le C T _ _).mp ⟨annulus, hcardy⟩
  · exact CO.homologyMap_bijective_of_comparison_homotopy dp (C.m.differential T T)
      (B.toAInfinity.m.differential _ _) hd (C.differential_sq T T)
      (B.toAInfinity.differential_sq _ _) p s (F.component.first T T) hh hp hs
      (LinearMap.ext (F.chain T T)) hnat hpqi hSmith72

/-- On the route (injective completed comparison) the counted acceptance is exactly the
minimal statements. -/
theorem countedComparisonAcceptance_iff_minimal (hc : Function.Injective completed) :
    CountedComparisonAcceptance D incidence a0 w C T B F completed ↔
      MinimalComparisonFields D incidence a0 w C T B F :=
  ⟨minimal_of_countedComparisonAcceptance D incidence a0 w C T B F completed hc,
    countedComparisonAcceptance_of_minimal D incidence a0 w C T B F completed⟩

end Minimal

end JainFirst.Unconditional.Marked
