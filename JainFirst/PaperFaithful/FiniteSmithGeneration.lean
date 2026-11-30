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

/-! # Generation from the finite-coefficient Smith transfer and counted Cardy identity -/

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

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) [∀ X Y, Fintype (D.Generators X Y)]
  {k A : Type} [Field k] [CharP k 2] [Fintype A]
  (incidence : A → Set M) (a0 : A)
  (w : PolygonClass (TopCat.of M) L →+ Additive kˣ)
  (C : AInfinityCategory (FloerCountData.cochainQuiver (R := k) D.degree)) (T : O)
  {V : Type} [AddCommGroup V] [Module k V]
  (finiteCO : (A →₀ k) →ₗ[k] V)

/-- The source marked, annular and unit data, with Smith's transfer for
the actual finite quantum coefficient count. -/
def FiniteSmithGeneration : Prop :=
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
    CO.SmithCTransfer finiteCO (CO.closedOpen D P incidence fCO w hpar C T (hb T)) ∧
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
    ∃ (Cp : AInfinityCategory (HomotopyUnitExtension.quiver C)) (_Up : Cp.StrictUnits)
      (_hdp : ∀ X Y, Cp.m.differential X Y = HomotopyUnitExtension.unary C
        (CO.sourceCountedUnits D P incidence a0 fCO w hpar C hb κL κR hu) X Y)
      (_hop : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
        (x : ∀ j : Fin n, D.Generators (X j.castSucc) (X j.succ) →₀ k),
        HomotopyUnitExtension.includeHom C (X 0) (X (Fin.last n)) (C.m n X x) =
          Cp.m n X (fun j ↦ HomotopyUnitExtension.includeHom C _ _ (x j)))
      (pback : Cp.ParityFunctor C),
      pback.obj = id ∧
      (∀ X Y, HEq (pback.component.first X Y) (HomotopyUnitExtension.projectHom C
        (CO.sourceCountedUnits D P incidence a0 fCO w hpar C hb κL κR hu) X Y))

/-- Finite-coefficient injectivity gives split-generation of the source torus. -/
theorem splitGenerates_of_finiteSmith (hinj : Function.Injective finiteCO)
    (h : FiniteSmithGeneration D incidence a0 w C T finiteCO) :
    ∃ U : (twistedCategory C).CohomologicalUnits, TorusSplitGenerates C U T := by
  obtain ⟨P, fCO, hpar, hb, κL, κR, hu, POC, opposite, fOC, hsq, hbOC,
    quantumPairing, hochPairing, hsmith, hpair, hadj, annulus, hcardy,
    Cp, Up, hdp, hop, pback, hpobj, hpfirst⟩ := h
  have hco := CO.injective_of_smithCTransfer finiteCO
    (CO.closedOpen D P incidence fCO w hpar C T (hb T)) hsmith hinj
  let U := CO.sourceCountedUnits D P incidence a0 fCO w hpar C hb κL κR hu
  let UT := CO.unitPairTwistedUnits C U Cp Up hdp hop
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
  exact ⟨UT, hgen⟩

end JainFirst.PaperFaithful
