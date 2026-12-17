module

public import JainFirst.PaperFaithful.CO.Units
public import JainFirst.PaperFaithful.CO.OpenClosed
public import JainFirst.PaperFaithful.CO.Torus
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
# The comparison field from count identities, without endpoint hypotheses

This conditional assembly fixes the actual CO and OC maps before stating duality or
Cardy. The units are the actual nullary CO counts. Generation follows from the bar
criterion through a specified unit-pair model. Target twisted units are constructed
from the DG identities. Unit preservation and the torus endomorphism comparison
concern the SAME functor `F` and its actual `twistedFunctor` extension.

No hypothesis is `TorusSplitGenerates`, `ExactCountExtension`, units on `Tw C`, or
bijectivity of `F.cohomologyMap T T`. Open hypotheses instead give count identities,
a strictification model, forgetting-unit homotopies, and a chain-homotopy square to
Smith's special pearl unary map. Native annulus realization and identification of
that special map with the cited map remain open; this file does not disguise them
as a citations-only theorem.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open scoped ContDiff Manifold
open JainFirst.Floer JainFirst.Floer.V3
open JainFirst.AInfinityCategory JainFirst.AInfinityCategory.OneSidedTwistedComplex

namespace JainFirst.PaperFaithful.CO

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
  (P : DiscChoices D) (incidence : A → Set M) (a0 : A)
  (fCO : IncidenceFinite D P incidence)
  (w : PolygonClass (TopCat.of M) L →+ Additive kˣ)
  (hpar : CO.CountParity D P incidence fCO w)
  (C : AInfinityCategory (FloerCountData.cochainQuiver (R := k) D.degree))
  (hb : ∀ X, ClosedOpenBoundary D P incidence fCO w C X)
  (κL κR : ∀ X Y, Module.End k (D.Generators X Y →₀ k))
  (hu : UnitActionBoundary D P incidence a0 fCO w hpar C hb κL κR)
  (T : O)

/-- CE09, construction-existence: the fixed counted units used in the assembly. -/
abbrev sourceCountedUnits := countedUnits D P incidence a0 fCO w hpar C hb κL κR hu

variable (POC : DiscChoices D) (opposite : A → Set M)
  (fOC : OpenClosedFinite D T POC opposite)
  (hsq : HochschildSquare D T C)
  (hbOC : OpenClosedBoundary D T POC opposite w fOC C)

/-- CE08, construction-existence: the homology of the explicit actual-chord cyclic complex. -/
abbrev countedChainHomology := (hochschildBoundary D T C).homology hsq

/-- AD10, adaptation: generation and all comparison-field witnesses from precise count
identities. `annulus` still requires a native counted realization; its displayed Cardy
identity is an OPEN adaptation. `s` still requires Smith's special-pearl identification.
Neither missing construction is supplied by naming an abstract linear map. -/
theorem comparisonField_of_counted_identities
    (quantumPairing : (A →₀ k) ≃ₗ[k] Module.Dual k (A →₀ k))
    (hochPairing : (restrictedComplex D C T).homology 0 →ₗ[k]
      Module.Dual k (countedChainHomology D C T hsq))
    (hco : Function.Injective (closedOpen D P incidence fCO w hpar C T (hb T)))
    (hpair : Set.InjOn hochPairing
      (Set.range (closedOpen D P incidence fCO w hpar C T (hb T))))
    (hadj : ∀ q z,
      quantumPairing q (openClosed D T POC opposite w fOC C hsq hbOC z) =
        hochPairing (closedOpen D P incidence fCO w hpar C T (hb T) q) z)
    (annulus : ∀ X, countedChainHomology D C T hsq →ₗ[k] TwoSidedBar.HomologyZero C X T X)
    (hcardy : ∀ X z, (TwoSidedBar.evaluateHomology C X T X (annulus X z)).val =
      closedOpenZero D P incidence fCO w hpar C X (hb X)
        (openClosed D T POC opposite w fOC C hsq hbOC z))
    (Cp : AInfinityCategory
      (HomotopyUnitExtension.quiver C)) (Up : Cp.StrictUnits)
    (hdp : ∀ X Y, Cp.m.differential X Y = HomotopyUnitExtension.unary C
      (sourceCountedUnits D P incidence a0 fCO w hpar C hb κL κR hu) X Y)
    (hop : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ j : Fin n, D.Generators (X j.castSucc) (X j.succ) →₀ k),
      HomotopyUnitExtension.includeHom C (X 0) (X (Fin.last n)) (C.m n X x) =
        Cp.m n X (fun j ↦ HomotopyUnitExtension.includeHom C _ _ (x j)))
    (pback : Cp.ParityFunctor C) (hpobj : pback.obj = id)
    (hpfirst : ∀ X Y, HEq (pback.component.first X Y)
      (HomotopyUnitExtension.projectHom C
        (sourceCountedUnits D P incidence a0 fCO w hpar C hb κL κR hu) X Y))
    {O' : Type u'} {Q' : ParityLinearQuiver.{u', v', 0} k O'} (B : ParityDGCategory Q')
    (F : C.ParityFunctor B.toAInfinity)
    (κF : ∀ X, Module.End k ((homQuiver B.toAInfinity).hom
      ((twistedFunctor C B.toAInfinity F).obj X) ((twistedFunctor C B.toAInfinity F).obj X)))
    (hκF : ∀ X a,
      (twistedCategory B.toAInfinity).m.differential _ _ (κF X a) +
          κF X ((twistedCategory B.toAInfinity).m.differential _ _ a) =
        (twistedCategory B.toAInfinity).m.comp _ _ _
          ((twistedFunctor C B.toAInfinity F).component.first X X
            ((unitPairTwistedUnits C
              (sourceCountedUnits D P incidence a0 fCO w hpar C hb κL κR hu)
              Cp Up hdp hop).cycle X).val) a - a)
    {AP : Type} [AddCommGroup AP] [Module k AP]
    (dp : Module.End k AP) (hd : dp ∘ₗ dp = 0)
    (p : AP →ₗ[k] (D.Generators T T →₀ k))
    (s h : AP →ₗ[k] Q'.hom (F.obj T) (F.obj T))
    (hp : p ∘ₗ dp = C.m.differential T T ∘ₗ p)
    (hs : s ∘ₗ dp = B.toAInfinity.m.differential _ _ ∘ₗ s)
    (hnat : F.component.first T T ∘ₗ p - s =
      B.toAInfinity.m.differential _ _ ∘ₗ h + h ∘ₗ dp)
    (hpqi : Function.Bijective (homologyMap p hd (C.differential_sq T T) hp))
    (hSmith72 : Function.Bijective
      (homologyMap s hd (B.toAInfinity.differential_sq _ _) hs)) :
    ∃ (U : (twistedCategory C).CohomologicalUnits)
      (W : (twistedCategory B.toAInfinity).CohomologicalUnits),
      V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory B.toAInfinity)
        (twistedFunctor C B.toAInfinity F) U W ∧
      TorusSplitGenerates C U T ∧ Function.Bijective (F.cohomologyMap T T) ∧
      ∀ X Y, Function.Bijective (F.cohomologyMap X Y) := by
  let U := sourceCountedUnits D P incidence a0 fCO w hpar C hb κL κR hu
  let UT := unitPairTwistedUnits C U Cp Up hdp hop
  let WT := V4.twistedDgUnits B
  let (X : O) : Module.Finite k
      ((FloerCountData.cochainQuiver (R := k) D.degree).hom T X) :=
    inferInstanceAs (Module.Finite k (D.Generators T X →₀ k))
  have hgen : TorusSplitGenerates C UT T :=
    torusSplitGenerates_of_cardy_unitPair C U T Cp Up hdp hop pback hpobj hpfirst
      (Finsupp.single a0 1) (closedOpen D P incidence fCO w hpar C T (hb T))
      (openClosed D T POC opposite w fOC C hsq hbOC) quantumPairing hochPairing hco
      hpair hadj (fun X ↦ closedOpenZero D P incidence fCO w hpar C X (hb X)) annulus
      (fun X ↦ countedUnits_normalization D P incidence a0 fCO w hpar C hb κL κR hu X)
      hcardy
  have hunit := unitPreservingHomotopy_of_action_homotopy (twistedCategory C)
    (twistedCategory B.toAInfinity) (twistedFunctor C B.toAInfinity F) UT WT κF hκF
  have htorus := torusMap_bijective_of_pearl_square C B.toAInfinity F T dp hd p s h hp hs
    hnat hpqi hSmith72
  exact ⟨UT, WT, hunit, hgen, htorus,
    V4.cohomologyMap_bijective_of_exactCountExtension C B.toAInfinity F T
      ⟨UT, WT, hunit, hgen⟩ htorus⟩

end JainFirst.PaperFaithful.CO
