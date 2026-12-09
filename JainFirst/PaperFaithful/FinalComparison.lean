module

public import JainFirst.PaperFaithful.FinalSpecial
public import JainFirst.PaperFaithful.RootTransport
public import JainFirst.PaperFaithful.RootUnits
public import JainFirst.PaperFaithful.CO2.CountedCyclic
public import JainFirst.PaperFaithful.ClassesComparison
import all JainFirst.PaperFaithful.ClassesComparison
import all JainFirst.PaperFaithful.RootTransport
import all JainFirst.PaperFaithful.RootUnits
import all JainFirst.PaperFaithful.CO2.CountedCyclic

/-!
# Construction data and equation obligations for the counted comparison

M9e separates CE07--CE09 from AD08--AD11. All source maps, annular maps,
unit models, and the fixed special pearl datum are selected as construction data.
The Props below state finiteness, source assertions, and comparison equations
separately. In particular neither native `SmithCTransfer` nor the unrestricted
special-square existential is an input. They are proved outputs of the adapter.

The explicitly specified source-model option does not construct the geometry of
the source pearl, annular, or marked models. Their realization is open construction
work, as explained in the final report, rather than a consequence of a citation.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open JainFirst.Floer JainFirst.Floer.V3
open JainFirst.AInfinityCategory JainFirst.AInfinityCategory.OneSidedTwistedComplex
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

universe u' v'

/-- S01/CE07: fixed source quantum, completed and full Hochschild carriers and
their two actual CO maps. No native map, transfer theorem, or injectivity is a field. -/
structure FinalSmithSourceData (k : Type) [Field k] where
  /-- The source quantum carrier. -/
  quantumSpace : ModuleCat.{0} k
  /-- The source completed length-zero carrier. -/
  completedSpace : ModuleCat.{0} k
  /-- The source full restricted Hochschild carrier, including length zero. -/
  hochSpace : ModuleCat.{0} k
  /-- The specified source completed length-zero CO count. -/
  completed : quantumSpace →ₗ[k] completedSpace
  /-- The specified source restricted categorical CO count. -/
  co : quantumSpace →ₗ[k] hochSpace

section Comparison

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) [∀ X Y, Fintype (D.Generators X Y)]
  {k R A : Type} [Field k] [CharP k 2] [CommRing R] [Algebra k R] [CharP R 2]
  [Fintype A] (incidence : A → Set M) (a0 : A)
  (w : PolygonClass (TopCat.of M) L →+ Additive kˣ)
  (C : AInfinityCategory (FloerCountData.cochainQuiver (R := k) D.degree)) (T : O)
  {O' : Type u'} {Q' : ParityLinearQuiver.{u', v', 0} k O'} (B : ParityDGCategory Q')
  (F : C.ParityFunctor B.toAInfinity)
  {Qhat : Type} [AddCommGroup Qhat] [Module k Qhat]
  (completed : (A →₀ k) →ₗ[k] Qhat)
  (hsq : CO.HochschildSquare D T C) (n : ℕ)

/-- CE07/CE08/CE09/C30: specified construction data, with no acceptance theorem
fields. `Cp` and `Up` are the constructed strict unital algebraic object; no assertion
that it agrees with the counted category is stored. Source carriers and arrows are
fixed independently of the naturality equations and of native bijectivity. -/
structure FinalComparisonData (_completed : (A →₀ k) →ₗ[k] Qhat) where
  /-- C09: actual source marked-disc choices. -/
  P : CO.DiscChoices D
  /-- C15: actual incoming marked-disc choices. -/
  POC : CO.DiscChoices D
  /-- C15: opposite incidence cells. -/
  opposite : A → Set M
  /-- C21: specified restricted-Hochschild pairing. -/
  hochPairing : (CO.restrictedComplex D C T).homology 0 →ₗ[k]
    Module.Dual k (CO.countedChainHomology D C T hsq)
  /-- C23: the specified annular count in the bar realization. -/
  annulus : ∀ X, CO.countedChainHomology D C T hsq →ₗ[k]
    TwoSidedBar.HomologyZero C X T X
  /-- C25: the specified e-plus/f category. -/
  Cp : AInfinityCategory (HomotopyUnitExtension.quiver C)
  /-- C25: its constructed strict unit object. -/
  Up : Cp.StrictUnits
  /-- C27: the specified reverse functor. -/
  pback : Cp.ParityFunctor C
  /-- C28: the same functor's mixed forgetting-unit homotopies. -/
  κF : ∀ X, Module.End k ((homQuiver B.toAInfinity).hom
    ((twistedFunctor C B.toAInfinity F).obj X)
    ((twistedFunctor C B.toAInfinity F).obj X))
  /-- S01: the fixed source carriers and actual source maps. -/
  source : FinalSmithSourceData k
  /-- S01: the source/native quantum identification. -/
  quantum : (A →₀ k) ≃ₗ[k] source.quantumSpace
  /-- S01: the completed-target comparison. -/
  completedComparison : Qhat →ₗ[k] source.completedSpace
  /-- S01: the full Hochschild comparison. Injectivity is not required. -/
  hochschildComparison : (CO.restrictedComplex D C T).homology 0 →ₗ[k] source.hochSpace
  /-- C30/S02: the fixed product-Morse pearl and curved mixed construction datum. -/
  special : SpecialPearlData k R n (D.Generators T T →₀ k) (Q'.hom (F.obj T) (F.obj T))

variable (d : FinalComparisonData (R := R) D C T B F hsq n completed) (W a : R)

/-- C10/C16/C30, CE04/CE07/CE08: finiteness of the actual marked fibres and the
two exact operator equations of the fixed special pearl/mixed construction. -/
def FinalComparisonConstructed : Prop :=
  CO.IncidenceFinite D d.P incidence ∧ CO.OpenClosedFinite D T d.POC d.opposite ∧
    SpecialPearlConstructed d.special W a

variable (hc : FinalComparisonConstructed D incidence C T B F completed hsq n d W a)
  (quantumPairing : (A →₀ k) ≃ₗ[k] Module.Dual k (A →₀ k))

/-- C11/C12/C14/C18/C19/C21/C22/C24/C26/C27/C29/C31--C34:
AD08/AD09/AD10/AD11/LI08, explicitly open equations on the selected counts.
The Smith source transfer is transported by its two actual-map squares; it is not
assumed natively. The special fragment fixes `d.special.p` and `fixedSpecialMap`.
Inverse comparison homotopies replace native homology-bijectivity premises. -/
def FinalComparisonAdaptation : Prop :=
  ∃ (hpar : CO.CountParity D d.P incidence hc.1 w)
    (hb : ∀ X, CO.ClosedOpenBoundary D d.P incidence hc.1 w C X)
    (hcycle : CO2.CountedCycleUnitLaws D d.P incidence a0 hc.1 w hpar C hb)
    (hbOC : CO.OpenClosedBoundary D T d.POC d.opposite w hc.2.1 C),
    Function.Injective d.completedComparison ∧
    d.source.completed ∘ₗ d.quantum.toLinearMap = d.completedComparison ∘ₗ completed ∧
    d.source.co ∘ₗ d.quantum.toLinearMap = d.hochschildComparison ∘ₗ
      CO.closedOpen D d.P incidence hc.1 w hpar C T (hb T) ∧
    Set.InjOn d.hochPairing (Set.range (CO.closedOpen D d.P incidence hc.1 w hpar C T
      (hb T))) ∧
    (∀ q z, quantumPairing q (CO.openClosed D T d.POC d.opposite w hc.2.1 C hsq hbOC z) =
      d.hochPairing (CO.closedOpen D d.P incidence hc.1 w hpar C T (hb T) q) z) ∧
    (∀ X z, (TwoSidedBar.evaluateHomology C X T X (d.annulus X z)).val =
      CO.closedOpenZero D d.P incidence hc.1 w hpar C X (hb X)
        (CO.openClosed D T d.POC d.opposite w hc.2.1 C hsq hbOC z)) ∧
    let U := CO2.countedCohomologicalUnits D d.P incidence a0 hc.1 w hpar C hb hcycle
    ∃ (hdp : ∀ X Y, d.Cp.m.differential X Y = HomotopyUnitExtension.unary C U X Y)
      (hop : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
        (x : ∀ j : Fin n, D.Generators (X j.castSucc) (X j.succ) →₀ k),
        HomotopyUnitExtension.includeHom C (X 0) (X (Fin.last n)) (C.m n X x) =
          d.Cp.m n X (fun j ↦ HomotopyUnitExtension.includeHom C _ _ (x j))),
      d.pback.obj = _root_.id ∧
      (∀ X Y, HEq (d.pback.component.first X Y)
        (HomotopyUnitExtension.projectHom C U X Y)) ∧
      (∀ X b, (twistedCategory B.toAInfinity).m.differential _ _ (d.κF X b) +
          d.κF X ((twistedCategory B.toAInfinity).m.differential _ _ b) =
        (twistedCategory B.toAInfinity).m.comp _ _ _
          ((twistedFunctor C B.toAInfinity F).component.first X X
            ((CO.unitPairTwistedUnits C U d.Cp d.Up hdp hop).cycle X).val) b - b) ∧
      SpecialPearlComparisons d.special (C.m.differential T T)
        (B.toAInfinity.m.differential _ _) ∧
      FixedSpecialSquare d.special (B.toAInfinity.m.differential _ _) (F.component.first T T)

/-- LI07/S01, literature: Smith v4 Theorem C, PDF p.6, on the specified source
maps. Its native realization and its two comparison squares are AD09. -/
def FinalSmithCAssertion : Prop := CO.SmithCTransfer d.source.completed d.source.co

/-- LI07(source)/AD11/LI08/S02, literature part: Smith v4 Corollary 7.2,
PDF p.50, on the fixed constructed special pearl map. Smith 1910.01096v3,
pp.28--32 specifies the product-Morse/gauge-hypertorus/Y-tree choices. The
character-weighted realization and native curved comparison remain adaptations. -/
def FinalSpecialAssertion : Prop :=
  ∀ ha : SpecialPearlComparisons d.special (C.m.differential T T)
      (B.toAInfinity.m.differential _ _),
    SpecialPearlSourceAssertion d.special (C.m.differential T T)
      (B.toAInfinity.m.differential _ _) W a hc.2.2 ha

/-- CE07--CE09/AD08--AD11: wiring from the three separate classes into the exact
old lower interface. The unrestricted special existential and native Smith transfer
are outputs. No additional analytic or categorical theorem is proved here. -/
theorem countedComparisonAcceptance_of_final
    (hlit : FinalSmithCAssertion D C T B F completed hsq n d ∧
      FinalSpecialAssertion D incidence C T B F completed hsq n d W a hc)
    (ha : FinalComparisonAdaptation D incidence a0 w C T B F completed hsq n d W a hc
      quantumPairing) :
    CountedComparisonAcceptance D incidence a0 w C T B F completed := by
  rcases ha with ⟨hpar, hb, hcycle, hbOC, hinj, hsquare, hcoSquare,
    hpair, hadj, hcardy, hdp, hop, hpobj, hpfirst, hκF, hspecial, hnat⟩
  obtain ⟨κL, κR, hu, _hU⟩ :=
    exists_sourceCountedUnits_of_cycleLaws D d.P incidence a0 hc.1 w hpar C hb hcycle
  have hsmith := smithCTransfer_of_source_squares completed
    (CO.closedOpen D d.P incidence hc.1 w hpar C T (hb T))
    d.source.completed d.source.co d.quantum d.completedComparison d.hochschildComparison
    hinj hsquare hcoSquare hlit.1
  obtain ⟨AP, iAP, mAP, dp, hd, p, s, hh, hp, hs, hnat', hpqi, hsqi⟩ :=
    unrestrictedSpecialSquare_of_fixed d.special (C.m.differential T T)
      (B.toAInfinity.m.differential _ _) (C.differential_sq T T)
      (B.toAInfinity.differential_sq _ _) W a hc.2.2 hspecial (hlit.2 hspecial)
      (F.component.first T T) hnat
  let := iAP
  let := mAP
  exact ⟨d.P, hc.1, hpar, hb, κL, κR, hu, d.POC, d.opposite, hc.2.1, hsq, hbOC,
    quantumPairing, d.hochPairing, hsmith, hpair, hadj, d.annulus, hcardy,
    d.Cp, d.Up, hdp, hop, d.pback, hpobj, hpfirst, d.κF, hκF,
    AP, iAP, mAP, dp, hd, p, s, hh, hp, hs, hnat', hpqi, hsqi⟩

end Comparison

/-- C20, discharged algebra: the canonical complementary-incidence pairing.
This constructs the perfect pairing directly from the finite incidence basis;
adjointness of the actual CO/OC counts is the separate C22 obligation. -/
def finalIncidencePairing (k ι : Type) [Field k] [Fintype ι] [DecidableEq ι] :
    (Finset ι →₀ k) ≃ₗ[k] Module.Dual k (Finset ι →₀ k) := by
  classical
  let b : Module.Basis (Finset ι) k (Finset ι →₀ k) := Finsupp.basisSingleOne
  let e : Finset ι ≃ Finset ι := ⟨fun S ↦ Sᶜ, fun S ↦ Sᶜ,
    compl_compl, compl_compl⟩
  exact b.equiv b.dualBasis e

/-- C20: the fixed perfect pairing has the geometric complementary-cell matrix. -/
theorem finalIncidencePairing_single (k ι : Type) [Field k] [Fintype ι] [DecidableEq ι]
    (s t : Finset ι) :
    finalIncidencePairing k ι (Finsupp.single s 1) (Finsupp.single t 1) =
      if sᶜ = t then 1 else 0 := by
  classical
  change (finalIncidencePairing k ι)
    ((Finsupp.basisSingleOne : Module.Basis (Finset ι) k _) s)
    ((Finsupp.basisSingleOne : Module.Basis (Finset ι) k _) t) = _
  simp only [finalIncidencePairing, Module.Basis.equiv_apply,
    Module.Basis.dualBasis_apply_self, Equiv.coe_fn_mk]
  simp only [eq_comm]

end JainFirst.PaperFaithful
