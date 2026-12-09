module

public import JainFirst.PaperFaithful.FinalGraph
public import JainFirst.PaperFaithful.FinalGeometry
public import JainFirst.PaperFaithful.FinalLiterature
public import JainFirst.PaperFaithful.RootSources
import all JainFirst.PaperFaithful.RootAssembly
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.Floer.V4.Cards.Algebra3RootWiring
import all JainFirst.PaperFaithful.ClassesAssembly
import all JainFirst.PaperFaithful.ClassesFunctor
import all JainFirst.PaperFaithful.ClassesNative
import all JainFirst.PaperFaithful.ReducedConstruction
import all JainFirst.PaperFaithful.Pearl.LocalConstruction
import all JainFirst.PaperFaithful.RootSelectedDomain
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# The final honest three-class conditional theorem

The only theorem claimed is conditional. `CitedAssertions`, `ConstructionExistence`
and `AdaptationObligations` are Props, not structures of unproved theorems.
Construction fixes all data before source assertions and comparison equations.
The special pearl datum is fixed before the native functor presentation, has the
specified product-Morse domain and curved mixed operator, and is transported only
along its actual target-object equality. There is no unrestricted special-square
existential in any of the three final premises.

Quantification over construction proofs refers to their selected witnesses, not
to all arbitrary raw linear maps. Proof irrelevance makes these selections agree
for any two proofs of the same construction proposition. The source realization
and every native adaptation remain open hypotheses. The final adapter is wiring
through `jainFirstConjecture_of_compactified`, with no native analysis.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3

namespace JainFirst.PaperFaithful

universe u v

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
set_option quotPrecheck false

set_option allowUnsafeReducibility true in
attribute [local reducible] V2.decoration

section Selected

variable (hconstruction : CompactifiedConstructionExistence) (i : ClassesInput)

local notation "D" => compactifiedGeometry hconstruction i
local notation "fg" => compactifiedGenerators hconstruction i
local notation "hN" => (compactifiedGeometry_accepted hconstruction i).2
local notation "fR" => positiveRigidFiniteness_of_nativeCompactification D _ _ (hN).1
local notation "fS" => positiveRigidFiniteness_of_nativeCompactification _ _ _ (hN).2.1
local notation "fT" => positiveRigidFiniteness_of_nativeCompactification _ _ _ (hN).2.2
local notation "S" => V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
local notation "T" => CO.universalGeometry i.graph D
local notation "w" => CO.sourceCharacter i.graph i.weight i.vertexLift i.edgeLift

local instance finalSelectedGenerators : ∀ X Y,
    Fintype ((compactifiedGeometry hconstruction i).Generators X Y) := fg
local instance finalSelectedSourceGenerators : ∀ X Y,
    Fintype ((V2.pullbackGeometry (compactifiedGeometry hconstruction i)
      (some : V2.Label → Option V2.Label)).Generators X Y) :=
  fun X Y ↦ fg (some X) (some Y)
local instance finalSelectedTorusGenerators : ∀ X Y : Unit,
    Fintype ((CO.universalGeometry i.graph
      (compactifiedGeometry hconstruction i)).Generators X Y) :=
  fun _ _ ↦ fg none none

/-- CE04/CE07/CE08/CE09: lower construction existence on the exact selected
ordinary datum. The only proof arguments are the already derived count predicates
needed to form the categories. No adaptation equation or source assertion occurs. -/
def FinalLowerConstructionAt : Prop :=
  ∀ (hdegree : CountParity S fS) (hboundary : WeightedBoundary S fS w)
    (hTdegree : CountParity T fT)
    (hTboundary : RingWeightedBoundary T fT
      (CO.universalWeight i.graph i.weight i.vertexLift i.edgeLift))
    (hsquare : ∀ X : V2.Label,
      MixedScalarSquare D fR (completedWeight i.graph i.weight i.vertexLift i.edgeLift)
        none (some X) (completedPotential i.weight)),
    ∃ d : FinalGraphData (fG := fg) i.graph i.cubic i.weight i.vertexWeights i.vertexLift i.edgeLift
        D fR fT (monotoneCategory S fS w hdegree hboundary)
          hTdegree hTboundary hsquare w,
      FinalGraphConstructed (fG := fg) i.graph i.cubic i.weight i.vertexWeights
        i.vertexLift i.edgeLift
        D fR fT w (monotoneCategory S fS w hdegree hboundary)
        hTdegree hTboundary hsquare d

variable (hlower : FinalLowerConstructionAt hconstruction i)
  (hdegree : CountParity
    (V2.pullbackGeometry (compactifiedGeometry hconstruction i)
      (some : V2.Label → Option V2.Label))
    (positiveRigidFiniteness_of_nativeCompactification _ _ _
      (compactifiedGeometry_accepted hconstruction i).2.2.1))
  (hboundary : WeightedBoundary
    (V2.pullbackGeometry (compactifiedGeometry hconstruction i)
      (some : V2.Label → Option V2.Label))
    (positiveRigidFiniteness_of_nativeCompactification _ _ _
      (compactifiedGeometry_accepted hconstruction i).2.2.1)
    (CO.sourceCharacter i.graph i.weight i.vertexLift i.edgeLift))
  (hTdegree : CountParity
    (CO.universalGeometry i.graph (compactifiedGeometry hconstruction i))
    (positiveRigidFiniteness_of_nativeCompactification _ _ _
      (compactifiedGeometry_accepted hconstruction i).2.2.2))
  (hTboundary : RingWeightedBoundary
    (CO.universalGeometry i.graph (compactifiedGeometry hconstruction i))
    (positiveRigidFiniteness_of_nativeCompactification _ _ _
      (compactifiedGeometry_accepted hconstruction i).2.2.2)
    (CO.universalWeight i.graph i.weight i.vertexLift i.edgeLift))
  (hsquare : ∀ X : V2.Label,
    MixedScalarSquare (compactifiedGeometry hconstruction i)
      (positiveRigidFiniteness_of_nativeCompactification _ _ _
        (compactifiedGeometry_accepted hconstruction i).2.1)
      (completedWeight i.graph i.weight i.vertexLift i.edgeLift)
      none (some X) (completedPotential i.weight))

/-- CE04/CE07--CE09: all lower data are fixed by this construction selection,
before asserting literature or native comparison equations. -/
def finalSelectedGraph : FinalGraphData (fG := fg) i.graph i.cubic i.weight i.vertexWeights
    i.vertexLift i.edgeLift D fR fT (monotoneCategory S fS w hdegree hboundary)
      hTdegree hTboundary hsquare w :=
  Classical.choose (hlower hdegree hboundary hTdegree hTboundary hsquare)

/-- CE04--CE09: the exact selected lower construction acceptances. -/
theorem finalSelectedGraph_constructed :
    FinalGraphConstructed (fG := fg) i.graph i.cubic i.weight i.vertexWeights
        i.vertexLift i.edgeLift
      D fR fT w (monotoneCategory S fS w hdegree hboundary)
        hTdegree hTboundary hsquare
      (finalSelectedGraph hconstruction i hlower hdegree hboundary
        hTdegree hTboundary hsquare) :=
  Classical.choose_spec (hlower hdegree hboundary hTdegree hTboundary hsquare)

omit hdegree hboundary hTdegree hTboundary hsquare in
/-- LI06/LI07: the fixed source PSS, Smith C and special-pearl assertions on
these selected construction data. Their exact sources/pages are recorded in
`FinalPSSSourceAssertion`, `FinalSmithCAssertion` and `FinalSpecialAssertion`. -/
def FinalLowerCitedAt : Prop :=
  ∀ hdegree hboundary hTdegree hTboundary hsquare,
    FinalGraphCited (fG := fg) i.graph i.cubic i.weight i.vertexWeights i.vertexLift i.edgeLift
      D fR fT w (monotoneCategory S fS w hdegree hboundary)
        hTdegree hTboundary hsquare
      (finalSelectedGraph hconstruction i hlower hdegree hboundary
        hTdegree hTboundary hsquare)
      (finalSelectedGraph_constructed hconstruction i hlower hdegree hboundary
        hTdegree hTboundary hsquare)

omit hdegree hboundary hTdegree hTboundary hsquare in
/-- AD03--AD11/LI08: all marked-map, fixed-special-square and local/PSS
adaptation equations on the selected lower data. No native endpoint is assumed. -/
def FinalLowerAdaptationAt : Prop :=
  ∀ hdegree hboundary hTdegree hTboundary hsquare,
    FinalGraphAdaptation (fG := fg) i.graph i.cubic i.weight i.vertexWeights i.vertexLift i.edgeLift
      D fR fT w (monotoneCategory S fS w hdegree hboundary)
        hTdegree hTboundary hsquare
      (finalSelectedGraph hconstruction i hlower hdegree hboundary
        hTdegree hTboundary hsquare)
      (finalSelectedGraph_constructed hconstruction i hlower hdegree hboundary
        hTdegree hTboundary hsquare)

omit hdegree hboundary hTdegree hTboundary hsquare in
/-- CE04--CE09/AD03--AD11: wire the separated lower fields into the exact old
acceptance for this selected datum. The old unrestricted square is proved output. -/
theorem fixedCountedAcceptances_of_finalSelected
    (hlit : FinalLowerCitedAt hconstruction i hlower)
    (ha : FinalLowerAdaptationAt hconstruction i hlower) :
    FixedCountedAcceptances i.graph i.cubic i.weight i.vertexWeights i.vertexLift i.edgeLift
      D fg fR fS fT := by
  intro hd hb htd htb hs
  exact fixedCountedAcceptances_of_finalGraph (fG := fg) i.graph i.cubic i.weight i.vertexWeights
    i.vertexLift i.edgeLift D fR fT w (monotoneCategory S fS w hd hb) htd htb hs
    (finalSelectedGraph hconstruction i hlower hd hb htd htb hs)
    (finalSelectedGraph_constructed hconstruction i hlower hd hb htd htb hs)
    (hlit hd hb htd htb hs) (ha hd hb htd htb hs)

end Selected

/-- CE04/CE07--CE09: all lower constructions for the fixed compactified data.
Universal repetitions over actual graph inputs are one ledger field family. -/
@[expose] def FinalLowerConstructionExistence (hc : CompactifiedConstructionExistence) : Prop :=
  ∀ i, FinalLowerConstructionAt hc i

/-- CE01--CE09, OPEN: conjunction of ordinary geometry construction, specified
source literature-model data, and lower marked/annular/unit/local/PSS/special
construction existence. Ordinary AD01 is an argument to the lower construction,
not a theorem stored in it. All lower acceptances are finiteness, exhaustive
compactification, object/operator equations or fixed-data identifications. -/
@[expose] def ConstructionExistence : Prop :=
  FinalGeometryExistence ∧ Nonempty FinalLiteratureData ∧
    ∀ (hc : FinalGeometryExistence) (ha : FinalOrdinaryAdaptation hc),
      FinalLowerConstructionExistence (compactifiedConstruction_of_finalGeometry hc ha)

/-- S03/S06: select the source objects/maps once from explicit construction data.
This selection adds no source theorem. -/
def finalLiteratureData (hc : ConstructionExistence) : FinalLiteratureData :=
  Classical.choice hc.2.1

/-- LI01, OPEN literature: Lazzarini Theorem A, printed pp.213--214,
local PDF pp.1--2, on actual tame trine discs, including the image and discrete
distinct-class intersection conclusions. Its eligible domain is inhabited. -/
def LiteratureLI01 : Prop := TrineLazzariniStatement

/-- LI02, OPEN literature: BC12 Section 2.2/Proposition 2.2.1, journal PDF
pp.6--8 (printed pp.968--970), and Buhovsky v3 Theorems 4--5, PDF pp.13--14,
on the selected source models. This retained source route is redundant for the
direct class-refined local count proof, not an extra native conclusion. -/
def LiteratureLI02 : Prop :=
  ∀ hc : ConstructionExistence, FinalBC12Assertions (finalLiteratureData hc)

/-- LI04, OPEN literature: BC12 equation (17), journal PDF p.16, printed p.978,
on the selected integral evaluation pushforwards. Two-torsion is retained. Its
native cycle comparison is T07/T08, not part of the citation. -/
def LiteratureLI04 : Prop :=
  ∀ hc : ConstructionExistence, FinalBC12BoundaryAssertions (finalLiteratureData hc)

/-- LI06/LI07, OPEN literature: Zapolsky v2 5.7/5.8, PDF pp.106--107;
Smith v4 Theorem C, PDF p.6, and Corollary 7.2, PDF p.50, with Smith
1910.01096v3 Sections 6.2--6.4, PDF pp.28--32, fixing the special source model.
Only the exact selected source maps are asserted; native comparison is AD05/AD09/AD11.
Smith C.7 is an optional route, replaced here by actual incidence normalization. -/
def LiteratureLI06LI07 : Prop :=
  ∀ (hc : ConstructionExistence) (ha : FinalOrdinaryAdaptation hc.1) (i : ClassesInput),
    FinalLowerCitedAt (compactifiedConstruction_of_finalGeometry hc.1 ha) i
      (hc.2.2 hc.1 ha i)

/-- The five open literature inventory families, as an explicit conjunction of
Props. LI03 is proved coefficient algebra, LI05 is subsumed by the direct local
proof, and LI08 is a native same-map adaptation. No citation is installed as an axiom. -/
@[expose] def CitedAssertions : Prop :=
  LiteratureLI01 ∧ LiteratureLI02 ∧ LiteratureLI04 ∧ LiteratureLI06LI07

/-- AD01/AD03--AD11/LI08, OPEN: conjunction of the ordinary selected-data
adaptations and every lower count/source comparison equation. AD02 is derived
from the constructed full-building compactifications. DS01--DS09 remain proved
in their stated conditional senses. Source-independent native bijectivity,
generation, local nonvanishing and the unrestricted special square are absent. -/
@[expose] def AdaptationObligations : Prop :=
  (∀ hc : ConstructionExistence, FinalOrdinaryAdaptation hc.1) ∧
  ∀ (hc : ConstructionExistence) (ha : FinalOrdinaryAdaptation hc.1) (i : ClassesInput),
    FinalLowerAdaptationAt (compactifiedConstruction_of_finalGeometry hc.1 ha) i
      (hc.2.2 hc.1 ha i)

/-- CE01--CE09/AD01--AD11: the three separate classes supply the exact M9d
lower acceptance. This is a wiring lemma; all hypotheses remain explicitly open. -/
theorem lowerCountedMapAcceptances_of_classes (hlit : CitedAssertions)
    (hc : ConstructionExistence) (ha : AdaptationObligations) :
    LowerCountedMapAcceptances (compactifiedConstruction_of_finalGeometry hc.1 (ha.1 hc)) :=
  fun i ↦ fixedCountedAcceptances_of_finalSelected
    (compactifiedConstruction_of_finalGeometry hc.1 (ha.1 hc)) i
    (hc.2.2 hc.1 (ha.1 hc) i) (hlit.2.2.2 hc (ha.1 hc) i) (ha.2 hc (ha.1 hc) i)

/-- CE01--CE09/AD01--AD11: all counted-acceptance construction data are assembled
from the cited assertions, construction existence and explicit adaptations. -/
theorem countedAcceptanceConstruction_of_classes (hlit : CitedAssertions)
    (hc : ConstructionExistence) (ha : AdaptationObligations) : CountedAcceptanceConstruction :=
  countedAcceptanceConstruction_of_compactified
    (compactifiedConstruction_of_finalGeometry hc.1 (ha.1 hc))
    (lowerCountedMapAcceptances_of_classes hlit hc ha)

/-- FINAL CONDITIONAL THEOREM, M9e: cited assertions + specified construction
existence + the listed adaptation equations imply the unchanged Jain target.
None of the three open premise classes is claimed to have been discharged. -/
theorem jainFirstConjecture_of_paperFaithful :
    CitedAssertions → ConstructionExistence → AdaptationObligations →
      JainFirstConjecture.{u, v} := by
  intro hlit hc ha
  exact jainFirstConjecture_of_compactified
    (compactifiedConstruction_of_finalGeometry hc.1 (ha.1 hc))
    (lowerCountedMapAcceptances_of_classes hlit hc ha)

/-- DS04/DS08: the final ordinary construction has a nonempty actual own-count
domain, independently of every literature assertion and every lower marked/pearl
adaptation. The only adaptations used are the separately listed ordinary AD01 clauses. -/
theorem finalConstructedOwnFunctorDomain_nonempty (hc : ConstructionExistence)
    (ha : FinalOrdinaryAdaptation hc.1) :
    ∃ (i : ClassesInput)
      (D : FloerGeometry (form := sphereProductForm (Dart i.Edge))
        (V2.decoratedLabels i.graph))
      (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : PositiveRigidFiniteness D)
      (fS : PositiveRigidFiniteness (V2.pullbackGeometry D
        (some : V2.Label → Option V2.Label))),
      AnalyticPremises i.graph D ∧ NativeGluingPremises i.graph i.cubic D ∧
        NativeOwnFunctorExists i.graph i.weight i.vertexLift i.edgeLift D fG fR fS :=
  exists_ordinaryConstructedOwnCountFunctor (compactifiedConstruction_of_finalGeometry hc.1 ha)

end JainFirst.PaperFaithful
