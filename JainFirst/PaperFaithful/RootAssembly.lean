module

public import JainFirst.PaperFaithful.RootNative
import all JainFirst.PaperFaithful.RootNative
import all JainFirst.PaperFaithful.ClassesAssembly
import all JainFirst.PaperFaithful.ClassesFunctor

/-!
# Assembly after native full-building compactification

The ordinary construction supplies V4's exact analytic predicates and the repaired
full-building compactification targets. Rigid finiteness and the three gluing
predicates are derived. The remaining lower marked-count and pearl/PSS acceptances
are kept explicit on the selected ordinary witnesses. They contain source realizations
and are not a citations-only package or the requested final three-class split.

In particular `LowerCountedMapAcceptances` is not called `AdaptationObligations`:
its CE07--CE09 construction witnesses and its source/native identifications still
have to be separated. This file proves a stronger ordinary-construction adapter
without disguising that unfinished separation.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

/-- CE01--CE06: select the geometry supplied by the ordinary construction, so later
acceptance concerns this datum rather than every unrelated regular chord model. -/
def compactifiedGeometry (hconstruction : CompactifiedConstructionExistence)
    (i : ClassesInput) :
    FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph) :=
  Classical.choose (hconstruction i)

/-- CE04: finite chord bases supplied for the same selected geometry. This chooses
actual enumeration data, rather than a theorem about all geometries. -/
@[instance_reducible] def compactifiedGenerators
    (hconstruction : CompactifiedConstructionExistence)
    (i : ClassesInput) : ∀ X Y, Fintype ((compactifiedGeometry hconstruction i).Generators X Y) :=
  Classical.choose (Classical.choose_spec (hconstruction i))

/-- CE01--CE06: the selected ordinary witnesses satisfy the two exact accepted
predicates used below. Selecting witnesses adds no analytic theorem to the premises. -/
theorem compactifiedGeometry_accepted (hconstruction : CompactifiedConstructionExistence)
    (i : ClassesInput) :
    AnalyticPremises i.graph (compactifiedGeometry hconstruction i) ∧
      GraphNativeCompactifications i.graph i.cubic (compactifiedGeometry hconstruction i) :=
  Classical.choose_spec (Classical.choose_spec (hconstruction i))

/-- CE07/CE08/CE09/AD03--AD11, OPEN lower-map acceptance on the selected actual datum.
The source theorem applications, native annular/pearl realizations and same-map
comparisons remain explicit work inside this expanded predicate. Its unrestricted
special-square fragment is equivalent to native bijectivity, as `RootObstructions`
proves. It therefore does not satisfy the requested final field discipline and is
not the requested `AdaptationObligations`.
Ordinary construction supplies an actual theta datum, so its used domain is nonempty. -/
def LowerCountedMapAcceptances (hconstruction : CompactifiedConstructionExistence) : Prop :=
  ∀ i : ClassesInput,
    let D := compactifiedGeometry hconstruction i
    let fG := compactifiedGenerators hconstruction i
    let hN := (compactifiedGeometry_accepted hconstruction i).2
    let fR := positiveRigidFiniteness_of_nativeCompactification D _ _ hN.1
    let fS := positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.1
    let fT := positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.2
    FixedCountedAcceptances i.graph i.cubic i.weight i.vertexWeights
      i.vertexLift i.edgeLift D fG fR fS fT

/-- CE04--CE06: construct the exact counted-acceptance root from native full-building
compactification and the lower-map acceptance. All positive finiteness and gluing
arguments are proved, rather than added as conclusions of an existence field. -/
theorem countedAcceptanceConstruction_of_compactified
    (hconstruction : CompactifiedConstructionExistence)
    (hmaps : LowerCountedMapAcceptances hconstruction) : CountedAcceptanceConstruction := by
  intro i
  let D := compactifiedGeometry hconstruction i
  let fG := compactifiedGenerators hconstruction i
  have hA := (compactifiedGeometry_accepted hconstruction i).1
  have hN := (compactifiedGeometry_accepted hconstruction i).2
  let fR := positiveRigidFiniteness_of_nativeCompactification D _ _ hN.1
  let fS := positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.1
  let fT := positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.2
  exact ⟨D, fG, fR, fS, fT, hA,
    nativeGluingPremises_of_graphNativeCompactifications i.graph i.cubic D hN,
    hmaps i⟩

/-- CE01--CE09/AD03--AD11: the unchanged Jain target follows from this explicitly
open native/lower-map construction. This theorem is not the unimplemented
`jainFirstConjecture_of_paperFaithful` three-class theorem. -/
theorem jainFirstConjecture_of_compactified
    (hconstruction : CompactifiedConstructionExistence)
    (hmaps : LowerCountedMapAcceptances hconstruction) : JainFirstConjecture.{u, v} :=
  jainFirstConjecture_of_countedAcceptances
    (countedAcceptanceConstruction_of_compactified hconstruction hmaps)

/-- DS04/DS08/CE04--CE06: the ordinary constructed domain contains an actual datum
and its own-count functor, independently of CO/OC, annular or local-PSS acceptance.
This uses the inhabited theta input and the proved native count and functor assembly. -/
theorem exists_ordinaryConstructedOwnCountFunctor
    (hconstruction : CompactifiedConstructionExistence) :
    ∃ (i : ClassesInput)
      (D : FloerGeometry (form := sphereProductForm (Dart i.Edge))
        (V2.decoratedLabels i.graph))
      (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : PositiveRigidFiniteness D)
      (fS : PositiveRigidFiniteness (V2.pullbackGeometry D
        (some : V2.Label → Option V2.Label))),
      AnalyticPremises i.graph D ∧ NativeGluingPremises i.graph i.cubic D ∧
        NativeOwnFunctorExists i.graph i.weight i.vertexLift i.edgeLift D fG fR fS := by
  obtain ⟨i, D, fG, fR, fS, fT, hA, hg, hcounts⟩ :=
    exists_nativeCountConclusions
      (nativeConstructionExistence_of_compactified hconstruction)
  exact ⟨i, D, fG, fR, fS, hA, hg,
    nativeOwnFunctorExists_of_countConclusions i.graph i.weight i.vertexLift i.edgeLift
      D fG fR fS fT hcounts⟩

end JainFirst.PaperFaithful
