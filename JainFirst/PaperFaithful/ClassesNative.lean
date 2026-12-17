module

public import JainFirst.PaperFaithful.ClassesGeometry
public import JainFirst.PaperFaithful.ClassesDomains
import all JainFirst.PaperFaithful.ClassesCounts
import all JainFirst.PaperFaithful.ClassesGeometry
import all JainFirst.PaperFaithful.ReducedConstruction
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# Deriving the residual count identities from actual geometric premises

CE02/CE03/CE04/CE06 and AD02. The conclusion is only the count-identity part of
`ResidualGraphPremises`. Generation, torus-map comparison, units and pearl/PSS models
are not assumptions of this theorem and are not conclusions of this theorem.

The compactification hypotheses concern the same `D` and its two literal pullbacks.
The coefficient characters, integer Maslov functions and endpoint potentials are fixed.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3
open scoped BigOperators ContDiff Manifold

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option allowUnsafeReducibility true

attribute [local reducible] V2.decoration V2.graphLabels

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hc : G.Cubic)
  (q : Dart E → Kˣ)
  (hq : ∀ v : V, letI := Fintype.ofFinite (G.Incident v)
    ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))

/-- DS02, adaptation, discharged: source Maslov functions on the literal pullback's
supports. This changes the support expression and retains the same integer function. -/
@[expose] def pullbackSourceMaslov :
    ∀ X : V2.Label, DiscClass ((V2.decoratedLabels G ∘ some) X) → ℤ := by
  rw [V4.decoratedLabels_some G]
  exact sourceMaslov G hc

/-- DS01, adaptation, discharged: the original support of a point of the source pullback. -/
@[expose] def sourcePointOriginal (X : V2.Label)
    (p : (V2.decoratedLabels G ∘ some) X) : V2.graphLabels G X :=
  V4.transportDiscPoint (sourceSupport G X).symm p

/-- CE05/CE06, construction-existence: bubble-inclusive compactifications on all three
actual geometries. Exhaustive native Gromov realization of these topologies stays open. -/
def NativeGluingPremises
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G)) : Prop :=
  V2.BubbleInclusiveGluing D (fun _ ↦ V4.potentialProductStructure (Dart E))
      (decoratedMaslov G hc) ∧
    V2.BubbleInclusiveGluing (V2.pullbackGeometry D (some : V2.Label → Option V2.Label))
      (fun _ ↦ V4.potentialProductStructure (Dart E)) (pullbackSourceMaslov G hc) ∧
    V2.BubbleInclusiveGluing (V2.pullbackGeometry D
      (fun _ : Unit ↦ (none : Option V2.Label)))
      (fun _ ↦ V4.potentialProductStructure (Dart E))
      (fun _ ↦ decoratedMaslov G hc none)

/-- AD02, adaptation, a derived conclusion: precisely the parity, positive boundary and
mixed equations used by the root. No CO or pearl endpoint has been added. -/
def NativeCountConclusions
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : PositiveRigidFiniteness D)
    (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label)))
    (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
      (fun _ : Unit ↦ (none : Option V2.Label)))) : Prop :=
  letI := fG
  let S := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
  letI : ∀ X Y, Fintype (S.Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let T := V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label))
  letI : ∀ X Y, Fintype (T.Generators X Y) := fun _ _ ↦ fG none none
  CountParity D fR ∧
    ∃ (_hdegree : CountParity S fSource)
      (_hboundary : WeightedBoundary S fSource (sourceWeight G q βV βE))
      (_hTdegree : CountParity T fTorus)
      (_hTboundary : RingWeightedBoundary T fTorus
        ((completedWeight G q βV βE).comp
          (pullbackClassMap (L := V2.decoratedLabels G)
            (fun _ : Unit ↦ (none : Option V2.Label))))),
      (∀ X : V2.Label, MixedScalarSquare D fR (completedWeight G q βV βE)
        none (some X) (completedPotential q)) ∧
      V4.MixedPositiveStasheff D fR (completedWeight G q βV βE) none some

include hq in
/-- CE02/CE03/CE04/CE06/AD02, construction-existence/adaptation: regular index data,
actual bubble-inclusive gluing and the proved disc-potential computations imply every
residual count identity on `D` and its two literal pullbacks. -/
theorem nativeCountConclusions_of_gluing
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : PositiveRigidFiniteness D)
    (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label)))
    (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
      (fun _ : Unit ↦ (none : Option V2.Label))))
    (hA : AnalyticPremises G D) (hglue : NativeGluingPremises G hc D) :
    NativeCountConclusions G q βV βE D fG fR fSource fTorus := by
  let := fG
  let S := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
  let T := V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label))
  let : ∀ X Y, Fintype (S.Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let : ∀ X Y, Fintype (T.Generators X Y) := fun _ _ ↦ fG none none
  obtain ⟨A, AS, AT, _, _, hreg, hindex, _, hregS, hindexS, _, hregT,
    hindexT, _, _, _, hJU, _⟩ := hA
  obtain ⟨hgD, hgS, hgT⟩ := hglue
  let hpar := countParity_of_regular_index D fR A hreg hindex
  let hparS := countParity_of_regular_index S fSource AS hregS hindexS
  let hparT := countParity_of_regular_index T fTorus AT hregT hindexT
  let : ∀ X (p : V2.decoratedLabels G X),
      Finite (MaslovTwoEvaluationFiber (V4.potentialProductStructure (Dart E))
        (decoratedMaslov G hc X) p) := decoratedDiscFinite G hc
  let : ∀ X (p : (V2.decoratedLabels G ∘ some) X),
      Finite (MaslovTwoEvaluationFiber (V4.potentialProductStructure (Dart E))
        (pullbackSourceMaslov G hc X) p) := by
    intro X p
    convert sourceDiscFinite G hc X (sourcePointOriginal G X p) using 1; rfl
  let : ∀ _X : Unit, ∀ p : V2.decoratedLabels G none,
      Finite (MaslovTwoEvaluationFiber (V4.potentialProductStructure (Dart E))
        (decoratedMaslov G hc none) p) := fun _ p ↦ decoratedDiscFinite G hc none p
  have hSp (X : V2.Label) (p : (V2.decoratedLabels G ∘ some) X) :
      ringEndpointPotential (fun _ ↦ V4.potentialProductStructure (Dart E))
        (pullbackSourceMaslov G hc) (sourceWeight G q βV βE) X p = 0 := by
    convert sourceEndpointPotential_zero G hc q hq βV βE X
      (sourcePointOriginal G X p) using 1; rfl
  have hbS : WeightedBoundary S fSource (sourceWeight G q βV βE) :=
    ringWeightedBoundary_of_gluing S fSource
      (fun _ ↦ V4.potentialProductStructure (Dart E)) (pullbackSourceMaslov G hc)
      (sourceWeight G q βV βE) hgS (fun X Y z ↦
        (hSp X ⟨z.val chordStart, z.property.1⟩).trans
          (hSp Y ⟨z.val chordFinish, z.property.2.1⟩).symm)
  let wT := (completedWeight G q βV βE).comp
    (pullbackClassMap (L := V2.decoratedLabels G)
      (fun _ : Unit ↦ (none : Option V2.Label)))
  have hTp (X : Unit) (p : V2.decoratedLabels G none) :
      ringEndpointPotential (fun _ : Unit ↦ V4.potentialProductStructure (Dart E))
        (fun _ ↦ decoratedMaslov G hc none) wT X p = completedPotential q := by
    exact (ringEndpointPotential_pullback
      (fun _ : Option V2.Label ↦ V4.potentialProductStructure (Dart E))
      (decoratedMaslov G hc) (completedWeight G q βV βE)
      (fun _ : Unit ↦ (none : Option V2.Label)) X p).trans
        (completedEndpoint_formula G hc q hq βV βE D hJU none p)
  have hbT : RingWeightedBoundary T fTorus wT :=
    ringWeightedBoundary_of_gluing T fTorus
      (fun _ ↦ V4.potentialProductStructure (Dart E))
      (fun _ ↦ decoratedMaslov G hc none) wT hgT (fun X Y z ↦
        (hTp X ⟨z.val chordStart, z.property.1⟩).trans
          (hTp Y ⟨z.val chordFinish, z.property.2.1⟩).symm)
  refine ⟨hpar, hparS, hbS, hparT, hbT, ?_, ?_⟩
  · intro X
    simpa only [decoratedPotential, add_zero] using
      mixedScalarSquare_of_gluing D fR
        (fun _ ↦ V4.potentialProductStructure (Dart E)) (decoratedMaslov G hc)
        (completedWeight G q βV βE) hpar hgD (decoratedPotential q)
        (completedEndpoint_formula G hc q hq βV βE D hJU) none (some X)
  · exact mixedPositiveStasheff_of_gluing D fR
      (fun _ ↦ V4.potentialProductStructure (Dart E)) (decoratedMaslov G hc)
      (completedWeight G q βV βE) none some hgD

/-- CE01--CE06, construction-existence, OPEN: the V4/topological part of existence.
This is not the full audited `ConstructionExistence`. All-index native regularity,
full Gromov realization, unique collars, CE07/CE08 marked maps and CE09 units remain
separate obligations. Count identities are derived rather than existence conjuncts. -/
def NativeConstructionExistence : Prop :=
  ∀ i : ClassesInput,
    ∃ (D : FloerGeometry (form := sphereProductForm (Dart i.Edge))
        (V2.decoratedLabels i.graph))
      (_fG : ∀ X Y, Fintype (D.Generators X Y)) (_fR : PositiveRigidFiniteness D)
      (_fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
        (some : V2.Label → Option V2.Label)))
      (_fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
        (fun _ : Unit ↦ (none : Option V2.Label)))),
      AnalyticPremises i.graph D ∧ NativeGluingPremises i.graph i.cubic D

omit [Fintype V] [Fintype E] in
/-- DS08/CE01--CE06/AD02, adaptation/construction-existence: applying native existence
to the inhabited input domain produces an actual datum and all its count identities.
Thus universal assertions on this constructed count domain cannot be used vacuously. -/
theorem exists_nativeCountConclusions (h : NativeConstructionExistence) :
    ∃ (i : ClassesInput)
      (D : FloerGeometry (form := sphereProductForm (Dart i.Edge))
        (V2.decoratedLabels i.graph))
      (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : PositiveRigidFiniteness D)
      (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
        (some : V2.Label → Option V2.Label)))
      (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
        (fun _ : Unit ↦ (none : Option V2.Label)))),
      AnalyticPremises i.graph D ∧ NativeGluingPremises i.graph i.cubic D ∧
        NativeCountConclusions i.graph i.weight i.vertexLift i.edgeLift
          D fG fR fSource fTorus := by
  obtain ⟨i⟩ := classesInput_nonempty
  obtain ⟨D, fG, fR, fSource, fTorus, hA, hglue⟩ := h i
  exact ⟨i, D, fG, fR, fSource, fTorus, hA, hglue,
    nativeCountConclusions_of_gluing i.graph i.cubic i.weight i.vertexWeights
      i.vertexLift i.edgeLift D fG fR fSource fTorus hA hglue⟩

end JainFirst.PaperFaithful
