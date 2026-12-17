module

public import JainFirst.PaperFaithful.CO.Counted
public import JainFirst.PaperFaithful.Coefficients
public import JainFirst.Floer.V3.CurvedInsertions
public import JainFirst.Floer.V4.Cards.Algebra3RootWiring
import all JainFirst.PaperFaithful.CO.Counted
import all JainFirst.PaperFaithful.Coefficients
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# The actual graph CO maps, with no independent coefficients

CE07 (construction-existence) supplies the marked choices and finite incidence fibres
on the two literal pullbacks of `D`. AD08 (adaptation) supplies their parity and marked
boundary equations. The maps below are then DEFINITIONS by native counts. In particular
the source CO uses `sourceWeight`, and the universal torus uses the literal pullback of
`completedWeight`. Neither weight, nor any cohomology map, is a free argument.

The incidence generators are the product Morse cells of the sphere product: a subset
of factors constrains exactly those coordinates to the specified pole. They form a free
cochain model, not a definition of geometric quantum cohomology. Identifying the latter
and its point classes with this model is the remaining AD08 quantum-presentation input.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3
open scoped BigOperators

namespace JainFirst.PaperFaithful.CO

set_option backward.isDefEq.respectTransparency false

/-- CE07, construction-existence: product Morse generators, indexed by selected factors. -/
abbrev QuantumCell (ι : Type) := Finset ι

/-- AD08, adaptation: the actual product incidence cycle dual to a quantum Morse generator. -/
def quantumIncidence {ι : Type} (pole : ι → UnitSphere) (a : QuantumCell ι) :
    Set (ι → UnitSphere) := {x | ∀ i ∈ a, x i = pole i}

/-- AD08, adaptation: the empty cell imposes no incidence constraint. -/
theorem quantumIncidence_empty {ι : Type} (pole : ι → UnitSphere) :
    quantumIncidence pole ∅ = Set.univ := by
  ext x
  simp [quantumIncidence]

variable {V E : Type} [Fintype E] (G : Graph V E) (q : Dart E → Kˣ)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
  (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
  [∀ X Y, Fintype (D.Generators X Y)]

/-- CE01, construction-existence: the source is the literal prescribed pullback of `D`. -/
abbrev sourceGeometry := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)

/-- CE01, construction-existence: the universal torus is the OTHER literal pullback of `D`. -/
abbrev universalGeometry :=
  V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label))

local instance sourceGenerators (X Y : V2.Label) :
    Fintype ((sourceGeometry G D).Generators X Y) :=
  inferInstanceAs (Fintype (D.Generators (some X) (some Y)))

local instance universalGenerators (X Y : Unit) :
    Fintype ((universalGeometry G D).Generators X Y) :=
  inferInstanceAs (Fintype (D.Generators none none))

/-- AD08, adaptation: transport of the fixed source character along the proved equality
of source supports; this retains every open-end coefficient normalization. -/
abbrev sourceCharacter := V4.pinnedSourceWeight G q βV βE (criticalLift G q)

/-- AD08, adaptation: the transported character is literally the original character on
its transported class, not another choice of brane weights. -/
theorem sourceCharacter_apply
    (B : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G ∘ some)) :
    sourceCharacter G q βV βE B = sourceWeight G q βV βE
      (cast (congrArg (fun L ↦ ↥(PolygonClass (TopCat.of (Dart E → UnitSphere)) L))
        (V4.decoratedLabels_some G)) B) :=
  V4.pinnedSourceWeight_apply G q βV βE (criticalLift G q) B

variable (fS : PositiveRigidFiniteness (sourceGeometry G D))
  (hS : V3.CountParity (sourceGeometry G D) fS)
  (hbS : WeightedBoundary (sourceGeometry G D) fS (sourceCharacter G q βV βE))

/-- CE01, construction-existence: the actual source category of `ResidualGraphPremises`. -/
abbrev sourceCategory :=
  monotoneCategory (sourceGeometry G D) fS (sourceCharacter G q βV βE) hS hbS

variable (pole : Dart E → UnitSphere) (P : DiscChoices (sourceGeometry G D))
  (fCO : IncidenceFinite (sourceGeometry G D) P (quantumIncidence pole))
  (hCOpar : CO.CountParity (sourceGeometry G D) P (quantumIncidence pole) fCO
    (sourceCharacter G q βV βE))
  (hCObdy : ClosedOpenBoundary (sourceGeometry G D) P (quantumIncidence pole) fCO
    (sourceCharacter G q βV βE) (sourceCategory G q βV βE D fS hS hbS) .torus)

/-- CE07, construction-existence: restricted CO at the CRITICAL source torus, counted on
the source pullback of `D`, using the originally fixed source character. -/
abbrev graphClosedOpen :=
  closedOpen (sourceGeometry G D) P (quantumIncidence pole) fCO (sourceCharacter G q βV βE)
    hCOpar (sourceCategory G q βV βE D fS hS hbS) .torus hCObdy

/-- CE07, construction-existence: length-zero CO for each source object uses the same
marked perturbations, quantum incidence generators, and source character. -/
abbrev graphClosedOpenZero (X : V2.Label)
    (hb : ClosedOpenBoundary (sourceGeometry G D) P (quantumIncidence pole) fCO
      (sourceCharacter G q βV βE) (sourceCategory G q βV βE D fS hS hbS) X) :=
  closedOpenZero (sourceGeometry G D) P (quantumIncidence pole) fCO
    (sourceCharacter G q βV βE) hCOpar (sourceCategory G q βV βE D fS hS hbS) X hb

/-- AD08, adaptation: the universal torus uses the same completed character on the literal
universal pullback. Its open-end normalization is inherited, not chosen a second time. -/
abbrev universalWeight := (completedWeight G q βV βE).comp
  (pullbackClassMap (L := V2.decoratedLabels G)
    (fun _ : Unit ↦ (none : Option V2.Label)))

variable (fT : PositiveRigidFiniteness (universalGeometry G D))
  (hT : V3.CountParity (universalGeometry G D) fT)
  (hbT : RingWeightedBoundary (universalGeometry G D) fT (universalWeight G q βV βE))

/-- CE01, construction-existence: the actual completed universal-torus count category. -/
abbrev universalCategory :=
  ringMonotoneCategory (universalGeometry G D) fT (universalWeight G q βV βE) hT hbT

variable (PT : DiscChoices (universalGeometry G D))
  (fCOT : IncidenceFinite (universalGeometry G D) PT (quantumIncidence pole))
  (hCOTpar : CO.CountParity (universalGeometry G D) PT (quantumIncidence pole) fCOT
    (universalWeight G q βV βE))
  (hCOTbdy : ClosedOpenBoundary (universalGeometry G D) PT (quantumIncidence pole) fCOT
    (universalWeight G q βV βE) (universalCategory G q βV βE D fT hT hbT) ())

/-- CE07, construction-existence: the actual completed length-zero count over the
completed coefficient ring. This map is constructed, not supplied as an abstract arrow. -/
abbrev universalClosedOpenZero :=
  closedOpenZero (universalGeometry G D) PT (quantumIncidence pole) fCOT
    (universalWeight G q βV βE) hCOTpar (universalCategory G q βV βE D fT hT hbT) () hCOTbdy

/-- CE07, construction-existence: the ground-field action on the completed count module. -/
local instance graphMapsGroundModule
    (N : ModuleCat (EquatorJacobian.Completion (criticalRoots q))) : Module K N :=
  Module.compHom N (algebraMap K (EquatorJacobian.Completion (criticalRoots q)))

/-- CE07, construction-existence: ground scalars agree with the completed ring action. -/
local instance graphMapsGroundTower (N : ModuleCat (EquatorJacobian.Completion (criticalRoots q))) :
    IsScalarTower K (EquatorJacobian.Completion (criticalRoots q)) N :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- CE07, construction-existence: the ACTUAL completed CO-zero has source over `K`.
The ground quantum source is not tensored with the completion. Each basis image is
the universal marked count above, followed only by restriction of scalars. -/
def completedGraphCOZero :
    (QuantumCell (Dart E) →₀ K) →ₗ[K]
      (universalCategory G q βV βE D fT hT hbT).HomCohomology () () :=
  Finsupp.linearCombination K fun a ↦
    universalClosedOpenZero G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy
      (Finsupp.single a 1)

end JainFirst.PaperFaithful.CO
