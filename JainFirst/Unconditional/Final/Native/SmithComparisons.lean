module

public import JainFirst.PaperFaithful.FinalComparison
public import JainFirst.PaperFaithful.ClassesDomains
public import JainFirst.Floer.V4.GraphCountConstruction
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.PaperFaithful.ClassesNative
import all JainFirst.PaperFaithful.Coefficients
import all JainFirst.Floer.V3.MixedCounts
import all JainFirst.Floer.V3.CountFunctor
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.GraphCountConstruction

/-! # The fixed Smith comparisons shared by the two manuscript versions

Choose Smith's source and special pearl data before quantifying over presentations
of the own-count functor. Both comparisons refer to the displayed completed map.
-/

public noncomputable section
open CategoryTheory TauCeti JainFirst.Floer JainFirst.Floer.V3 JainFirst.PaperFaithful
open scoped Classical

namespace JainFirst.Unconditional.Final.Native

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option quotPrecheck false

set_option allowUnsafeReducibility true in
attribute [local reducible] V2.decoration V2.graphLabels

/-- Marked, annular, unit and special-source data for the actual own-count functor. -/
@[expose] def FixedSmithComparisons (i : ClassesInput)
    (D : FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph))
    [fG : ∀ X Y, Fintype (D.Generators X Y)] (fR : PositiveRigidFiniteness D)
    (hsquare : ∀ X : V2.Label, MixedScalarSquare D fR
      (completedWeight i.graph i.weight i.vertexLift i.edgeLift) none (some X) (completedPotential i.weight))
    (C : AInfinityCategory (FloerCountData.cochainQuiver (R := K)
      (V2.pullbackGeometry D (some : V2.Label → Option V2.Label)).degree))
    (pole : Dart i.Edge → UnitSphere) {Qhat : Type} [AddCommGroup Qhat] [Module K Qhat]
    (completed : (CO.QuantumCell (Dart i.Edge) →₀ K) →ₗ[K] Qhat) : Prop :=
  let source := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
  letI : ∀ X Y : V2.Label, Fintype (source.Generators X Y) := fun X Y => fG (some X) (some Y)
  let potential := completedPotential i.weight
  let weight := completedWeight i.graph i.weight i.vertexLift i.edgeLift
  let target := MatrixFactorization.dgCategoryOver (K := K) (w := potential)
  let quiver := (MatrixFactorization.dgQuiver potential).restrictScalars (K := K)
  let mixed := ownMixedObjects D fR weight none some potential hsquare
  let n := Fintype.card (Dart i.Edge)
  let square := CO2.countedHochschildSquare source .torus C
  let incidence := CO.quantumIncidence pole
  ∃ (smith : FinalSmithSourceData K)
    (special : SpecialPearlData K (EquatorJacobian.Completion (criticalRoots i.weight)) n
      (source.Generators .torus .torus →₀ K) (quiver.hom (mixed .torus) (mixed .torus))),
    ∀ (F : C.ParityFunctor target.toAInfinity) (hobj : ∀ X, F.obj X = mixed X),
      V4.OwnCountFunctor (k := K) D fR weight none some potential hsquare C F hobj →
      ∃ d : FinalComparisonData (R := EquatorJacobian.Completion (criticalRoots i.weight))
          source C .torus target F square n completed,
        d.source = smith ∧ d.special = castSpecialPearlTarget quiver (hobj .torus).symm special ∧
        ∃ hc : FinalComparisonConstructed source incidence C .torus target F completed square n d potential 0,
          FinalSmithCAssertion source C .torus target F completed square n d ∧
          FinalSpecialAssertion source incidence C .torus target F completed square n d potential 0 hc ∧
          FinalComparisonAdaptation source incidence ∅ (CO.sourceCharacter i.graph i.weight i.vertexLift i.edgeLift)
            C .torus target F completed square n d potential 0 hc (finalIncidencePairing K (Dart i.Edge))

/-- Apply Smith's two source assertions and the comparison equations on these data. -/
theorem countedAcceptance_of_fixedSmithComparisons (i : ClassesInput)
    (D : FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph))
    [fG : ∀ X Y, Fintype (D.Generators X Y)] (fR : PositiveRigidFiniteness D)
    (hsquare : ∀ X : V2.Label, MixedScalarSquare D fR
      (completedWeight i.graph i.weight i.vertexLift i.edgeLift) none (some X) (completedPotential i.weight))
    (C : AInfinityCategory (FloerCountData.cochainQuiver (R := K)
      (V2.pullbackGeometry D (some : V2.Label → Option V2.Label)).degree))
    (pole : Dart i.Edge → UnitSphere) {Qhat : Type} [AddCommGroup Qhat] [Module K Qhat]
    (completed : (CO.QuantumCell (Dart i.Edge) →₀ K) →ₗ[K] Qhat)
    (h : FixedSmithComparisons i D fR hsquare C pole completed) :
    let source := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
    letI : ∀ X Y : V2.Label, Fintype (source.Generators X Y) := fun X Y => fG (some X) (some Y)
    let potential := completedPotential i.weight
    let weight := completedWeight i.graph i.weight i.vertexLift i.edgeLift
    let target := MatrixFactorization.dgCategoryOver (K := K) (w := potential)
    let mixed := ownMixedObjects D fR weight none some potential hsquare
    ∀ (F : C.ParityFunctor target.toAInfinity) (hobj : ∀ X, F.obj X = mixed X),
      V4.OwnCountFunctor (k := K) D fR weight none some potential hsquare C F hobj →
      CountedComparisonAcceptance source (CO.quantumIncidence pole) ∅
        (CO.sourceCharacter i.graph i.weight i.vertexLift i.edgeLift) C .torus target F completed := by
  intro source potential _ target _ F hobj hcounts
  let : ∀ X Y : V2.Label, Fintype (source.Generators X Y) := fun X Y => fG (some X) (some Y)
  obtain ⟨_, _, hF⟩ := h
  obtain ⟨d, _, _, hc, hsmith, hspecial, hadapt⟩ := hF F hobj hcounts
  exact countedComparisonAcceptance_of_final source (CO.quantumIncidence pole) ∅ _ C .torus target F
    completed (CO2.countedHochschildSquare source .torus C) (Fintype.card (Dart i.Edge)) d potential 0 hc
    (finalIncidencePairing K (Dart i.Edge)) ⟨hsmith, hspecial⟩ hadapt

end JainFirst.Unconditional.Final.Native
