module

public import JainFirst.Unconditional.Final.Native.SmithComparisons
public import JainFirst.PaperFaithful.RootSameCohomology
import all JainFirst.Floer.V4.CountFunctor
import all JainFirst.Floer.V3.CountFunctor
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.PaperFaithful.ClassesNative
import all JainFirst.PaperFaithful.Coefficients
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.GraphCountConstruction

/-! # Smith's comparison at one presentation of the native count functor -/

public noncomputable section

open CategoryTheory TauCeti JainFirst.Floer JainFirst.Floer.V3 JainFirst.PaperFaithful
open scoped Classical

namespace JainFirst.Unconditional.Final.Native

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 2048
set_option quotPrecheck false

set_option allowUnsafeReducibility true in
attribute [local reducible] V2.decoration V2.graphLabels

/-- A presentation carries the actual object identifications and native count equations. -/
structure NativePresentation (i : ClassesInput)
    (D : FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph))
    [fG : ∀ X Y, Fintype (D.Generators X Y)] (fR : PositiveRigidFiniteness D)
    (hs : ∀ X : V2.Label, MixedScalarSquare D fR
      (completedWeight i.graph i.weight i.vertexLift i.edgeLift) none (some X) (completedPotential i.weight))
    (C : AInfinityCategory (FloerCountData.cochainQuiver (R := K)
      (V2.pullbackGeometry D (some : V2.Label → Option V2.Label)).degree)) where
  F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := K) (w := completedPotential i.weight)).toAInfinity
  objects : ∀ X, F.obj X = ownMixedObjects D fR (completedWeight i.graph i.weight i.vertexLift i.edgeLift)
    none some (completedPotential i.weight) hs X
  counts : V4.OwnCountFunctor (k := K) D fR (completedWeight i.graph i.weight i.vertexLift i.edgeLift)
    none some (completedPotential i.weight) hs C F objects

variable (i : ClassesInput)
    (D : FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph))
    [fG : ∀ X Y, Fintype (D.Generators X Y)] (fR : PositiveRigidFiniteness D)
    (hs : ∀ X : V2.Label, MixedScalarSquare D fR
      (completedWeight i.graph i.weight i.vertexLift i.edgeLift) none (some X) (completedPotential i.weight))
    (C : AInfinityCategory (FloerCountData.cochainQuiver (R := K)
      (V2.pullbackGeometry D (some : V2.Label → Option V2.Label)).degree))
local notation "G" => i.graph
local notation "q" => i.weight
local notation "βV" => i.vertexLift
local notation "βE" => i.edgeLift
local notation "W" => completedPotential q
local notation "χR" => completedWeight G q βV βE
local notation "MF" => MatrixFactorization.dgCategoryOver (K := K) (w := W)

/-- Torus bijectivity transfers between presentations with the same native counts. -/
theorem NativePresentation.torusBijective (p other : NativePresentation i D fR hs C)
    (hp : Function.Bijective (p.F.cohomologyMap .torus .torus)) :
    Function.Bijective (other.F.cohomologyMap .torus .torus) :=
  (ownCountFunctor_cohomologyMap_bijective_iff D fR χR none some W hs C
    p.F other.F p.objects other.objects p.counts.1 other.counts.1 .torus .torus).mp hp

variable (p : NativePresentation i D fR hs C) (pole : Dart i.Edge → UnitSphere)
  {Qhat : Type} [AddCommGroup Qhat] [Module K Qhat]
  (completed : (CO.QuantumCell (Dart i.Edge) →₀ K) →ₗ[K] Qhat)

/-- The marked, annular, unit and special pearl comparisons are constructed once
on the selected count functor and completed incidence map. -/
@[expose] def SingleSmithComparison : Prop :=
  let source := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
  letI : ∀ X Y : V2.Label, Fintype (source.Generators X Y) := fun X Y => fG (some X) (some Y)
  let target := MatrixFactorization.dgCategoryOver (K := K) (w := completedPotential i.weight)
  let incidence := CO.quantumIncidence pole
  let square := CO2.countedHochschildSquare source .torus C
  let n := Fintype.card (Dart i.Edge)
  ∃ (d : FinalComparisonData (R := EquatorJacobian.Completion (criticalRoots i.weight))
        source C .torus target p.F square n completed)
    (hc : FinalComparisonConstructed source incidence C .torus target p.F completed square n d W 0),
    FinalSmithCAssertion source C .torus target p.F completed square n d ∧
    FinalSpecialAssertion source incidence C .torus target p.F completed square n d W 0 hc ∧
    FinalComparisonAdaptation source incidence ∅ (CO.sourceCharacter i.graph i.weight i.vertexLift i.edgeLift)
      C .torus target p.F completed square n d W 0 hc (finalIncidencePairing K (Dart i.Edge))

theorem SingleSmithComparison.acceptance (h : SingleSmithComparison i D fR hs C p pole completed) :
    let source := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
    letI : ∀ X Y : V2.Label, Fintype (source.Generators X Y) := fun X Y => fG (some X) (some Y)
    CountedComparisonAcceptance source (CO.quantumIncidence pole) ∅
      (CO.sourceCharacter i.graph i.weight i.vertexLift i.edgeLift) C .torus (MF) p.F completed := by
  intro source
  let : ∀ X Y : V2.Label, Fintype (source.Generators X Y) := fun X Y => fG (some X) (some Y)
  obtain ⟨d, hc, hC, hspecial, hadapt⟩ := h
  exact countedComparisonAcceptance_of_final source (CO.quantumIncidence pole) ∅ _ C .torus (MF) p.F completed
    (CO2.countedHochschildSquare source .torus C) (Fintype.card (Dart i.Edge)) d W 0 hc
    (finalIncidencePairing K (Dart i.Edge)) ⟨hC, hspecial⟩ hadapt

end JainFirst.Unconditional.Final.Native
