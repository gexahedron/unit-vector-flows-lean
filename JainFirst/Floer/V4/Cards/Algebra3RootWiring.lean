module

public import JainFirst.Floer.V4.Cards.Algebra3SourceFunctor
import all JainFirst.Floer.V4.Cards.Algebra3SourceFunctor
import all JainFirst.Floer.V3.Weights
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.Cards.ClassInvariant2Map

/-!
# The V4.1 own-count functor card

Pinned source weights discharge the literal source coefficient identification. The
explicit transport below only rewrites the boundary-label family of the same source
character; it does not make another choice of polygon evaluation or end normalization.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped BigOperators ContDiff Manifold Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V4

private def transportCharacter {X : TopCat.{0}} {P : Type} {A B : P → Set X}
    (h : A = B) {k : Type} [CommRing k] (w : PolygonClass X B →+ Additive kˣ) :
    PolygonClass X A →+ Additive kˣ := h.symm ▸ w

private theorem transportCharacter_apply {X : TopCat.{0}} {P : Type} {A B : P → Set X}
    (h : A = B) {k : Type} [CommRing k] (w : PolygonClass X B →+ Additive kˣ)
    (x : PolygonClass X A) :
    transportCharacter h w x = w (cast (congrArg (fun L ↦ ↥(PolygonClass X L)) h) x) := by
  subst B
  rfl

private theorem map_transport {X : TopCat.{0}} {P O : Type} (L : O → Set X) (j : P → O)
    {A B : P → Set X} (h : A = B)
    (ha : ∀ i, Set.MapsTo (𝟙 X) (A i) (L (j i)))
    (hb : ∀ i, Set.MapsTo (𝟙 X) (B i) (L (j i))) (x : PolygonClass X A) :
    PolygonClass.map B L (𝟙 X) j hb
        (cast (congrArg (fun L ↦ ↥(PolygonClass X L)) h) x) =
      PolygonClass.map A L (𝟙 X) j ha x := by
  subst B
  rfl

/-- The source supports of the decorated geometry are the original three supports. -/
theorem decoratedLabels_some {V E : Type} [Fintype E] (G : Graph V E) :
    V2.decoratedLabels G ∘ (some : V2.Label → Option V2.Label) = V2.graphLabels G := by
  funext X
  simp only [Function.comp_apply, V2.decoratedLabels, V2.decoration]

/-- The root's prescribed source character, transported along the equality of label families.
The original evaluation and all its open-end normalizations are retained. -/
def pinnedSourceWeight {V E : Type} [Fintype E] (G : Graph V E) (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (βT : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (cliffordTorus (Dart E))) (twistingClass q)) :
    PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G ∘ some) →+
      Additive Kˣ :=
  transportCharacter (decoratedLabels_some G)
    (PolygonClass.evaluate (X := TopCat.of (Dart E → UnitSphere)) (V2.graphLabels G)
      (V2.sourceLifts G q βV βE βT)).toAddMonoidHom

variable {V E : Type} [Fintype E] (G : Graph V E) (q : Dart E → Kˣ)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
  (βT : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
    (cliffordTorus (Dart E))) (twistingClass q))
  (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
  [∀ X Y, Fintype (D.Generators X Y)] (fR : V3.PositiveRigidFiniteness D)
  (fSource : V3.PositiveRigidFiniteness (V2.pullbackGeometry D
    (some : V2.Label → Option V2.Label)))
  (roots : Dart E → Kˣ)
  (wBase : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
    Additive Kˣ)
  (ν : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
    (Dart E → ℤ))
  (wR : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
    Additive (EquatorJacobian.Completion roots)ˣ)

/-- The transported source weight is exactly the original evaluation on the same class. -/
theorem pinnedSourceWeight_apply
    (B : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G ∘ some)) :
    pinnedSourceWeight G q βV βE βT B =
      PolygonClass.evaluate (X := TopCat.of (Dart E → UnitSphere)) (V2.graphLabels G)
        (V2.sourceLifts G q βV βE βT)
        (cast (congrArg (fun L ↦ ↥(PolygonClass (TopCat.of (Dart E → UnitSphere)) L))
          (decoratedLabels_some G)) B) :=
  transportCharacter_apply (decoratedLabels_some G) _ B

/-- Pinned weights agree with the prescribed character on every literal pullback class. -/
theorem pinnedWeights_source_restriction
    (hpinned : V3.PinnedWeights G q roots βV βE βT wBase ν wR)
    (B : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G ∘ some)) :
    Additive.toMul (wR (V3.pullbackClassMap some B)) =
      Units.map (algebraMap K (EquatorJacobian.Completion roots)).toMonoidHom
        (Additive.toMul (pinnedSourceWeight G q βV βE βT B)) := by
  have hm := map_transport (X := TopCat.of (Dart E → UnitSphere))
    (V2.decoratedLabels G) some (decoratedLabels_some G)
    (fun _ _ h ↦ h) (fun i p h ↦ by
      change p ∈ (V2.decoratedLabels G ∘ some) i
      rw [decoratedLabels_some G]
      exact h) B
  change V3.sourceClassMap G
    (cast (congrArg (fun L ↦ ↥(PolygonClass (TopCat.of (Dart E → UnitSphere)) L))
      (decoratedLabels_some G)) B) = V3.pullbackClassMap some B at hm
  rw [← hm, hpinned.1]
  congr 2

/-- The root source retains the original finite chord types and their instances. -/
local instance sourceChordFintype (X Y : V2.Label) :
    Fintype ((V2.pullbackGeometry D some).Generators X Y) := inferInstanceAs
      (Fintype (D.Generators (some X) (some Y)))

/-- Discharge the V4.1 own-count card from pinned weights and honest mixed equations.
Parity, scalar squares, and positive mixed Stasheff remain the analytic inputs. -/
theorem exists_ownCountFunctor_of_pinnedWeights
    (hpinned : V3.PinnedWeights G q roots βV βE βT wBase ν wR)
    (hdegree : V3.CountParity (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label)) fSource)
    (hboundary : V3.WeightedBoundary (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label)) fSource (pinnedSourceWeight G q βV βE βT))
    (potential : EquatorJacobian.Completion roots)
    (hsquare : ∀ X : V2.Label, V3.MixedScalarSquare D fR wR none (some X) potential)
    (hparity : V3.CountParity D fR)
    (hpositive : MixedPositiveStasheff D fR wR none some) :
    let C := V3.monotoneCategory (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label)) fSource (pinnedSourceWeight G q βV βE βT)
      hdegree hboundary
    ∃ (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := K)
        (w := potential)).toAInfinity)
      (hobj : ∀ X, F.obj X = V3.ownMixedObjects D fR wR none some potential hsquare X),
      OwnCountFunctor D fR wR none some potential hsquare C F hobj :=
  AlgebraFunctor.exists_ownCountFunctor_of_pullback D fR wR some fSource _
    hdegree hboundary
    (pinnedWeights_source_restriction G q βV βE βT roots wBase ν wR hpinned)
    none potential hsquare hparity hpositive

private theorem ownCountFunctor_root
    (hpinned : V3.PinnedWeights G q roots βV βE βT wBase ν wR)
    (hdegree : V3.CountParity (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label)) fSource)
    (hboundary : V3.WeightedBoundary (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label)) fSource
      (PolygonClass.evaluate (X := TopCat.of (Dart E → UnitSphere)) (V2.graphLabels G)
        (V2.sourceLifts G q βV βE βT)).toAddMonoidHom)
    (potential : EquatorJacobian.Completion roots)
    (hsquare : ∀ X : V2.Label, V3.MixedScalarSquare D fR wR none (some X) potential)
    (hparity : V3.CountParity D fR)
    (hpositive : MixedPositiveStasheff D fR wR none some) :
    let C := V3.monotoneCategory (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label)) fSource
      (PolygonClass.evaluate (X := TopCat.of (Dart E → UnitSphere)) (V2.graphLabels G)
        (V2.sourceLifts G q βV βE βT)).toAddMonoidHom hdegree hboundary
    ∃ (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := K)
        (w := potential)).toAInfinity)
      (hobj : ∀ X, F.obj X = V3.ownMixedObjects D fR wR none some potential hsquare X),
      OwnCountFunctor D fR wR none some potential hsquare C F hobj := by
  exact exists_ownCountFunctor_of_pinnedWeights G q βV βE βT D fR fSource roots wBase ν wR
    hpinned hdegree hboundary potential hsquare hparity hpositive

/-- The exact V4.1 source character and source category satisfy the own-count functor card.
This exports the statement with the root's original, untransported evaluation expression. -/
alias exists_ownCountFunctor_of_rootWeights := ownCountFunctor_root

end JainFirst.Floer.V4
