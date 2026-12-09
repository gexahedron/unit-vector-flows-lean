module

public import JainFirst.Floer.V6.Native
public import JainFirst.Floer.V5.Coefficients
import all JainFirst.Floer.V6.Native
import all JainFirst.Floer.V5.Coefficients
import all JainFirst.RelativeEvaluation

import all JainFirst.Floer.V6.Geometry

/-!
# Pinned weights for two different torus supports

The source and probe branes lift the same prescribed ambient background. Winding
is represented on the actual probe side, and the completed character is pinned on
every polygon class. Comparing torus branes uses the actual relative-class transport
between their different supports. Cochain-level transport and its continuation
compatibility are still an OPEN card; cohomological invariance alone does not prove it.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V6

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (g : DoubleTilt E)

/-- The source-class inclusion is the literal inclusion of the three `some` labels. -/
def sourceClassMap :
    PolygonClass (TopCat.of (Dart E → UnitSphere))
      (V5.placedLabels G g.objectPlacement) →+ CountClass (G := G) (g := g) :=
  (PolygonClass.map (X := TopCat.of (Dart E → UnitSphere))
    (Y := TopCat.of (Dart E → UnitSphere)) (V5.placedLabels G g.objectPlacement)
    (labels G g) (𝟙 _) some (fun _ _ h ↦ h)).hom.toAddMonoidHom

/-- The probe and object torus lifts have different relative pairs. -/
def lifts (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (βT : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (labels G g (some .torus))) (twistingClass q))
    (βU : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (labels G g none)) (twistingClass q)) :
    ∀ X, Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (labels G g X)) (twistingClass q)
  | none => βU
  | some X => V5.sourceLifts G g.objectPlacement q βV βE βT X

/-- The base weight extends all four prescribed relative characters and the ambient class. -/
def CompatibleBaseEvaluation (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (βT : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (labels G g (some .torus))) (twistingClass q))
    (βU : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (labels G g none)) (twistingClass q))
    (w : CountClass (G := G) (g := g) →+ Additive Kˣ) : Prop :=
  (∀ B, w (sourceClassMap G g B) =
    PolygonClass.evaluate (X := TopCat.of (Dart E → UnitSphere))
      (V5.placedLabels G g.objectPlacement)
      (V5.sourceLifts G g.objectPlacement q βV βE βT) B) ∧
  (∀ X B, w ((PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
    (labels G g) X).hom B) = (lifts G g q βV βE βT βU X).evaluate B) ∧
  ∀ B, w ((PolygonClass.absolute (X := TopCat.of (Dart E → UnitSphere))
    (labels G g)).hom B) =
    ((TopCat.of (Dart E → UnitSphere)).singularKronecker ℤ 2 (twistingClass q)).hom B

/-- Completed coefficients cannot be chosen count by count or independently of the base. -/
def PinnedWeights (roots : Dart E → Kˣ)
    (w : CountClass (G := G) (g := g) →+ Additive Kˣ)
    (ν : CountClass (G := G) (g := g) →+ (Dart E → ℤ))
    (wR : CountClass (G := G) (g := g) →+
      Additive (EquatorJacobian.Completion roots)ˣ) : Prop :=
  (∀ B, ν (sourceClassMap G g B) = 0) ∧
  (∀ B, Additive.toMul (wR (sourceClassMap G g B)) =
    Units.map (algebraMap K (EquatorJacobian.Completion roots)).toMonoidHom
      (Additive.toMul (w (sourceClassMap G g B)))) ∧
  ∀ B, Additive.toMul (wR B) =
    Units.map (algebraMap K (EquatorJacobian.Completion roots)).toMonoidHom
      (Additive.toMul (w B)) * V3.tautologicalHolonomy roots (ν B)

/-- The universal side chain lies on T′, rather than on the source torus T″. -/
def probeSide : labelledChains (TopCat.of (Dart E → UnitSphere)) (labels G g) ⟶
    Cₛ (TopCat.of (labels G g none)) :=
  Sigma.desc fun X ↦ match X with
    | none => 𝟙 _
    | some _ => 0

/-- Reading a probe disc in the source pair uses the two actual ambient placements. -/
def probeToObjectClass : DiscClass (labels G g none) →+ DiscClass (labels G g (some .torus)) :=
  ((TopPair.singularHomologyMap (V5.torusPairInverse G g.probePlacement) Zₘ 2) ≫
    TopPair.singularHomologyMap (V5.torusPairMap G g.objectPlacement) Zₘ 2).hom.toAddMonoidHom

/-- Probe winding has a cocycle representative, normalized hemispheres, and the source
critical character is transported to T″. This does not assert cochain transport. -/
def NormalizedTorusCharacters (q roots : Dart E → Kˣ)
    (βT : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (labels G g (some .torus))) (twistingClass q))
    (βU : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (labels G g none)) (twistingClass q))
    (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)
    (ν : CountClass (G := G) (g := g) →+ (Dart E → ℤ)) : Prop := by
  classical
  exact
    (∃ c : ∀ _i : Dart E, (Cₛ (TopCat.of (labels G g none))).X 1 ⟶ Zₘ,
      (∀ i, (Cₛ (TopCat.of (labels G g none))).d 2 1 ≫ c i = 0) ∧
      ∀ a l i, ν (PolygonClass.ofChains (X := TopCat.of (Dart E → UnitSphere))
        (labels G g) a l) i = c i ((probeSide G g).f 1 l)) ∧
    (∀ i j b,
      let B := V5.torusHemisphereClass G g.probePlacement e he i b
      βU.evaluate B = Additive.ofMul (if b then q i else 1) ∧
        ν ((PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
          (labels G g) none).hom B) j =
            if j = i then (if b then -1 else 1) else 0) ∧
    ∀ B, βT.evaluate (probeToObjectClass G g B) = βU.evaluate B +
      ∑ i, ν ((PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
        (labels G g) none).hom B) i • Additive.ofMul (roots i)

end JainFirst.Floer.V6
