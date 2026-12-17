module

public import JainFirst.Floer.V5.Counts
public import JainFirst.J0TriangleEvaluation
public import JainFirst.Floer.V4.Cards.PotentialTorus
public import JainFirst.Floer.V3.Cards.Normalization
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V5.Counts
import all JainFirst.GraphBranes
import all JainFirst.Floer.V3.Weights
import all JainFirst.Floer.V4.DiscPotentials
import all JainFirst.RelativeEvaluation

/-!
# Pinned coefficients on the actual tilted supports

The V3 normalizations are restated on the placed torus, using the actual ambient
diffeomorphism on relative classes. A winding character must be represented by a cocycle
on the actual universal side of every chain. Source characters retain the prescribed
vertex and edge lifts. No count-by-count choice of coefficients is permitted.

The untilted normalization and `J₀` disc calculations are already proved. Their transport
and simultaneous realization on the placed torus remain explicit inputs here.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (g : TorusPlacement E)

/-- The torus pair map is the actual ambient placement. -/
def torusPairMap :
    TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere)) (cliffordTorus (Dart E)) ⟶
      TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere)) (placedLabels G g .torus) :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨g, g.continuous⟩) (fun p hp ↦ ⟨p, hp, rfl⟩)

/-- Read a placed torus class in the original relative pair. -/
def torusPairInverse :
    TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere)) (placedLabels G g .torus) ⟶
      TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere)) (cliffordTorus (Dart E)) :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨g.symm, g.symm.continuous⟩) (by
    rintro _ ⟨p, hp, rfl⟩
    simpa using hp)

/-- The tilted torus Maslov function is the transported, already constructed pairing. -/
def torusMaslov (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle))
    (he : V3.TorusCoordinates e) (B : DiscClass (placedLabels G g .torus)) : ℤ :=
  V3.torusMaslov e he (TopPair.singularHomologyMap (torusPairInverse G g) Zₘ 2 B)

/-- The prescribed source lifts, with only the torus lift chosen during construction. -/
def sourceLifts (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (βT : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (placedLabels G g .torus)) (twistingClass q)) :
    ∀ X, Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (placedLabels G g X)) (twistingClass q)
  | .vertex => βV
  | .edge => βE
  | .torus => βT

/-- Source classes are included by the literal decoration map. -/
def sourceClassMap : PolygonClass (TopCat.of (Dart E → UnitSphere)) (placedLabels G g) →+
    HybridClass (G := G) (g := g) :=
  (PolygonClass.map (X := TopCat.of (Dart E → UnitSphere))
    (Y := TopCat.of (Dart E → UnitSphere)) (placedLabels G g) (decoratedLabels G g)
    (𝟙 (TopCat.of (Dart E → UnitSphere))) some (fun _ _ h ↦ h)).hom.toAddMonoidHom

/-- The decorated family includes the separately normalized universal torus. -/
def decoratedLifts (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (βT βU : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (placedLabels G g .torus)) (twistingClass q)) :
    ∀ X, Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (decoratedLabels G g X)) (twistingClass q)
  | none => βU
  | some X => sourceLifts G g q βV βE βT X

/-- The universal side is the actual side chain on the placed torus. -/
def universalSide : labelledChains (TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g) ⟶
    Cₛ (TopCat.of (placedLabels G g .torus)) :=
  Sigma.desc fun X ↦ match X with
    | none => 𝟙 _
    | some _ => 0

/-- The base evaluation extends the same ambient class and all prescribed brane characters. -/
def CompatibleBaseEvaluation (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (βT βU : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (placedLabels G g .torus)) (twistingClass q))
    (w : HybridClass (G := G) (g := g) →+ Additive Kˣ) : Prop :=
  (∀ B, w (sourceClassMap G g B) =
    PolygonClass.evaluate (X := TopCat.of (Dart E → UnitSphere))
      (placedLabels G g) (sourceLifts G g q βV βE βT) B) ∧
  (∀ X B, w ((PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
    (decoratedLabels G g) X).hom B) =
    (decoratedLifts G g q βV βE βT βU X).evaluate B) ∧
  ∀ B, w ((PolygonClass.absolute (X := TopCat.of (Dart E → UnitSphere))
    (decoratedLabels G g)).hom B) =
    ((TopCat.of (Dart E → UnitSphere)).singularKronecker ℤ 2 (twistingClass q)).hom B

/-- Completed weights are pinned on every class, including polygons with universal sides. -/
def PinnedWeights (roots : Dart E → Kˣ)
    (w : HybridClass (G := G) (g := g) →+ Additive Kˣ)
    (ν : HybridClass (G := G) (g := g) →+ (Dart E → ℤ))
    (wR : HybridClass (G := G) (g := g) →+ Additive (EquatorJacobian.Completion roots)ˣ) :
    Prop :=
  (∀ B, ν (sourceClassMap G g B) = 0) ∧
  (∀ B, Additive.toMul (wR (sourceClassMap G g B)) =
    Units.map (algebraMap K (EquatorJacobian.Completion roots)).toMonoidHom
      (Additive.toMul (w (sourceClassMap G g B)))) ∧
  ∀ B, Additive.toMul (wR B) =
    Units.map (algebraMap K (EquatorJacobian.Completion roots)).toMonoidHom
      (Additive.toMul (w B)) * V3.tautologicalHolonomy roots (ν B)

/-- Cocycle representatives and hemisphere periods fix the actual universal winding. -/
def torusHemisphereClass (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle))
    (he : V3.TorusCoordinates e) (i : Dart E) (b : Bool) :
    DiscClass (placedLabels G g .torus) :=
  (TopPair.singularHomologyMap (torusPairMap G g) Zₘ 2).hom
    ((TopPair.singularHomologyMap (V3.torusFactor e he i) Zₘ 2).hom
      ((EquatorDisc.standard b 1).relClass))

/-- Cocycle representatives and hemisphere periods fix the actual universal winding. -/
def NormalizedTorusCharacters (q roots : Dart E → Kˣ)
    (βT βU : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (placedLabels G g .torus)) (twistingClass q))
    (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)
    (ν : HybridClass (G := G) (g := g) →+ (Dart E → ℤ)) : Prop := by
  classical
  exact
    (∃ windingCocycle : ∀ _i : Dart E,
        (Cₛ (TopCat.of (placedLabels G g .torus))).X 1 ⟶ Zₘ,
      (∀ i, (Cₛ (TopCat.of (placedLabels G g .torus))).d 2 1 ≫ windingCocycle i = 0) ∧
      ∀ c l i, ν (PolygonClass.ofChains (X := TopCat.of (Dart E → UnitSphere))
        (decoratedLabels G g) c l) i = windingCocycle i ((universalSide G g).f 1 l)) ∧
    (∀ i j b,
      βU.evaluate (torusHemisphereClass G g e he i b) =
          Additive.ofMul (if b then q i else 1) ∧
        ν ((PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
          (decoratedLabels G g) none).hom (torusHemisphereClass G g e he i b)) j =
            if j = i then (if b then -1 else 1) else 0) ∧
    ∀ B, βT.evaluate B = βU.evaluate B +
      ∑ i, ν ((PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
        (decoratedLabels G g) none).hom B) i • Additive.ofMul (roots i)

/-- The completed potential is exactly the Laurent polynomial used in the checked algebra. -/
abbrev completedPotential (q roots : Dart E → Kˣ) :=
  algebraMap (EquatorJacobian.Laurent (Dart E) K) (EquatorJacobian.Completion roots)
    (EquatorJacobian.laurentPotential (fun i ↦ (q i : K)))

/-- Actual `J₀` source disc potentials, for the prescribed lifts and transported Maslov map.
The same torus finiteness witness must also be used for its universal ring potential. -/
def SourcePotentialsZero (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (βT : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (placedLabels G g .torus)) (twistingClass q))
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)
    (fV : ∀ p : G.vertexConstraint, Finite (MaslovTwoEvaluationFiber
      (V4.potentialProductStructure (Dart E)) (V4.vertexMaslov G φ) p))
    (fT : ∀ p : placedLabels G g .torus, Finite (MaslovTwoEvaluationFiber
      (V4.potentialProductStructure (Dart E)) (torusMaslov G g e he) p)) : Prop :=
  (letI := fV
    ∀ p, discPotential (V4.potentialProductStructure (Dart E)) βV (V4.vertexMaslov G φ) p = 0) ∧
  (letI := V4.finite_edgeEvaluationFiber (E := E) (V4.potentialProductStructure (Dart E))
    ∀ p, discPotential (V4.potentialProductStructure (Dart E)) βE (V4.edgeMaslov (E := E)) p = 0) ∧
  (letI := fT
    ∀ p, discPotential (V4.potentialProductStructure (Dart E)) βT (torusMaslov G g e he) p = 0)

/-- The edge part of the hybrid potential card is discharged by V4's Maslov-four theorem. -/
theorem sourcePotentialsZero_of_vertex_torus (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (βT : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (placedLabels G g .torus)) (twistingClass q))
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)
    (fV : ∀ p : G.vertexConstraint, Finite (MaslovTwoEvaluationFiber
      (V4.potentialProductStructure (Dart E)) (V4.vertexMaslov G φ) p))
    (fT : ∀ p : placedLabels G g .torus, Finite (MaslovTwoEvaluationFiber
      (V4.potentialProductStructure (Dart E)) (torusMaslov G g e he) p))
    (hV : letI := fV
      ∀ p, discPotential (V4.potentialProductStructure (Dart E)) βV
        (V4.vertexMaslov G φ) p = 0)
    (hT : letI := fT
      ∀ p, discPotential (V4.potentialProductStructure (Dart E)) βT
        (torusMaslov G g e he) p = 0) :
    SourcePotentialsZero G g q βV βE βT φ e he fV fT := by
  refine ⟨hV, ?_, hT⟩
  intro p
  let := V4.finite_edgeEvaluationFiber (E := E) (V4.potentialProductStructure (Dart E)) p
  exact V4.edge_discPotential_eq_zero βE (V4.potentialProductStructure (Dart E)) p

end JainFirst.Floer.V5
