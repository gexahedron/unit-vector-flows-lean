module

public import JainFirst.Floer.V2.GraphCountConstruction
public import JainFirst.Floer.Cards.ClassInvariant2Map
public import TauCeti.AlgebraicTopology.Singular.Circle
public import JainFirst.EquatorDiscMaslov
import all JainFirst.RelativeEvaluation
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.Cards.ClassInvariant2Map
import all Mathlib.Analysis.Complex.Circle
import all Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative

/-!
# Pinned universal-torus coefficients

The source restriction is fixed by the prescribed branes. On every decorated polygon
class the universal character is the brane evaluation times the Laurent holonomy of its
universal boundary. The winding extension is represented on actual singular side chains
by cocycles with the standard circle periods. Choices on open chains are choices of end
trivializations, not independently tunable weights on polygon counts.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

open AlgebraicTopology CategoryTheory CategoryTheory.Limits TauCeti
open scoped BigOperators

namespace JainFirst.Floer.V3

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

variable {V E : Type} [Fintype E] (G : Graph V E)

/-- Insert the three source labels into the four decorated labels on the same ambient. -/
def sourceClassMap : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.graphLabels G) →+
    PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) :=
  (PolygonClass.map (X := TopCat.of (Dart E → UnitSphere))
    (Y := TopCat.of (Dart E → UnitSphere)) (V2.graphLabels G) (V2.decoratedLabels G)
    (𝟙 (TopCat.of (Dart E → UnitSphere))) some (fun _ _ h ↦ h)).hom.toAddMonoidHom

/-- Keep the universal torus separate as a decoration when evaluating its relative lift. -/
def decoratedLifts (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (βT βU : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (cliffordTorus (Dart E))) (twistingClass q)) :
    ∀ X, Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (V2.decoratedLabels G X)) (twistingClass q)
  | none => by
    change Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (cliffordTorus (Dart E))) (twistingClass q)
    exact βU
  | some X => by
    change Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (V2.graphLabels G X)) (twistingClass q)
    exact V2.sourceLifts G q βV βE βT X

/-- The circle coordinates are the actual round equator coordinates, with their sign fixed. -/
def TorusCoordinates (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) : Prop :=
  ∀ p i, p.val i = OnePoint.homeomorphSphere (((e p i : Circle) : ℂ) : OnePoint ℂ)

/-- Projection of the actual round torus pair to the equator pair in one factor. -/
def torusProjection (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle))
    (he : TorusCoordinates e) (i : Dart E) :
    TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere)) (cliffordTorus (Dart E)) ⟶
      equatorSpherePair :=
  TopPair.ofSubsetMap (B := cliffordTorus (Dart E)) (B' := sphereEquator)
    (TopCat.ofHom (X := TopCat.of (Dart E → UnitSphere)) (Y := TopCat.of (OnePoint ℂ))
      ⟨fun p ↦ OnePoint.homeomorphSphere.symm (p i), by fun_prop⟩) fun p hp ↦ by
    refine ⟨e ⟨p, hp⟩ i, ?_⟩
    change _ = OnePoint.homeomorphSphere.symm (p i)
    exact (OnePoint.homeomorphSphere.symm_apply_apply _).symm.trans
      (congrArg OnePoint.homeomorphSphere.symm (he ⟨p, hp⟩ i).symm)

/-- The torus Maslov pairing is the sum of the proved factor equator pairings.
There is no arbitrary integer function on disc classes in the curvature card. -/
def torusMaslov (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle))
    (he : TorusCoordinates e) (B : DiscClass (cliffordTorus (Dart E))) : ℤ :=
  ∑ i, equatorRelativeMaslov (TopPair.singularHomologyMap (torusProjection e he i) Zₘ 2 B)

/-- Insert a factor sphere, fixing the other coordinates at the coordinate unit point. -/
def torusFactor (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle))
    (he : TorusCoordinates e) (i : Dart E) : equatorSpherePair ⟶
    TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere)) (cliffordTorus (Dart E)) := by
  classical
  let p := e.symm (fun _ ↦ 1)
  refine TopPair.ofSubsetMap (TopCat.ofHom
    ⟨fun y j ↦ if j = i then OnePoint.homeomorphSphere y else p.val j,
      continuous_pi fun j ↦ by split_ifs <;> fun_prop⟩) ?_
  rintro y ⟨w, rfl⟩ j
  change ((if j = i then OnePoint.homeomorphSphere ((w : ℂ) : OnePoint ℂ)
    else p.val j : UnitSphere) : Vec3) 2 = 0
  by_cases hj : j = i
  · rw [ite_eq_left hj]
    let a := e.symm (fun _ ↦ w)
    have h := a.property i
    rw [he a i] at h
    simpa only [a, e.apply_symm_apply] using h
  · rw [ite_eq_right hj]
    exact p.property j

/-- The universal reference lift has weights `1,qᵢ` on the two actual hemispheres. -/
def TorusLiftNormalization (q : Dart E → Kˣ)
    (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : TorusCoordinates e)
    (βU : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (cliffordTorus (Dart E))) (twistingClass q)) : Prop :=
  ∀ i b, βU.evaluate (TopPair.singularHomologyMap (torusFactor e he i) Zₘ 2
    ((EquatorDisc.standard b 1).relClass)) = Additive.ofMul (if b then q i else 1)

/-- The coordinate period, with the library generator's sign recorded explicitly.
`TorusPeriodNormalization` fixes that sign by actual positive hemisphere boundaries. -/
def torusPeriod (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle))
    (positive : Bool) (i : Dart E) :
    (Cₛ (TopCat.of (cliffordTorus (Dart E)))).homology 1 ⟶ Zₘ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ).map
      (TopCat.ofHom ⟨fun p ↦ e p i, (continuous_apply i).comp e.continuous⟩) ≫
    (if positive then (Circle.singularHomologyOneIso (C := ModuleCat.{0} ℤ) Zₘ).hom
      else -(Circle.singularHomologyOneIso (C := ModuleCat.{0} ℤ) Zₘ).hom)

/-- The actual affine hemisphere polygon has winding `+1`, and the outer one has winding
`-1`. This fixes the circle-generator sign without assuming a sign convention for the
relative-homology connecting map. The other coordinate windings are zero. -/
def TorusPeriodNormalization (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle))
    (he : TorusCoordinates e)
    (ν : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      (Dart E → ℤ)) : Prop := by
  classical
  exact ∀ i j b, ν ((PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
    (V2.decoratedLabels G) none).hom
    (TopPair.singularHomologyMap (torusFactor e he i) Zₘ 2
      ((EquatorDisc.standard b 1).relClass))) j =
      if j = i then (if b then -1 else 1) else 0

/-- Project a labelled chain to its universal-torus side, discarding the source sides. -/
def universalSide : labelledChains (TopCat.of (Dart E → UnitSphere))
    (V2.decoratedLabels G) ⟶ Cₛ (TopCat.of (cliffordTorus (Dart E))) :=
  Sigma.desc fun X ↦ match X with
    | none => 𝟙 _
    | some _ => 0

/-- A cocycle representing the standard circle winding on each actual torus coordinate. -/
def WindingRepresentative (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle))
    (positive : Bool)
    (ω : ∀ _i : Dart E, (Cₛ (TopCat.of (cliffordTorus (Dart E)))).X 1 ⟶ Zₘ) : Prop :=
  ∀ i,
    (Cₛ (TopCat.of (cliffordTorus (Dart E)))).d 2 1 ≫ ω i = 0 ∧
    (Cₛ (TopCat.of (cliffordTorus (Dart E)))).iCycles 1 ≫ ω i =
      (Cₛ (TopCat.of (cliffordTorus (Dart E)))).homologyπ 1 ≫ torusPeriod e positive i

/-- The winding of a polygon is the cocycle evaluation on its actual universal side chain.
This is required on all chain representatives, including classes with open chord ends. -/
def UniversalBoundaryWinding
    (ν : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      (Dart E → ℤ))
    (ω : ∀ _i : Dart E, (Cₛ (TopCat.of (cliffordTorus (Dart E)))).X 1 ⟶ Zₘ) : Prop :=
  (∀ c l i, ν (PolygonClass.ofChains (X := TopCat.of (Dart E → UnitSphere))
    (V2.decoratedLabels G) c l) i =
    ω i ((universalSide G).f 1 l)) ∧
    ∀ B, ν (sourceClassMap G B) = 0

/-- The tautological rank-one holonomy in the critical completion. -/
def tautologicalHolonomy (roots : Dart E → Kˣ) (b : Dart E → ℤ) :
    (EquatorJacobian.Completion roots)ˣ :=
  ∏ i, (Units.map (algebraMap (EquatorJacobian.Laurent (Dart E) K)
    (EquatorJacobian.Completion roots)).toMonoidHom
      (EquatorJacobian.laurentCoordinate (K := K) i)) ^ b i

/-- A critical lift is the reference lift twisted by the critical monodromy, evaluated
using the same actual universal disc winding as the completion character. No connecting-map
orientation is silently identified with the physical boundary orientation. -/
def CriticalLiftNormalization (q : Dart E → Kˣ) (roots : Dart E → Kˣ)
    (ν : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      (Dart E → ℤ))
    (βT βU : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (cliffordTorus (Dart E))) (twistingClass q)) : Prop :=
  ∀ B, βT.evaluate B = βU.evaluate B +
    ∑ i, ν ((PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
      (V2.decoratedLabels G) none).hom B) i •
      Additive.ofMul (roots i)

/-- One brane evaluation with the source end normalization retained. Unlike two independent
uses of `PolygonClass.evaluate`, this requires their normalization to agree on every source
class, not just on absolute cycles and discs. -/
def CompatibleBaseEvaluation (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (βT βU : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (cliffordTorus (Dart E))) (twistingClass q))
    (wBase : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      Additive Kˣ) : Prop :=
  (∀ B, wBase (sourceClassMap G B) =
    PolygonClass.evaluate (X := TopCat.of (Dart E → UnitSphere)) (V2.graphLabels G)
      (V2.sourceLifts G q βV βE βT) B) ∧
  (∀ X B, wBase ((PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
    (V2.decoratedLabels G) X).hom B) =
    (decoratedLifts G q βV βE βT βU X).evaluate B) ∧
  ∀ B, wBase (PolygonClass.absolute (X := TopCat.of (Dart E → UnitSphere))
    (V2.decoratedLabels G) B) =
    ((TopCat.of (Dart E → UnitSphere)).singularKronecker ℤ 2 (twistingClass q)).hom B

/-- Both restrictions of the universal character are fixed, not existentially arbitrary.
The second equation applies to every class, hence every polygon with a universal side.
The base character must separately satisfy `CompatibleBaseEvaluation`. -/
def PinnedWeights (q : Dart E → Kˣ) (roots : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (βT : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (cliffordTorus (Dart E))) (twistingClass q))
    (wBase : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      Additive Kˣ)
    (ν : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      (Dart E → ℤ))
    (wR : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      Additive (EquatorJacobian.Completion roots)ˣ) : Prop :=
  let w := (PolygonClass.evaluate (X := TopCat.of (Dart E → UnitSphere)) (V2.graphLabels G)
    (V2.sourceLifts G q βV βE βT)).toAddMonoidHom
  (∀ B, Additive.toMul (wR (sourceClassMap G B)) =
    Units.map (algebraMap K (EquatorJacobian.Completion roots)).toMonoidHom
      (Additive.toMul (w B))) ∧
  ∀ B, Additive.toMul (wR B) =
    Units.map (algebraMap K (EquatorJacobian.Completion roots)).toMonoidHom
      (Additive.toMul (wBase B)) *
      tautologicalHolonomy roots (ν B)

end JainFirst.Floer.V3
