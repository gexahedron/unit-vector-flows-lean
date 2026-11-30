module

public import JainFirst.Floer.V5_1.Geometry
public import JainFirst.TorusLuneAvoidance
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V5.BraneParameters
import all JainFirst.Floer.V5.GeometricPremises
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# Two independently rotated torus supports

`none` is the probe T′. The three source objects are `some X`, including T″.
Equality of the full labels, rather than equality after `V2.decoration`, selects
Morse generators and flow edges. In particular CF(T′, T″) has intersection generators.
Only auxiliary data are stored in structures. Transversality, coherence, regularity
and all count identities are separate, unproved predicates.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V6

open V5

/-- Actual product rotations specifying the probe and the source torus. -/
structure DoubleTilt (E : Type) where
  /-- Rotation of the universal probe. -/
  probe : Dart E → Matrix.specialOrthogonalGroup (Fin 3) ℝ
  /-- Rotation of the critical source object. -/
  object : Dart E → Matrix.specialOrthogonalGroup (Fin 3) ℝ

variable {V E : Type} [Fintype V] [Fintype E]

/-- The probe placement is an actual product rotation. -/
abbrev DoubleTilt.probePlacement (g : DoubleTilt E) : V5.TorusPlacement E :=
  TiltedTorus.productRotation g.probe

/-- The source placement is an actual, independently specified product rotation. -/
abbrev DoubleTilt.objectPlacement (g : DoubleTilt E) : V5.TorusPlacement E :=
  TiltedTorus.productRotation g.object

/-- Four labelled supports; the two torus labels no longer share their placement. -/
def labels (G : Graph V E) (g : DoubleTilt E) :
    Option V2.Label → Set (Dart E → UnitSphere)
  | none => g.probePlacement '' cliffordTorus (Dart E)
  | some X => V5.placedLabels G g.objectPlacement X

/-- Actual smooth parameter maps for all four supports. -/
def parameter (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (g : DoubleTilt E)
    (X : Option V2.Label) : braneSpace V E (V2.decoration X) → (Dart E → UnitSphere) :=
  match X with
  | none => g.probePlacement ∘ V4.torusBraneParam
  | some X => V5.placedParam G φ g.objectPlacement X

/-- Morse functions on each labelled support, with independently chosen probe data. -/
structure MorseData (V E : Type) [Fintype V] [Fintype E] where
  /-- A function on each actual compact parameter manifold. -/
  function : ∀ X : Option V2.Label, braneSpace V E (V2.decoration X) → ℝ

/-- The literal critical locus, without a Morse nondegeneracy assertion. -/
abbrev Critical (m : MorseData V E) (X : Option V2.Label) :=
  criticalPoints (braneModel V E (V2.decoration X)) (m.function X)

/-- Only identical labels use Morse generators; every other pair uses intersections. -/
abbrev Generators (G : Graph V E) (g : DoubleTilt E) (m : MorseData V E)
    (X Y : Option V2.Label) :=
  {_p : Critical m X // X = Y} ⊕ {_p : ↥(labels G g X ∩ labels G g Y) // X ≠ Y}

/-- Different labelled supports have exactly the actual intersection basis. -/
def transverseGeneratorsEquiv (G : Graph V E) (g : DoubleTilt E) (m : MorseData V E)
    (X Y : Option V2.Label) (h : X ≠ Y) :
    Generators G g m X Y ≃ ↥(labels G g X ∩ labels G g Y) where
  toFun
    | .inl p => False.elim (h p.property)
    | .inr p => p.val
  invFun p := .inr ⟨p, h⟩
  left_inv p := by cases p with
    | inl p => exact False.elim (h p.property)
    | inr p => rfl
  right_inv _ := rfl

/-- A Morse endpoint or an actual transverse corner. -/
def generatorPoint (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (g : DoubleTilt E)
    (m : MorseData V E) {X Y : Option V2.Label} :
    Generators G g m X Y → (Dart E → UnitSphere)
  | .inl p => parameter G φ g X p.val.val
  | .inr p => p.val.val

/-- Coordinate data only; no analytic theorem or count equation is a field. -/
structure Geometry (G : Graph V E) (g : DoubleTilt E) where
  /-- Functions used by the self-pair complexes. -/
  morse : MorseData V E
  /-- Compatible almost complex structures and end charts. -/
  polygon : ∀ n (_X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n),
    V5.PolygonJData (E := E) d
  /-- Pair structures on zero-Hamiltonian ends. -/
  pairJ : Option V2.Label → Option V2.Label → ℝ →
    SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)
  /-- Generator parities; their index interpretation remains an open card. -/
  degree : ∀ X Y, V6.Generators G g morse X Y → ZMod 2

/-- The geometry has no freedom to choose its generator types. -/
abbrev Geometry.Generators {G : Graph V E} {g : DoubleTilt E} (D : Geometry G g)
    (X Y : Option V2.Label) := V6.Generators G g D.morse X Y

/-- TILT⁺'s finite-dimensional clauses. Evaluation regularity is a separate card.
No second pencil slope is asserted to avoid the common axis points. -/
def TiltPlus (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (g : DoubleTilt E) : Prop :=
  V5.TiltedTorusPremises G φ g.probePlacement ∧
  V5.TiltedTorusPremises G φ g.objectPlacement ∧
  Nat.card ↥(labels G g none ∩ labels G g (some .torus)) =
    2 ^ Fintype.card (Dart E) ∧
  (∀ p q, parameter G φ g none p = parameter G φ g (some .torus) q →
    Function.Surjective
      ((mfderiv (braneModel V E (V2.decoration none)) (sphereProductModel (Dart E))
        (parameter G φ g none) p).coprod
        (mfderiv (braneModel V E (V2.decoration (some .torus)))
          (sphereProductModel (Dart E))
          (parameter G φ g (some .torus)) q))) ∧
  ∀ X Y : V2.Label, X ≠ Y →
    labels G g none ∩ labels G g (some X) ∩ labels G g (some Y) = ∅

/-- A vertex-edge generator already is a point of the desired intersection. -/
theorem intersection_of_generator {G : Graph V E} {g : DoubleTilt E} (D : Geometry G g)
    (p : D.Generators (some .vertex) (some .edge)) :
    (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  cases p with
  | inl p => cases p.property
  | inr p => exact ⟨p.val.val, p.val.property⟩

/-- The contradiction hypothesis makes the literal vertex-edge basis empty. -/
theorem isEmpty_vertex_edge_generators {G : Graph V E} {g : DoubleTilt E}
    (D : Geometry G g) (h : ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty) :
    IsEmpty (D.Generators (some .vertex) (some .edge)) :=
  ⟨fun p ↦ h (intersection_of_generator D p)⟩

end JainFirst.Floer.V6
