module

public import JainFirst.Floer.V5.BraneParameters
public import JainFirst.Floer.V4.Cards.PotentialGeometry
public import JainFirst.Floer.V4.PinnedConstruction
import all JainFirst.Floer.V5.BraneParameters
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# Geometry and generators for the hybrid model

The universal and critical decorations of the torus have the same support. All
same-support pairs use actual Morse critical points, including that pair of different
decorations. Different supports use their actual intersection. There are no Hamiltonian
chords in this definition. Polygon Hamiltonians are zero by construction.

Only coordinate data are stored below. Morse nondegeneracy, transversality, collar
conditions and coherent analytic realization are separate predicates, not structure fields.
The placement is a smooth ambient diffeomorphism; its isometry and complex invariance
are explicit open tilted-torus premises.
-/

public noncomputable section

open CategoryTheory Filter Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5

variable {V E : Type} [Fintype V] [Fintype E]

/-- A placement of the torus in the actual ambient manifold. -/
abbrev TorusPlacement (E : Type) [Fintype E] :=
  (Dart E → UnitSphere) ≃ₘ⟮sphereProductModel (Dart E), sphereProductModel (Dart E)⟯
    (Dart E → UnitSphere)

/-- Only the torus support is moved; vertex and edge constraints are literal. -/
def placedLabels (G : Graph V E) (g : TorusPlacement E) : V2.Label → Set (Dart E → UnitSphere)
  | .vertex => G.vertexConstraint
  | .edge => Graph.edgeConstraint E
  | .torus => g '' cliffordTorus (Dart E)

/-- The two torus decorations share one placed support. -/
abbrev decoratedLabels (G : Graph V E) (g : TorusPlacement E) :=
  placedLabels G g ∘ V2.decoration

/-- The original compact parameter manifolds also parameterize the tilted torus. -/
def placedParam (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (g : TorusPlacement E) (X : V2.Label) :
    braneSpace V E X → (Dart E → UnitSphere) :=
  match X with
  | .vertex => V4.vertexBraneParam G φ
  | .edge => V4.edgeBraneParam
  | .torus => g ∘ V4.torusBraneParam

omit [Fintype V] in
/-- Tilting preserves the literal ranges of the three parameter maps. -/
theorem range_placedParam (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (g : TorusPlacement E) (X : V2.Label) :
    range (placedParam G φ g X) = placedLabels G g X := by
  cases X
  · exact V4.range_vertexBraneParam G φ
  · exact V4.range_edgeBraneParam
  · change range (g ∘ V4.torusBraneParam) = g '' cliffordTorus (Dart E)
    rw [range_comp, V4.range_torusBraneParam]

/-- Functions and chosen minima only; no Morse or unit theorem is stored here. -/
structure MorseData (V E : Type) [Fintype V] [Fintype E] where
  /-- One real function for each geometric support. -/
  function : ∀ X : V2.Label, braneSpace V E X → ℝ
  /-- The point intended to represent the strict unit. -/
  minimum : ∀ X : V2.Label, braneSpace V E X

/-- Actual critical points on the compact smooth parameter manifold. -/
abbrev Critical (m : MorseData V E) (X : V2.Label) :=
  criticalPoints (braneModel V E X) (m.function X)

/-- Morse nondegeneracy and a unique minimum are open finite-dimensional obligations. -/
def MorseAdmissible (m : MorseData V E) : Prop :=
  ∀ X, IsMorse (braneModel V E X) (m.function X) ∧
    m.minimum X ∈ Critical m X ∧
    ∀ p, p ≠ m.minimum X → m.function X (m.minimum X) < m.function X p

/-- The disjoint union is gated by equality of geometric supports, not object labels. -/
abbrev Generators (G : Graph V E) (g : TorusPlacement E) (m : MorseData V E)
    (X Y : Option V2.Label) :=
  {_p : Critical m (V2.decoration X) // V2.decoration X = V2.decoration Y} ⊕
    {_p : ↥(decoratedLabels G g X ∩ decoratedLabels G g Y) //
      V2.decoration X ≠ V2.decoration Y}

/-- Same-support generators are exactly the Morse basis, with no extra torus chords. -/
def selfGeneratorsEquiv (G : Graph V E) (g : TorusPlacement E) (m : MorseData V E)
    (X Y : Option V2.Label) (h : V2.decoration X = V2.decoration Y) :
    Generators G g m X Y ≃ Critical m (V2.decoration X) where
  toFun
    | .inl p => p.val
    | .inr p => False.elim (p.property h)
  invFun p := .inl ⟨p, h⟩
  left_inv p := by cases p with
    | inl p => rfl
    | inr p => exact False.elim (p.property h)
  right_inv _ := rfl

/-- Different-support generators are exactly the actual intersection points. -/
def transverseGeneratorsEquiv (G : Graph V E) (g : TorusPlacement E) (m : MorseData V E)
    (X Y : Option V2.Label) (h : V2.decoration X ≠ V2.decoration Y) :
    Generators G g m X Y ≃ ↥(decoratedLabels G g X ∩ decoratedLabels G g Y) where
  toFun
    | .inl p => False.elim (h p.property)
    | .inr p => p.val
  invFun p := .inr ⟨p, h⟩
  left_inv p := by cases p with
    | inl p => exact False.elim (h p.property)
    | inr p => rfl
  right_inv _ := rfl

/-- The point at a Morse end or a transverse corner. -/
def generatorPoint (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (g : TorusPlacement E) (m : MorseData V E) {X Y : Option V2.Label} :
    Generators G g m X Y → (Dart E → UnitSphere)
  | .inl p => placedParam G φ g _ p.val.val
  | .inr p => p.val.val

/-- The Morse minimum gives a specific self-generator once criticality is supplied. -/
def minimumGenerator (G : Graph V E) (g : TorusPlacement E) (m : MorseData V E)
    (hm : MorseAdmissible m) (X : Option V2.Label) : Generators G g m X X :=
  .inl ⟨⟨m.minimum _, (hm _).2.1⟩, rfl⟩

/-- Compatible smooth almost complex data and ends, with no Hamiltonian fields. -/
structure PolygonJData {n : ℕ} (d : PolygonDomain n) where
  /-- The domain-dependent target structure. -/
  complexStructure : ℂ →
    SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)
  /-- Smoothness of the actual endomorphism family away from the punctures. -/
  smoothStructure : ContMDiffOn (𝓘(ℝ, ℂ).prod (sphereProductModel (Dart E)))
    ((sphereProductModel (Dart E)).prod 𝓘(ℝ,
      (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))) ∞
    (fun p : ℂ × (Dart E → UnitSphere) ↦ Bundle.TotalSpace.mk'
      ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))
      (E := fun x ↦ TangentSpace (sphereProductModel (Dart E)) x →L[ℝ]
        TangentSpace (sphereProductModel (Dart E)) x) p.2
      ((complexStructure p.1).toEndomorphism p.2)) (d.surface ×ˢ Set.univ)
  /-- Compatibility is part of the geometric auxiliary-data type. -/
  compatible : ∀ z ∈ d.surface, (sphereProductForm (Dart E)).Compatible (complexStructure z)
  /-- The actual conformal ends. -/
  endChart : ∀ i, StripLikeEnd d i
  /-- End neighbourhoods are pairwise disjoint. -/
  separatedEnds : Pairwise fun i j ↦
    Disjoint ((endChart i).toFun '' endHalfStrip (decide (i = 0)))
      ((endChart j).toFun '' endHalfStrip (decide (j = 0)))

/-- Auxiliary data only. All analytic and count identities are imposed separately. -/
structure HybridFloerGeometry (G : Graph V E) (g : TorusPlacement E) where
  /-- Actual Morse functions on the three compact parameter manifolds. -/
  morse : MorseData V E
  /-- Interior almost complex structures and end charts, with no Hamiltonian choice. -/
  polygon : ∀ (n : ℕ) (_X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n),
    PolygonJData (E := E) d
  /-- Translation-invariant almost complex structures at transverse strip ends. -/
  pairJ : Option V2.Label → Option V2.Label → ℝ →
    SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)
  /-- Generator parities; self parities are constrained by `MorseGrading`. -/
  degree : ∀ X Y, Generators G g morse X Y → ZMod 2

variable {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)

/-- The generator type is fixed before any count or functor is chosen. -/
abbrev HybridFloerGeometry.Generators (X Y : Option V2.Label) :=
  V5.Generators G g D.morse X Y

/-- The actual polygon datum has both Hamiltonian coefficients zero by construction. -/
def HybridFloerGeometry.polygonData (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (d : PolygonDomain n) : PolygonData d (sphereProductForm (Dart E)) where
  hamiltonianReal := fun _ _ ↦ 0
  hamiltonianImag := fun _ _ ↦ 0
  smoothReal := contMDiffOn_const
  smoothImag := contMDiffOn_const
  complexStructure := (D.polygon n X d).complexStructure
  smoothStructure := (D.polygon n X d).smoothStructure
  compatible := (D.polygon n X d).compatible
  endChart := (D.polygon n X d).endChart
  separatedEnds := (D.polygon n X d).separatedEnds

/-- Both coefficients of the Hamiltonian one-form vanish on every domain. -/
theorem hamiltonian_eq_zero (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (d : PolygonDomain n) (z : ℂ) (p : Dart E → UnitSphere) :
    (D.polygonData n X d).hamiltonianReal z p = 0 ∧
      (D.polygonData n X d).hamiltonianImag z p = 0 := ⟨rfl, rfl⟩

/-- On same-support pairs the parity is the actual Morse cohomological index mod two. -/
def MorseGrading : Prop :=
  ∀ X Y (p : Critical D.morse (V2.decoration X)) (h : V2.decoration X = V2.decoration Y),
    D.degree X Y (.inl ⟨p, h⟩) =
      (manifoldMorseIndex (braneModel V E (V2.decoration X))
        (D.morse.function _) p.val : ZMod 2)

/-- The structure equals the fixed round product structure on genuine boundary collars. -/
def BoundaryCollars : Prop :=
  ∀ n X d z, z ∈ d.surface ∩ discBoundary →
    ∃ U ∈ 𝓝[d.surface] z, ∀ w ∈ U,
      (D.polygonData n X d).complexStructure w = V4.potentialProductStructure (Dart E)

/-- Every same-support pearl vertex uses `J₀` on its entire disc. -/
def PearlSelf : Prop :=
  ∀ n X d, (∀ i, V2.decoration (X i) = V2.decoration (X 0)) → ∀ z,
    (D.polygonData n X d).complexStructure z = V4.potentialProductStructure (Dart E)

/-- All transverse corners use the fixed ordered-pair structure on sufficiently long ends. -/
def MatchesEnds : Prop :=
  ∀ n X d i, ∃ R > (0 : ℝ), ∀ s t,
    (s, t) ∈ endHalfStrip (decide (i = 0)) → R < |s| →
    (D.polygonData n X d).complexStructure
        (((D.polygonData n X d).endChart i).toFun (s, t)) =
      if i = 0 then D.pairJ (X 0) (X (Fin.last n)) t
      else D.pairJ (X ⟨i.val - 1, by omega⟩) (X i) t

/-- A vertex-edge generator gives intersection directly, without continuation or PSS. -/
theorem intersection_of_generator (p : D.Generators (some .vertex) (some .edge)) :
    (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  cases p with
  | inl p => cases p.property
  | inr p => exact ⟨p.val.val, p.val.property⟩

/-- Under the contradiction hypothesis the mixed basis is empty by its definition. -/
theorem isEmpty_vertex_edge_generators
    (h : ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty) :
    IsEmpty (D.Generators (some .vertex) (some .edge)) :=
  ⟨fun p ↦ h (intersection_of_generator D p)⟩

end JainFirst.Floer.V5
