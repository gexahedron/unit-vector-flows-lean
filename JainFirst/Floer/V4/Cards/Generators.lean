module

public import JainFirst.Floer.V4.Cards.GeneratorsNondegenerate
public import JainFirst.Floer.V4.Cards.GeneratorsDisjoint
public import JainFirst.Floer.V4.Cards.GeneratorsSelection
import all JainFirst.Floer.V4.Cards.GeneratorsNondegenerate
import all JainFirst.Floer.V4.Cards.GeneratorsDisjoint
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V3.Weights
import all JainFirst.Floer.GeometricCounts
import all JainFirst.SphereIntersection
import all JainFirst.Floer.CliffordTorus

/-!
# Generator bases for a fixed common datum

Closedness of every graph support is proved directly from its defining equations.
Compactness of the ambient sphere product and smooth Hamiltonian ODE uniqueness are
therefore sufficient to reduce the generator card to isolation of the time-one endpoint
sets. A second constructor uses the actual nondegenerate linearized endpoint equations
in compact boundary parametrizations. Neither constructor assumes finite chord sets.

The source and universal-self bases are literal restrictions of the same common bases.
Constructing nondegenerate Hamiltonian pairs, and extending them to a coherent datum
with the fixed boundary complex structures, remains open. In particular these results
do not assert that the common perturbation specification already grants transversality.
-/

public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)

/-- Construct the card's actual generator bases from closed supports and isolated
endpoint equations on this same datum. No chord-finiteness premise is requested. -/
@[instance_reducible] def generatorBases_of_isDiscrete (hform : form.IsNondegenerate)
    (hclosed : ∀ X, IsClosed (L X))
    (hisolated : ∀ X Y, IsDiscrete (chordInitialPoints (D.pairData X Y) (L X) (L Y))) :
    ∀ X Y, Fintype (D.Generators X Y) := by
  intro X Y
  letI : Finite (D.Generators X Y) := finite_chords_of_isDiscrete (D.pairData X Y) hform
    (hclosed X) (hclosed Y) (hisolated X Y)
  exact Fintype.ofFinite _

/-- Construct the common bases from compact boundary parametrizations and zero kernel
of the linearized actual endpoint equations for every ordered label pair. -/
@[instance_reducible] def generatorBases_of_nondegenerate_endpoints
    {F H' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
    {B : O → Type} [∀ X, TopologicalSpace (B X)] [∀ X, ChartedSpace H' (B X)]
    [∀ X, CompactSpace (B X)] (hform : form.IsNondegenerate)
    (i : ∀ X, B X → M) (hi : ∀ X, Continuous (i X)) (himage : ∀ X, range (i X) = L X)
    (hnd : ∀ X Y, NondegenerateChordEndpoints (I₀ := I') (I₁ := I')
      (D.pairData X Y) (i X) (i Y)) : ∀ X Y, Fintype (D.Generators X Y) := by
  intro X Y
  have hf := finite_chords_of_nondegenerate_endpoints (D.pairData X Y) hform
    (i X) (i Y) (hi X) (hi Y) (hnd X Y)
  rw [himage X, himage Y] at hf
  let := hf
  exact Fintype.ofFinite _

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- Restricting labels reuses the common generator bases literally, with no new choice
of Hamiltonian or finite type. This includes both pullbacks in the V4.1 root. -/
@[instance_reducible] def pullbackGeneratorBases (fG : ∀ X Y, Fintype (D.Generators X Y))
    {P : Type} (j : P → O) :
    ∀ X Y, Fintype ((V2.pullbackGeometry D j).Generators X Y) :=
  fun X Y ↦ fG (j X) (j Y)

variable {V E' : Type} [Fintype E'] (G : Graph V E')

/-- The vertex support is closed, including graphs with isolated vertices and loops. -/
theorem isClosed_vertexConstraint : IsClosed G.vertexConstraint := by
  change IsClosed {u : Dart E' → UnitSphere | ∀ v : V,
    letI := Fintype.ofFinite (G.Incident v)
    ∑ d : G.Incident v, (u d.val : Vec3) = 0}
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro v
  let := Fintype.ofFinite (G.Incident v)
  exact isClosed_eq (by fun_prop) continuous_const

omit [Fintype E'] in
/-- The product antidiagonal support is closed. -/
theorem isClosed_edgeConstraint : IsClosed (Graph.edgeConstraint E') := by
  change IsClosed {u : Dart E' → UnitSphere |
    ∀ e : E', (u (e, true) : Vec3) = -(u (e, false) : Vec3)}
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) (by fun_prop)

omit [Fintype E'] in
/-- The product Clifford torus support is closed. -/
theorem isClosed_cliffordTorus : IsClosed (cliffordTorus (Dart E')) := by
  change IsClosed {u : Dart E' → UnitSphere | ∀ d, (u d : Vec3) 2 = 0}
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const

/-- Every actual decorated support of the graph root is closed. -/
theorem isClosed_decoratedLabels (X : Option V2.Label) :
    IsClosed (V2.decoratedLabels G X) := by
  cases X with
  | none => exact isClosed_cliffordTorus
  | some X =>
    cases X with
    | vertex => exact isClosed_vertexConstraint G
    | edge => exact isClosed_edgeConstraint
    | torus => exact isClosed_cliffordTorus

/-- The exact generator witness required by the graph root follows from isolation of
the actual endpoint sets. Closed supports, compactness, symplectic nondegeneracy and
ODE uniqueness are discharged; existence of isolated pairs is the remaining premise. -/
@[instance_reducible] def graphGeneratorBases
    (D : FloerGeometry (form := sphereProductForm (Dart E')) (V2.decoratedLabels G))
    (hisolated : ∀ X Y, IsDiscrete
      (chordInitialPoints (D.pairData X Y) (V2.decoratedLabels G X)
        (V2.decoratedLabels G Y))) : ∀ X Y, Fintype (D.Generators X Y) :=
  generatorBases_of_isDiscrete D (sphereProductForm_isSymplectic (Dart E')).isNondegenerate
    (isClosed_decoratedLabels G) hisolated

end JainFirst.Floer.V4
