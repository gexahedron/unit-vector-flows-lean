module

public import JainFirst.Floer.V4.Cards.Generators2Parameters
public import JainFirst.Floer.V4.Cards.Generators2Hamiltonians
import all JainFirst.Floer.V4.Cards.Generators2Parameters
import all JainFirst.Floer.V4.Cards.GeneratorsDisjoint
import all JainFirst.Floer.V4.Cards.GeneratorsSelection
import all JainFirst.Floer.V4.GraphCountConstruction
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.GeometricCounts

/-!
# Generator selection on the actual compact graph branes

GEN's selection theorem is extended to boundary manifolds with different model spaces.
The actual graph parameters discharge all compactness, continuity, range and dimension
inputs. Local Hamiltonian existence on overlapping pairs remains explicit, including
self-pairs; retaining the reference J is proved and is not part of that open input.

The final transfer results apply to the generators of the very same common D when its
Hamiltonians realize the selected family. They preserve the zero policy on every ordered
pair and give the frozen vertex/edge disjoint-pair card. They do not assert existence of
a coherent polygon extension realizing those Hamiltonians.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}

/-- Simultaneous selection for compact boundary manifolds with different model spaces.
The sole local existence input concerns actual Hamiltonians on overlapping pairs;
the reference complex structures and the exact zero policy are conclusions. -/
theorem exists_nondegenerate_pairData_models
    {O : Type} {F H' : O → Type} [∀ X, NormedAddCommGroup (F X)]
    [∀ X, NormedSpace ℝ (F X)] [∀ X, FiniteDimensional ℝ (F X)]
    [∀ X, TopologicalSpace (H' X)] (I' : ∀ X, ModelWithCorners ℝ (F X) (H' X))
    {C : O → Type} [∀ X, TopologicalSpace (C X)] [∀ X, ChartedSpace (H' X) (C X)]
    [∀ X, CompactSpace (C X)] (hform : form.IsNondegenerate)
    (i : ∀ X, C X → M) (hi : ∀ X, Continuous (i X)) (p : M)
    (reference : O → O → StripData form)
    (hlocal : ∀ X Y, (range (i X) ∩ range (i Y)).Nonempty →
      ∃ P : StripData form,
        NondegenerateChordEndpoints (I₀ := I' X) (I₁ := I' Y) P (i X) (i Y)) :
    ∃ pairs : O → O → StripData form,
      ∃ _fG : ∀ X Y, Fintype (HamiltonianChord (pairs X Y) (range (i X)) (range (i Y))),
        (∀ X Y, (pairs X Y).complexStructure = (reference X Y).complexStructure) ∧
        (∀ X Y, NondegenerateChordEndpoints (I₀ := I' X) (I₁ := I' Y)
          (pairs X Y) (i X) (i Y)) ∧
        ∀ X Y, (∀ t x, (pairs X Y).hamiltonian (t, x) = 0) ↔
          ¬ (range (i X) ∩ range (i Y)).Nonempty := by
  classical
  have hex : ∀ X Y, ∃ P : StripData form,
      ((range (i X) ∩ range (i Y)).Nonempty →
        NondegenerateChordEndpoints (I₀ := I' X) (I₁ := I' Y) P (i X) (i Y)) := by
    intro X Y
    by_cases h : (range (i X) ∩ range (i Y)).Nonempty
    · obtain ⟨P, hP⟩ := hlocal X Y h
      exact ⟨P, fun _ ↦ hP⟩
    · exact ⟨reference X Y, fun hh ↦ (h hh).elim⟩
  choose raw hraw using hex
  let chosen X Y := withReferenceStructure (reference X Y) (raw X Y)
  let pairs : O → O → StripData form :=
    selectedPairData (fun X ↦ range (i X)) chosen p
  have hchosen X Y : (range (i X) ∩ range (i Y)).Nonempty →
      NondegenerateChordEndpoints (I₀ := I' X) (I₁ := I' Y) (chosen X Y) (i X) (i Y) :=
    fun h ↦ (nondegenerateChordEndpoints_congr_hamiltonian _ (raw X Y) rfl _ _).mpr
      (hraw X Y h)
  have hnd X Y : NondegenerateChordEndpoints (I₀ := I' X) (I₁ := I' Y)
      (pairs X Y) (i X) (i Y) :=
    selectedStripData_nondegenerate (chosen X Y) hform p (i X) (i Y) (hchosen X Y)
  have hf X Y : Finite (HamiltonianChord (pairs X Y) (range (i X)) (range (i Y))) :=
    finite_chords_of_nondegenerate_endpoints (pairs X Y) hform
      (i X) (i Y) (hi X) (hi Y) (hnd X Y)
  refine ⟨pairs, fun X Y ↦ @Fintype.ofFinite _ (hf X Y), ?_, hnd, ?_⟩
  · intro X Y
    exact (selectedStripData_complexStructure (chosen X Y) p _ _).trans
      (withReferenceStructure_complexStructure (reference X Y) (raw X Y))
  · intro X Y
    exact selectedStripData_zero_iff (chosen X Y) p _ _

variable {O : Type} {L : O → Set M}

/-- Any common datum realizing the selected Hamiltonians satisfies the exact zero policy
on every ordered pair. No equality of proof fields or unrelated polygon data is required. -/
theorem realized_selectedPairData_zero_iff
    (D : FloerGeometry (form := form) L) (chosen : O → O → StripData form) (p : M)
    (hH : ∀ X Y, (D.pairData X Y).hamiltonian =
      (selectedPairData L chosen p X Y).hamiltonian) (X Y : O) :
    (∀ t x, (D.pairData X Y).hamiltonian (t, x) = 0) ↔ ¬ (L X ∩ L Y).Nonempty := by
  simp only [hH X Y]
  exact selectedStripData_zero_iff (chosen X Y) p (L X) (L Y)

variable {V E' : Type} [Fintype V] [Fintype E'] (G : Graph V E')
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- A fixed actual point of the graph's ambient sphere product, including the empty product. -/
def graphHamiltonianBasepoint : Dart E' → UnitSphere :=
  fun _ ↦ ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩

/-- On the actual four decorated graph labels, local Hamiltonian existence yields
simultaneous finite bases and nondegenerate endpoints with the exact reference J.
Self-pairs are explicitly included in `hlocal`; no coherent extension is inferred. -/
theorem exists_graph_nondegenerate_pairData
    (reference : Option V2.Label → Option V2.Label → StripData (sphereProductForm (Dart E')))
    (hlocal : ∀ X Y, (V2.decoratedLabels G X ∩ V2.decoratedLabels G Y).Nonempty →
      ∃ P : StripData (sphereProductForm (Dart E')),
        NondegenerateChordEndpoints
          (I₀ := graphBraneModel (V := V) (E := E') (V2.decoration X))
          (I₁ := graphBraneModel (V := V) (E := E') (V2.decoration Y)) P
          (graphBraneParam G φ (V2.decoration X)) (graphBraneParam G φ (V2.decoration Y))) :
    ∃ pairs : Option V2.Label → Option V2.Label → StripData (sphereProductForm (Dart E')),
      ∃ _fG : ∀ X Y, Fintype
          (HamiltonianChord (pairs X Y) (V2.decoratedLabels G X) (V2.decoratedLabels G Y)),
        (∀ X Y, (pairs X Y).complexStructure = (reference X Y).complexStructure) ∧
        (∀ X Y, NondegenerateChordEndpoints
          (I₀ := graphBraneModel (V := V) (E := E') (V2.decoration X))
          (I₁ := graphBraneModel (V := V) (E := E') (V2.decoration Y)) (pairs X Y)
          (graphBraneParam G φ (V2.decoration X)) (graphBraneParam G φ (V2.decoration Y))) ∧
        ∀ X Y, (∀ t x, (pairs X Y).hamiltonian (t, x) = 0) ↔
          ¬ (V2.decoratedLabels G X ∩ V2.decoratedLabels G Y).Nonempty := by
  have h := exists_nondegenerate_pairData_models
    (fun X ↦ graphBraneModel (V := V) (E := E') (V2.decoration X))
    (sphereProductForm_isSymplectic (Dart E')).isNondegenerate
    (fun X ↦ graphBraneParam G φ (V2.decoration X))
    (fun X ↦ (contMDiff_graphBraneParam G φ (V2.decoration X)).continuous)
    (graphHamiltonianBasepoint (E' := E')) reference (by
      intro X Y hXY
      apply hlocal X Y
      simpa only [range_graphBraneParam] using hXY)
  simpa only [range_graphBraneParam] using h

/-- Canonical compact parameters supply actual finite generator bases on this same D.
The only remaining geometric input is endpoint nondegeneracy for its actual pairs. -/
@[instance_reducible] def graphGeneratorBases_of_nondegenerate_parameters
    (D : FloerGeometry (form := sphereProductForm (Dart E')) (V2.decoratedLabels G))
    (hnd : ∀ X Y, NondegenerateChordEndpoints
      (I₀ := graphBraneModel (V := V) (E := E') (V2.decoration X))
      (I₁ := graphBraneModel (V := V) (E := E') (V2.decoration Y)) (D.pairData X Y)
      (graphBraneParam G φ (V2.decoration X)) (graphBraneParam G φ (V2.decoration Y))) :
    ∀ X Y, Fintype (D.Generators X Y) := by
  intro X Y
  have hf := finite_chords_of_nondegenerate_endpoints (D.pairData X Y)
    (sphereProductForm_isSymplectic (Dart E')).isNondegenerate
    (graphBraneParam G φ (V2.decoration X)) (graphBraneParam G φ (V2.decoration Y))
    (contMDiff_graphBraneParam G φ (V2.decoration X)).continuous
    (contMDiff_graphBraneParam G φ (V2.decoration Y)).continuous (hnd X Y)
  rw [range_graphBraneParam, range_graphBraneParam] at hf
  letI : Finite (D.Generators X Y) := hf
  exact Fintype.ofFinite _

/-- Equality of the realized Hamiltonians transfers nondegeneracy and generator bases
to the actual common D, without replacing any of its pair or polygon data. -/
@[instance_reducible] def graphGeneratorBases_of_realized_hamiltonians
    (D : FloerGeometry (form := sphereProductForm (Dart E')) (V2.decoratedLabels G))
    (pairs : Option V2.Label → Option V2.Label → StripData (sphereProductForm (Dart E')))
    (hnd : ∀ X Y, NondegenerateChordEndpoints
      (I₀ := graphBraneModel (V := V) (E := E') (V2.decoration X))
      (I₁ := graphBraneModel (V := V) (E := E') (V2.decoration Y)) (pairs X Y)
      (graphBraneParam G φ (V2.decoration X)) (graphBraneParam G φ (V2.decoration Y)))
    (hH : ∀ X Y, (D.pairData X Y).hamiltonian = (pairs X Y).hamiltonian) :
    ∀ X Y, Fintype (D.Generators X Y) :=
  graphGeneratorBases_of_nondegenerate_parameters G φ D fun X Y ↦
    (nondegenerateChordEndpoints_congr_hamiltonian _ _ (hH X Y) _ _).mpr (hnd X Y)

omit [Fintype V] in
/-- Realization of just the selected Hamiltonian suffices for the frozen disjoint-pair card.
This requires no equality of almost complex structures or proofs inside the strip datum. -/
theorem disjointPairHamiltonian_of_selected_hamiltonian
    (D : FloerGeometry (form := sphereProductForm (Dart E')) (V2.decoratedLabels G))
    (P : StripData (sphereProductForm (Dart E'))) (p : Dart E' → UnitSphere)
    (hH : (D.pairData (some .vertex) (some .edge)).hamiltonian =
      (selectedStripData P p G.vertexConstraint (Graph.edgeConstraint E')).hamiltonian) :
    DisjointPairHamiltonian G D := by
  intro hdisjoint t x
  rw [hH]
  exact (selectedStripData_zero_iff P p G.vertexConstraint
    (Graph.edgeConstraint E')).mpr hdisjoint t x

end JainFirst.Floer.V4
