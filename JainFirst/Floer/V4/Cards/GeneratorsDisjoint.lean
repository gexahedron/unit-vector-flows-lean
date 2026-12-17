module

public import JainFirst.Floer.V4.GraphCountConstruction
public import JainFirst.Floer.UnperturbedChords
import all JainFirst.Floer.V4.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.Strip

/-!
# The disjoint-pair Hamiltonian prescription

Disjoint supports allow zero Hamiltonian and have no actual chords. On an overlapping
pair, adding a spatial constant normalizes the Hamiltonian to have value one at one
specified time and point. This changes neither its vector field nor its actual chords.
Thus pair data can satisfy the stronger policy: identically zero exactly for disjoint
supports, while retaining every supplied finiteness result on overlapping pairs.

This is a construction of pair data, not coherent polygon data. The final theorem is
about a fixed common `D` whose vertex/edge pair is the prescribed pair. Extending the
chosen pairs to a single Seidel-consistent datum remains a separate obligation.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Zero the Hamiltonian while keeping the chosen time-dependent complex structure. -/
def zeroStripHamiltonian (P : StripData form) : StripData form :=
  { P with hamiltonian := 0 }

/-- Add a spatial constant so that the Hamiltonian equals one at time zero and `p`. -/
def normalizedStripHamiltonian (P : StripData form) (p : M) : StripData form :=
  { P with hamiltonian :=
      ⟨fun z ↦ P.hamiltonian z + (1 - P.hamiltonian (0, p)),
        P.hamiltonian.contMDiff.add contMDiff_const⟩ }

/-- The normalization has a certified nonzero value and hence is not identically zero. -/
@[simp] theorem normalizedStripHamiltonian_at (P : StripData form) (p : M) :
    (normalizedStripHamiltonian P p).hamiltonian (0, p) = 1 := by
  change P.hamiltonian (0, p) + (1 - P.hamiltonian (0, p)) = 1
  ring

/-- The normalization changes no Hamiltonian vector field, at any real time. -/
theorem normalizedStripHamiltonian_vectorField (P : StripData form) (p : M) (t : ℝ) :
    form.hamiltonianVectorField
      (fun x ↦ (normalizedStripHamiltonian P p).hamiltonian (t, x)) =
        form.hamiltonianVectorField (fun x ↦ P.hamiltonian (t, x)) :=
  form.hamiltonianVectorField_add_const _ _

/-- The normalized pair has precisely the same actual chord maps. -/
def normalizedStripHamiltonian_chordEquiv (P : StripData form) (p : M) (L₀ L₁ : Set M) :
    HamiltonianChord (normalizedStripHamiltonian P p) L₀ L₁ ≃
      HamiltonianChord P L₀ L₁ where
  toFun g := ⟨g.val, g.property.1, g.property.2.1, g.property.2.2.1, fun t ht ↦ by
    simpa only [normalizedStripHamiltonian_vectorField] using g.property.2.2.2 t ht⟩
  invFun g := ⟨g.val, g.property.1, g.property.2.1, g.property.2.2.1, fun t ht ↦ by
    simpa only [normalizedStripHamiltonian_vectorField] using g.property.2.2.2 t ht⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- With zero Hamiltonian and disjoint supports there are no actual chords. -/
theorem isEmpty_chords_of_zero_of_disjoint (P : StripData form) {L₀ L₁ : Set M}
    (hzero : ∀ t x, P.hamiltonian (t, x) = 0) (hdisjoint : ¬ (L₀ ∩ L₁).Nonempty) :
    IsEmpty (HamiltonianChord P L₀ L₁) :=
  ⟨fun g ↦ hdisjoint ((nonempty_chord_iff_of_zero_hamiltonian hzero).mp ⟨g⟩)⟩

/-- Select zero exactly on disjoint supports, and normalize the supplied pair otherwise. -/
def selectedStripData (P : StripData form) (p : M) (L₀ L₁ : Set M) : StripData form := by
  classical
  exact if (L₀ ∩ L₁).Nonempty then normalizedStripHamiltonian P p
    else zeroStripHamiltonian P

/-- The selected Hamiltonian vanishes identically if and only if the supports are disjoint.
The equality concerns every real time and every ambient point. -/
theorem selectedStripData_zero_iff (P : StripData form) (p : M) (L₀ L₁ : Set M) :
    (∀ t x, (selectedStripData P p L₀ L₁).hamiltonian (t, x) = 0) ↔
      ¬ (L₀ ∩ L₁).Nonempty := by
  classical
  constructor
  · intro hz h
    have he := hz 0 p
    rw [selectedStripData, ite_eq_left h, normalizedStripHamiltonian_at] at he
    exact one_ne_zero he
  · intro h t x
    simp [selectedStripData, h, zeroStripHamiltonian]

/-- The disjoint case of the selector has no generators, so every chordwise condition
in that case is vacuous. No transversality theorem is needed for an empty set. -/
theorem isEmpty_selectedStripData (P : StripData form) (p : M) {L₀ L₁ : Set M}
    (hdisjoint : ¬ (L₀ ∩ L₁).Nonempty) :
    IsEmpty (HamiltonianChord (selectedStripData P p L₀ L₁) L₀ L₁) :=
  isEmpty_chords_of_zero_of_disjoint _
    ((selectedStripData_zero_iff P p L₀ L₁).mpr hdisjoint) hdisjoint

/-- On an overlapping pair the selector retains precisely the supplied actual chords. -/
def selectedStripData_chordEquiv (P : StripData form) (p : M) {L₀ L₁ : Set M}
    (hoverlap : (L₀ ∩ L₁).Nonempty) :
    HamiltonianChord (selectedStripData P p L₀ L₁) L₀ L₁ ≃
      HamiltonianChord P L₀ L₁ := by
  classical
  simpa only [selectedStripData, ite_eq_left hoverlap] using
    normalizedStripHamiltonian_chordEquiv P p L₀ L₁

/-- Finiteness on overlapping pairs suffices for finiteness of every selected pair.
The disjoint case is proved empty rather than given a fabricated finite instance. -/
theorem finite_selectedStripData (P : StripData form) (p : M) (L₀ L₁ : Set M)
    (hfinite : (L₀ ∩ L₁).Nonempty → Finite (HamiltonianChord P L₀ L₁)) :
    Finite (HamiltonianChord (selectedStripData P p L₀ L₁) L₀ L₁) := by
  by_cases h : (L₀ ∩ L₁).Nonempty
  · let := hfinite h
    exact Finite.of_equiv (HamiltonianChord P L₀ L₁)
      (selectedStripData_chordEquiv P p h).symm
  · let := isEmpty_selectedStripData P p h
    infer_instance

variable {O : Type} (L : O → Set M) (pairs : O → O → StripData form) (p : M)

/-- The pair prescription is simultaneous for all ordered labels. -/
def selectedPairData (X Y : O) : StripData form :=
  selectedStripData (pairs X Y) p (L X) (L Y)

/-- Construct the actual finite chord bases of the selected family from the explicit
finiteness input on overlapping pairs. Polygon extension is not asserted here. -/
@[instance_reducible] def selectedPairGenerators
    (hfinite : ∀ X Y, (L X ∩ L Y).Nonempty →
      Finite (HamiltonianChord (pairs X Y) (L X) (L Y))) (X Y : O) :
    Fintype (HamiltonianChord (selectedPairData L pairs p X Y) (L X) (L Y)) := by
  letI : Finite (HamiltonianChord (selectedPairData L pairs p X Y) (L X) (L Y)) :=
    finite_selectedStripData (pairs X Y) p (L X) (L Y) (hfinite X Y)
  exact Fintype.ofFinite _

variable {V E' : Type} [Fintype E'] (G : Graph V E')
  (D : FloerGeometry (form := sphereProductForm (Dart E')) (V2.decoratedLabels G))

/-- A fixed common datum satisfying the selected vertex/edge pair prescription satisfies
the frozen disjoint-pair card. Coherent extension to that same datum is an explicit premise. -/
theorem disjointPairHamiltonian_of_selected_pair
    (P : StripData (sphereProductForm (Dart E'))) (p : Dart E' → UnitSphere)
    (hpair : D.pairData (some .vertex) (some .edge) =
      selectedStripData P p G.vertexConstraint (Graph.edgeConstraint E')) :
    DisjointPairHamiltonian G D := by
  intro hdisjoint t x
  rw [hpair]
  exact (selectedStripData_zero_iff P p G.vertexConstraint
    (Graph.edgeConstraint E')).mpr hdisjoint t x

/-- On a disjoint graph pair, the disjoint-pair card makes the actual common datum's
vertex/edge generator type empty. -/
theorem isEmpty_vertexEdge_generators (hzero : DisjointPairHamiltonian G D)
    (hdisjoint : ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E').Nonempty) :
    IsEmpty (D.Generators (some .vertex) (some .edge)) :=
  isEmpty_chords_of_zero_of_disjoint _ (hzero hdisjoint) hdisjoint

end JainFirst.Floer.V4
