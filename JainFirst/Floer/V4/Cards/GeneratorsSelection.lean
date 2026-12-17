module

public import JainFirst.Floer.V4.Cards.GeneratorsNondegenerate
public import JainFirst.Floer.V4.Cards.GeneratorsDisjoint
import all JainFirst.Floer.V4.Cards.GeneratorsNondegenerate
import all JainFirst.Floer.V4.Cards.GeneratorsDisjoint
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Simultaneous selection of nondegenerate pair data

The spatial-constant normalization preserves the actual flow, hence the linearized
endpoint equation. A selected disjoint pair has no endpoint solutions, so its
nondegeneracy assertion is vacuous. Consequently local existence of nondegenerate
Hamiltonians on overlapping pairs suffices for simultaneous pair data, finite actual
chord bases, and the zero-if-and-only-if-disjoint policy on every ordered pair.

Local Hamiltonian transversality is an explicit open premise of the selection theorem.
Coherent polygon extension is not asserted. Thus the selected pair family is data to
be used by the common construction, not a private substitute for its fixed datum.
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

/-- Spatial-constant normalization preserves the actual flow for all real times. -/
theorem normalizedStripHamiltonian_chordFlow (P : StripData form) (p : M)
    (s t : ℝ) (q : M) :
    chordFlow (normalizedStripHamiltonian P p) s t q = chordFlow P s t q := by
  have hv : chordVectorField (normalizedStripHamiltonian P p) = chordVectorField P := by
    funext r x
    exact congrFun (normalizedStripHamiltonian_vectorField P p r) x
  unfold chordFlow
  rw [hv]

/-- The selector changes only Hamiltonians, retaining the reference complex structure
family exactly, and hence retaining any boundary collar restrictions on that family. -/
theorem selectedStripData_complexStructure (P : StripData form) (p : M) (L₀ L₁ : Set M) :
    (selectedStripData P p L₀ L₁).complexStructure = P.complexStructure := by
  classical
  unfold selectedStripData
  split_ifs <;> rfl

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
  {E₀ H₀ E₁ H₁ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [ChartedSpace H₀ A]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [ChartedSpace H₁ B]

/-- The zero-kernel condition for the actual endpoint equation is unchanged by the
spatial-constant normalization, since its time-one map is unchanged. -/
theorem normalizedStripHamiltonian_nondegenerate_iff (P : StripData form) (p : M)
    (i₀ : A → M) (i₁ : B → M) :
    NondegenerateChordEndpoints (I₀ := I₀) (I₁ := I₁)
        (normalizedStripHamiltonian P p) i₀ i₁ ↔
      NondegenerateChordEndpoints (I₀ := I₀) (I₁ := I₁) P i₀ i₁ := by
  have hd (q : A × B) :
      chordEndpointDifference (normalizedStripHamiltonian P p) i₀ i₁ q =
        chordEndpointDifference P i₀ i₁ q := by
    funext r
    unfold chordEndpointDifference
    rw [normalizedStripHamiltonian_chordFlow]
  have he : chordEndpointDifference (normalizedStripHamiltonian P p) i₀ i₁ =
      chordEndpointDifference P i₀ i₁ := funext hd
  unfold NondegenerateChordEndpoints
  rw [he]
  simp only [chordEndpointPairs, normalizedStripHamiltonian_chordFlow]

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M]

/-- The selected pair is nondegenerate if its supplied overlapping case is nondegenerate.
On a disjoint pair an endpoint solution would construct a forbidden actual chord. -/
theorem selectedStripData_nondegenerate (P : StripData form) (hform : form.IsNondegenerate)
    (p : M) (i₀ : A → M) (i₁ : B → M)
    (hnd : (range i₀ ∩ range i₁).Nonempty →
      NondegenerateChordEndpoints (I₀ := I₀) (I₁ := I₁) P i₀ i₁) :
    NondegenerateChordEndpoints (I₀ := I₀) (I₁ := I₁)
      (selectedStripData P p (range i₀) (range i₁)) i₀ i₁ := by
  classical
  by_cases h : (range i₀ ∩ range i₁).Nonempty
  · rw [selectedStripData, ite_eq_left h]
    exact (normalizedStripHamiltonian_nondegenerate_iff P p i₀ i₁).mpr (hnd h)
  · intro q hq
    let := isEmpty_selectedStripData P p h
    exact (isEmptyElim (chordOfInitialPoint
      (selectedStripData P p (range i₀) (range i₁)) hform
      (L₀ := range i₀) (L₁ := range i₁)
      ⟨i₀ q.1, ⟨q.1, rfl⟩, q.2, hq.symm⟩))

/-- Local nondegenerate Hamiltonian existence on overlapping supports gives simultaneous
pair choices, actual finite chord bases, and the prescribed exact zero policy. The
local existence premise and compact boundary parametrizations remain explicit inputs;
no coherent extension to polygon data is inferred. -/
theorem exists_nondegenerate_pairData
    {O : Type} {F H' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
    {C : O → Type} [∀ X, TopologicalSpace (C X)] [∀ X, ChartedSpace H' (C X)]
    [∀ X, CompactSpace (C X)] (hform : form.IsNondegenerate)
    (i : ∀ X, C X → M) (hi : ∀ X, Continuous (i X)) (p : M)
    (reference : O → O → StripData form)
    (hlocal : ∀ X Y, (range (i X) ∩ range (i Y)).Nonempty →
      ∃ P : StripData form, P.complexStructure = (reference X Y).complexStructure ∧
        NondegenerateChordEndpoints (I₀ := I') (I₁ := I') P (i X) (i Y)) :
    ∃ pairs : O → O → StripData form,
      ∃ _fG : ∀ X Y, Fintype (HamiltonianChord (pairs X Y) (range (i X)) (range (i Y))),
        (∀ X Y, (pairs X Y).complexStructure = (reference X Y).complexStructure) ∧
        (∀ X Y, NondegenerateChordEndpoints (I₀ := I') (I₁ := I')
          (pairs X Y) (i X) (i Y)) ∧
        ∀ X Y, (∀ t x, (pairs X Y).hamiltonian (t, x) = 0) ↔
          ¬ (range (i X) ∩ range (i Y)).Nonempty := by
  classical
  have hex : ∀ X Y, ∃ P : StripData form,
      P.complexStructure = (reference X Y).complexStructure ∧
      ((range (i X) ∩ range (i Y)).Nonempty →
        NondegenerateChordEndpoints (I₀ := I') (I₁ := I') P (i X) (i Y)) := by
    intro X Y
    by_cases h : (range (i X) ∩ range (i Y)).Nonempty
    · obtain ⟨P, hJ, hP⟩ := hlocal X Y h
      exact ⟨P, hJ, fun _ ↦ hP⟩
    · exact ⟨reference X Y, rfl, fun hh ↦ (h hh).elim⟩
  choose chosen hJ hchosen using hex
  let pairs : O → O → StripData form :=
    selectedPairData (fun X ↦ range (i X)) chosen p
  have hnd (X Y : O) : NondegenerateChordEndpoints (I₀ := I') (I₁ := I')
      (pairs X Y) (i X) (i Y) :=
    selectedStripData_nondegenerate (chosen X Y) hform p (i X) (i Y) (hchosen X Y)
  have hf (X Y : O) :
      Finite (HamiltonianChord (pairs X Y) (range (i X)) (range (i Y))) :=
    finite_chords_of_nondegenerate_endpoints (pairs X Y) hform
      (i X) (i Y) (hi X) (hi Y) (hnd X Y)
  refine ⟨pairs, fun X Y ↦ @Fintype.ofFinite _ (hf X Y), ?_, hnd, ?_⟩
  · intro X Y
    exact (selectedStripData_complexStructure (chosen X Y) p
      (range (i X)) (range (i Y))).trans (hJ X Y)
  · intro X Y
    exact selectedStripData_zero_iff (chosen X Y) p (range (i X)) (range (i Y))

end JainFirst.Floer.V4
