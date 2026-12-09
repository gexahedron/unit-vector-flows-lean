module

public import JainFirst.Unconditional.OrdinaryStage.Interfaces
public import JainFirst.Pairwise.GraphNativeCount
public import JainFirst.Pairwise.TrineHeightChords
public import JainFirst.Pairwise.NativeLabelEquiv
public import JainFirst.Pairwise.GraphEndpoint
public import JainFirst.Floer.V4.Cards.GeneratorsDisjoint

/-!
# Ordinary stage data: finiteness of the chord carriers

Action `ordinary-stage-data--chord-finiteness`: for every member `P` of the class
`OrdinaryStageFamily G φ a F aL` and every stage `s`, the complete actual chord carrier
`HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s)` is finite.

The three branches of the class are treated separately, each from the data of the same member:

* the empty stage is the literal vertex product of the selected local datum `F.data aL`; its
  chords are products of local chords (`finite_nativeBase_chords`), and the local carrier is the
  explicit four-element carrier of the first-sphere height (`prescribedHeightChordEquiv`);
* a height stage has literally the Hamiltonian of `mixedStageRoundData a`, so it has the same chord
  carrier (`mixedStageCompatibleCore_chord_eq`); that carrier is finite by the finite-generators
  theorem `finite_chords_of_nondegenerate_endpoints` applied to the endpoint certificate
  `P.axes_generic s`;
* the full stage with disjoint final supports has zero Hamiltonian, so it has no chords at all.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional.OrdinaryStage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))

/-- The actual local chord carrier of the selected local datum, with the retained native boundary
labels, is finite: it is the four-element carrier of the first-sphere height. -/
theorem finite_localNativeChords (hε : 0 < ε) (hπ : ε < Real.pi) :
    Finite (HamiltonianChord (F.data aL) (NativeTorusWeights.nativeLabels false)
      (NativeTorusWeights.nativeLabels true)) :=
  Finite.of_equiv _
    ((TrineAmbient.prescribedHeightChordEquiv (F.data aL) ε (F.height aL) hε hπ).trans
      TrineAmbient.nativeLabelChordEquiv)

variable {G φ a F aL}

/-- The empty stage of every member: the vertex product of the selected local datum has a finite
chord carrier. -/
theorem finite_chords_base (P : OrdinaryStageFamily G φ a F aL) :
    Finite (HamiltonianChord (P.data ∅) G.vertexConstraint (edgeStage (∅ : Finset E))) := by
  rw [P.base]
  exact @GraphCoefficients.finite_nativeBase_chords V E _ _ G φ (fun _ ↦ F.data aL)
    (GraphCoefficients.vertexProductStripData G φ (fun _ ↦ F.data aL)) 0
    (fun t x ↦ by rw [GraphCoefficients.vertexProductStripData_hamiltonian, zero_add])
    (fun _ ↦ finite_localNativeChords F aL P.local_pos P.local_lt_pi)

/-- A height stage of every member: its chord carrier is the chord carrier of
`mixedStageRoundData a`, which is finite by the endpoint certificate of the generic axes. -/
theorem finite_chords_height (P : OrdinaryStageFamily G φ a F aL) {s : Finset E}
    (hs : HeightStage G s) :
    Finite (HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s)) := by
  have hfin := finite_chords_of_nondegenerate_endpoints (I₀ := Iᵥ) (I₁ := nativeStageModel s)
    (mixedStageRoundData a) hω (vertexBraneParam G φ) (nativeStageParam s)
    (contMDiff_vertexBraneParam G φ).continuous (contMDiff_nativeStageParam s).continuous
    (P.axes_generic s)
  rw [range_vertexBraneParam G φ, range_nativeStageParam s] at hfin
  change Finite (mixedStageChord G (P.data s) s)
  rw [mixedStageCompatibleCore_chord_eq G a (P.height s hs) s]
  exact hfin

/-- The full stage with disjoint final supports: zero Hamiltonian and disjoint supports leave no
chord at all. -/
theorem isEmpty_chords_final (P : OrdinaryStageFamily G φ a F aL) (hd : FinalDisjoint G) :
    IsEmpty (HamiltonianChord (P.data Finset.univ) G.vertexConstraint
      (edgeStage (Finset.univ : Finset E))) := by
  refine isEmpty_chords_of_zero_of_disjoint (P.data Finset.univ) (P.final_zero hd) ?_
  rw [edgeStage_univ]
  exact hd

variable (G φ a F aL)

/-- Action `ordinary-stage-data--chord-finiteness`: every stage of every member of the class has a
finite complete chord carrier. -/
theorem chordFiniteness : ChordFiniteness G φ a F aL := by
  intro P s
  by_cases h0 : s = ∅
  · subst h0
    exact finite_chords_base P
  · by_cases hf : s = Finset.univ ∧ FinalDisjoint G
    · obtain ⟨rfl, hd⟩ := hf
      have := isEmpty_chords_final P hd
      infer_instance
    · exact finite_chords_height P ⟨h0, hf⟩

end JainFirst.Unconditional.OrdinaryStage
