module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactActual
public import JainFirst.Unconditional.ContinuationWeight.Interfaces
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Unconditional.ContinuationWeight.Interfaces

/-! Read the retained compact spectra for the actual full physical and
zero-Hamiltonian final-time chords. A literal final-frame identity-flow
realization can enter the compact route without changing its spectral
witness, because that datum's actual Hamiltonian flow is the identity. -/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationWeight
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Pairwise.NativeCylindricalReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option Elab.async false

section Identity

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}

omit [CompactSpace M] in
theorem compactSpectral_of_identityFlow
    (P : StripData form) (hω : form.IsNondegenerate) (hZero : ∀ t y, P.hamiltonian (t,y) = 0)
    {L₀ L₁ : Set M} (g : HamiltonianChord P L₀ L₁) (lower upper : BraneData I M) {gap : ℝ}
    (hSpec : EndSpectralRealization P lower upper (fun _ x ↦ x) g gap) :
    EndSpectralRealization P lower upper (chordFlow P 0) g gap := by
  have hFlow : chordFlow P 0 = fun _ x ↦ x := by
    funext t x
    apply timeDependentFlowOf_eq_self_of_forall_eq_zero
      ((chordVectorField_smooth P hω).of_le (by simp))
    intro u
    have hu : (fun y ↦ P.hamiltonian (u,y)) = fun _ ↦ (0 : ℝ) := funext (hZero u)
    simp only [chordVectorField, hu, SmoothTwoForm.hamiltonianVectorField_const]
    rfl
  rw [hFlow]
  exact hSpec

end Identity

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "σ" => sphereProductForm D
local notation "Sph" => D → UnitSphere
local notation "Iₛ" => sphereProductModel D
local notation "hσ" => sphereProductForm_isSymplectic D

/-- The selected common weight gives physical spectral data for a chord
of the actual ordinary member, including the empty-stage product. -/
theorem ordinaryCompactSpectra_at_retainedWeight
    {a : D → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (h : OrdinaryStageAllStagesAdmissible G φ P δ)
    (s : Finset E) (hs : s = ∅ ∨ HeightStage G s) (g : mixedStageChord G (P.data s) s) :
    ∃ gap, AdmissibleWeight δ gap ∧ EndSpectralRealization (P.data s) B₀ (nativeStageBrane s)
      (chordFlow (P.data s) 0) g gap := by
  rcases hs with rfl | hs
  · exact h.2.2.1 g
  · obtain ⟨gap,hGap,hPhys,_⟩ := (h.2.2.2.2 s hs).2.1 g
    exact ⟨gap,hGap,hPhys⟩

/-- The selected common weight gives the same end gap after passing to
the literal ordinary final-time chord, including the empty-stage product. -/
theorem ordinaryFinalCompactSpectra_at_retainedWeight
    {a : D → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (h : OrdinaryStageAllStagesAdmissible G φ P δ)
    (s : Finset E) (hs : s = ∅ ∨ HeightStage G s) (g : mixedStageChord G (P.data s) s) :
    let A := P.data s
    let A' := chordFinalFrameData A (hσ)
    ∃ gap, AdmissibleWeight δ gap ∧ EndSpectralRealization A'
      (chordFinalLowerBrane A B₀) (nativeStageBrane s) (chordFlow A' 0)
      (chordFinalFrameChord A (hσ) g) gap := by
  let A := P.data s
  let A' := chordFinalFrameData A (hσ)
  have hFin : OrdinaryStageFinalFrameAdmissible G φ P s δ := by
    rcases hs with rfl | hs
    · exact h.2.2.2.1
    · exact h.2.2.2.2 s hs
  obtain ⟨gap,hGap,_,hEnd⟩ := hFin.2.1 g
  have hZero : ∀ t x, A'.hamiltonian (t,x) = 0 := by
    intro t x
    rfl
  exact ⟨gap,hGap,compactSpectral_of_identityFlow A' (hσ).isNondegenerate hZero
    (chordFinalFrameChord A (hσ) g) _ _ hEnd⟩

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.ordinaryCompactSpectra_at_retainedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinaryCompactSpectra_at_retainedWeight

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
