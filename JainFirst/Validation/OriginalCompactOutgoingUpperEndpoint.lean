module

public import JainFirst.Validation.OriginalCompactOutgoingUpperSpectral
public import JainFirst.Validation.OriginalCompactOutgoingUpperJets
public import JainFirst.Pairwise.OutgoingPhysicalPair
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactCases
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetEndpointContract
import all JainFirst.Pairwise.OutgoingPhysicalPair
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Pairwise.UpperHamiltonianChord
import all JainFirst.Pairwise.HamiltonianImageStripData
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Unconditional.ContinuationWeight.Interfaces
import all JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral
import all JainFirst.Unconditional.ContinuationNearbyCoordinates.JetEndpointContract

/-! Read back both signed estimates on the actual named compact outgoing brane.
There is no identification with the selected cylindrical Hamiltonian. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Validation.OriginalCompactOutgoingUpper

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.V4.UpperTransport
open JainFirst.NativeInterface JainFirst.NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.GraphCoefficients
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Unconditional.ContinuationWeight JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationNearbyCoordinates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (edge : E) (s : Finset E)
  {a : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL)

local notation "S" => insert edge s
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "X" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "Y" => nativeTraceEndStageBrane hR hsmall edge (S, true)
local notation "O" => P.data S
local notation "A" => outgoingIsotopy hR hsmall edge O
local notation "B" => upperFrameData A O hσ

/-- Equality of branes, not merely a match of their supports. -/
theorem outgoing_upper_brane :
    chordFinalLowerBrane A (nativeStageBrane S) = Y := by
  have he : chordFlow A 0 1 = nativeTraceEdgeEndMap hR hsmall edge := by
    funext x
    exact (outgoingIsotopy_flow hR hsmall edge O 1 x).trans
      (nativeTraceEdgeEndHomotopy_one hR hsmall edge x)
  exact congrArg (fun f : (Dart E → UnitSphere) → (Dart E → UnitSphere) ↦
    ({ nativeStageBrane S with embedding := f ∘ (nativeStageBrane S).embedding } :
      BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere))) he

/-- At the original weight, every transported chord has its original entire path
and gap. Both signed all-order rates are supplied on any matching actual collar. -/
theorem outgoing_upper_spectra_and_jets {δ : ℝ}
    (hOrd : OrdinaryStageAllStagesAdmissible G φ P δ) :
    (∀ g' : HamiltonianChord B G.vertexConstraint (Y).support,
      ∃ g : mixedStageChord G O S,
        (∀ t : ChordInterval, g'.val t = chordFlow A 0 t.val (g.val t)) ∧
        ∃ gap : ℝ, AdmissibleWeight δ gap ∧
          EndSpectralRealization O X (nativeStageBrane S) (chordFlow O 0) g gap ∧
          EndSpectralRealization B X Y (chordFlow B 0) g' gap) ∧
    EndpointEndJets B G.vertexConstraint (Y).support δ := by
  have hBr := outgoing_upper_brane G φ hR hsmall edge s P
  have hU : (Y).support = chordFlow A 0 1 '' edgeStage S := by
    rw [← hBr]
    exact (chordFinalLowerBrane_support A (nativeStageBrane S)).trans
      (congrArg (chordFinalLower A) (nativeStageBrane_support S))
  have hOld (g' : HamiltonianChord B G.vertexConstraint (Y).support) :
      ∃ g : mixedStageChord G O S,
        (∀ t : ChordInterval, g'.val t = chordFlow A 0 t.val (g.val t)) ∧
        OrdinaryStageFinalFrameAdmissible G φ P S δ := by
    let gA : HamiltonianChord B G.vertexConstraint (chordFlow A 0 1 '' edgeStage S) :=
      ⟨g'.val, g'.property.1, hU ▸ g'.property.2.1, g'.property.2.2⟩
    let g : mixedStageChord G O S := (upperChordEquiv A O hσ).symm gA
    have hh : HeightStage G S :=
      (ordinaryStage_is_base_or_height_of_chord G φ P S g).resolve_left (by simp)
    refine ⟨g, ?_, hOrd.2.2.2.2 S hh⟩
    intro t
    change gA.val t = _
    rw [← upperChordEquiv_apply A O hσ g t]
    unfold g
    rw [Equiv.apply_symm_apply]
  constructor
  · intro g'
    obtain ⟨g, hpath, hs⟩ := hOld g'
    obtain ⟨gap, hδ, hSpec, _⟩ := hs.2.1 g
    refine ⟨g, hpath, gap, hδ, hSpec, ?_⟩
    have h := endSpectralRealization_upperFrameData A O hσ X (nativeStageBrane S)
      ((contMDiff_nativeStageParam S).mdifferentiable (by simp)) g g' hpath hSpec
    rw [hBr] at h
    exact h
  · intro K lower upper input output out s₀ hExact hLow hUp u g' hg
    obtain ⟨g, hpath, hs⟩ := hOld g'
    obtain ⟨p, q, hp, hq, W, hδW⟩ := hs.2.2 g out
    let _ : (X).model.Boundaryless :=
      inferInstanceAs (ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))).Boundaryless
    let _ : IsManifold (X).model ∞ (X).carrier :=
      (graphBranes_valid G φ JainFirst.Floer.V2.Label.vertex).1
    let _ : (nativeStageBrane S).model.Boundaryless := inferInstanceAs (nativeStageModel S).Boundaryless
    let _ : IsManifold (nativeStageBrane S).model ∞ (nativeStageBrane S).carrier :=
      (nativeStageBrane_valid S).1
    exact ⟨W.rate, W.rate_pos, hδW, upperFrameData_endJets_of_ordinary_witness A O hσ
      (lower := X) (upper := nativeStageBrane S) hU
      (graphBranes_support G φ JainFirst.Floer.V2.Label.vertex) (nativeStageBrane_support S)
      (graphBranes_valid G φ JainFirst.Floer.V2.Label.vertex).2.1 (nativeStageBrane_valid S).2.1
      out hExact hLow hUp u g g' hpath hg hp hq W⟩

/-- info: 'JainFirst.Validation.OriginalCompactOutgoingUpper.outgoing_upper_brane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoing_upper_brane

/-- info: 'JainFirst.Validation.OriginalCompactOutgoingUpper.outgoing_upper_spectra_and_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoing_upper_spectra_and_jets

end JainFirst.Validation.OriginalCompactOutgoingUpper
