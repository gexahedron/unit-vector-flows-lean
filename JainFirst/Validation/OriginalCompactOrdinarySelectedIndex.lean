module

public import JainFirst.Validation.OriginalCompactCompletedPhysicalTransfer
public import JainFirst.Validation.OriginalCompactAutonomousNamedComparator
public import JainFirst.Unconditional.SelectedSection.Main
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetSelectedEnds
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactCases
import all JainFirst.Unconditional.ContinuationWeight.Interfaces
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Unconditional.SelectedSection.Main
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians

/-!
Ordinary autonomous levels at nonempty stages. For the torus comparison
take the stage to be the original inserted edge set. Both spectral
certificates and the jets are read from the one original weight packet;
the indexed derivative is that of the retained section, not the
auxiliary zero-parameter family chart.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.SelectedSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationWeight JainFirst.Unconditional.ContinuationNearbyCoordinates
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex
local notation "VertexModel" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

attribute [local instance] matchedKeptOSameCentreLpFour matchedCentreFeatureFinite

/-- All solutions, with the original input and output and the derivative
of the very same selected weighted chart. The protected empty stage is
not included in this assertion. -/
theorem ordinary_nonempty_physical_index
    {a : D → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hOrd : OrdinaryStageAllStagesAdmissible G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o)
    (fam : AdmissibleContinuationFamily (ContinuationData.ofStripData (P.data s))
      (P.data s) (P.data s) univ univ)
    (hfam : fam.data 0 = ContinuationData.ofStripData (P.data s)) :
    let C := selectedSection G φ P hOrd.1 hs u
    C.linearization.IsFredholm ∧
    HasIndex Vertex (nativeStageBrane s) (P.data s) (P.data s) i.val o.val u.map
      (fderiv ℝ C.chart.sectionMap 0).index := by
  let C := selectedSection G φ P hOrd.1 hs u
  have hh : HeightStage G s :=
    (ordinaryStage_is_base_or_height_of_chord G φ P s i).resolve_left hs
  obtain ⟨_,hp,hSp⟩ :=
    ordinaryCompactSpectra_at_retainedWeight G φ P hOrd s (Or.inr hh) i
  obtain ⟨_,hm,hSm⟩ :=
    ordinaryCompactSpectra_at_retainedWeight G φ P hOrd s (Or.inr hh) o
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (nativeStageBrane s).model.Boundaryless := inferInstanceAs (nativeStageModel s).Boundaryless
  let _ : IsManifold (nativeStageBrane s).model ∞ (nativeStageBrane s).carrier := (nativeStageBrane_valid s).1
  obtain ⟨_,S,L,hMap,hLower,hUpper,hState,hFred,hCal,⟨R⟩⟩ :=
    compact_autonomous_named_comparator (E := E) Vertex (nativeStageBrane s)
      (Floer.V4.graphBranes_valid G φ _).2.1 (nativeStageBrane_valid s).2.1
      fam hfam (graphBranes_support G φ Floer.V2.Label.vertex) (nativeStageBrane_support s)
      u hp hm hSp hSm (ordinaryEndpointEndJets G φ P s hOrd)
  obtain ⟨hF,hI,hIndex,hD⟩ :=
    completed_physical_calibrated_index G φ C (P.height s hh)
      (S := S) (L := L) R hMap hLower hUpper hState hFred hCal
  refine ⟨hF,?_⟩
  change HasIndex Vertex (nativeStageBrane s) (P.data s) (P.data s) i.val o.val u.map
    (fderiv ℝ C.chart.sectionMap 0).index
  rw [hD, ← hI]
  exact hIndex

/-- info: 'JainFirst.Unconditional.SelectedSection.ordinary_nonempty_physical_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinary_nonempty_physical_index

end JainFirst.Unconditional.SelectedSection
