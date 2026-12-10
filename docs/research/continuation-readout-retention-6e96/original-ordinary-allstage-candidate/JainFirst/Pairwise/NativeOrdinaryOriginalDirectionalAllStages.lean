module

public import JainFirst.Pairwise.NativeOrdinaryOriginalDirectional
public import JainFirst.Pairwise.NativeBaseStageRetainedExteriorInverse
public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseBaseRank
public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseDirectionalRankCommon

/-!
# Directional operators on the original ordinary chart at every stage

UNCOMPILED RESEARCH CANDIDATE.

The empty-stage reference retains its certified frame at construction.
Its compact first-jet background needs only the positive base-strip decay
rate; that rate is not substituted for the original source weight.
Actual variable-frame conjugacy then transfers Fredholmness to the supplied
original C. The original C and its weight, trace planes and Hamiltonian remain
the inputs to every directional operator and right inverse below.

The base cap is the existing retained initial-selection conclusion of
selectedWeightOrder_with_originalPacket_baseModels, also retained by
selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices.
StageWeight alone deliberately says nothing about the empty stage, so the
cap inequality is kept explicit. It is not inferred for an arbitrary weaker
old choice, and no new F, aL or weight is selected here.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageGluing.RightInverse
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior
open JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeBaseStageRetained

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Construct a certified auxiliary base section at the supplied positive
weight. The independent positive tail rate only constructs its bounded
background; the completed source still has exactly weight δ. -/
theorem exists_certifiedBaseOrdinary_referenceSection
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {a : Dart E → Vec3} {ε cap δ : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) (hδ : 0 < δ)
    (hcap : BaseModelWeightCap G φ ε cap)
    {i o : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) i o)
    (axes : Dart E → Vec3)
    (hH : (P.data ∅).hamiltonian = (mixedStageRoundData axes).hamiltonian) :
    ∃ C : CompletedPhysicalSection G φ axes u δ,
      ∀ d : Dart E, SphereStripCertifiedTails
        (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes) d)
        (C.frame.coords d).matrix := by
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let w := m.straightened axes
  obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified w (m.straightened_smooth axes)
  obtain ⟨κ, hκ, hTails⟩ := exists_baseStrip_normalizedEnd_tails G φ P
  have hStraight : w = chordFlowStraightenedMap
      (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u :=
    MixedStageCompatibleCoreMap.straightened_ofStrip_eq axes hH u
  have hEnd (positive : Bool) :
      ∃ (p : Dart E → UnitSphere)
        (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
          𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
          (Dart E → EuclideanSpace ℝ (Fin 2)) ∞),
        (∀ t, w (if positive then chordFinish else chordStart, t) = p) ∧
        p ∈ ψ.source ∧ ψ p = 0 ∧
        ∃ B > (0 : ℝ), ∀ᶠ s in (if positive then (atTop : Filter ℝ) else atBot),
          ∀ t ∈ Icc (0 : ℝ) 1, stripMap w (s, t) ∈ ψ.source ∧
            ‖ψ (stripMap w (s, t))‖ +
              ‖fderivWithin ℝ (ψ ∘ stripMap w) Floer.closedStrip (s, t)‖ ≤
                B * Real.exp (-κ * |s|) := by
    obtain ⟨N, _⟩ := hcap.2 F aL a P (if positive then i else o)
    obtain ⟨B, hB, hBound⟩ := hTails i o u (!positive) N.chart
      (by cases positive <;> exact N.center_mem)
      (by cases positive <;> exact N.center_zero)
    refine ⟨(if positive then i else o).val chordStart, N.chart, ?_,
      N.center_mem, N.center_zero, B, hB, ?_⟩
    · rw [hStraight]
      cases positive
      · exact chordFlowStraightenedMap_atOutput _ u
      · exact chordFlowStraightenedMap_atInput _ u
    · rw [hStraight]
      cases positive <;> exact hBound
  obtain ⟨background, _, hCompact, hJet⟩ :=
    exists_mixedStageCompatibleCoreSpatialJetBackground_of_chart_tails
      G axes m T (subset_univ _) hCert hκ hEnd
  obtain ⟨S, U, hU, hG, hF, hBg, hTube, hMap, hEnds, hReal, hFD⟩ :=
    exists_mixedStageCompatibleCore_spatialSectionChart_of_jetBackground
      G φ axes u T hH δ hδ background hJet hCompact
  let C : CompletedPhysicalSection G φ axes u δ :=
    ⟨T, background, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hEnds, hReal, hFD⟩
  exact ⟨C, hCert⟩

/-- Directional Fredholmness on the literal original base chart. The
existing initial base-cap inequality supplies the end inverse interval. -/
theorem isFredholm_originalOrdinary_directional_empty
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {a : Dart E → Vec3} {ε cap δ : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL)
    (hcap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    {i o : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) i o)
    (axes : Dart E → Vec3)
    (hH : (P.data ∅).hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (C : CompletedPhysicalSection G φ axes u δ) (a' : ℝ) (ha' : |a'| ≤ δ) :
    (stripJetOperator 0 C.planes 4
      (stripDirectionalSymbol (sectionCoefficient C) a')).IsFredholm := by
  have hδ : 0 < δ := C.realized.2.2.2.1
  obtain ⟨Cref, hCert⟩ :=
    exists_certifiedBaseOrdinary_referenceSection G φ P hδ hcap u axes hH
  have hFred := isFredholm_baseSectionDirectional G φ P hcap hδcap u axes hH
    Cref hCert a' ha'
  exact isFredholm_centredOrdinary_directional_transfer G φ axes hH u Cref C a' hFred

/-- The original growing-weight surjectivity supplies a bounded right
inverse for every permitted directional slope in the same base chart. -/
theorem exists_originalOrdinary_directional_rightInverse_empty
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {a : Dart E → Vec3} {ε cap δ : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL)
    (hcap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    {i o : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) i o)
    (axes : Dart E → Vec3)
    (hH : (P.data ∅).hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (C : CompletedPhysicalSection G φ axes u δ)
    (hOnto : Surjective C.linearization) (a' : ℝ) (ha' : |a'| ≤ δ) :
    ∃ I : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ] StripW1p 0 C.planes 4,
      (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol (sectionCoefficient C) a')).comp I =
        ContinuousLinearMap.id ℝ _ := by
  have hFred := isFredholm_originalOrdinary_directional_empty G φ P hcap hδcap u axes hH C a' ha'
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let g := mixedStageCompatibleCoreSpatialPrincipal G φ axes m (P.data ∅).complexStructure
  let f := mixedStageCompatibleCoreSpatialZerothResidual G φ axes m (P.data ∅).complexStructure
  have hEq : C.linearization = stripJetOperator δ C.planes 4 (sectionCoefficient C) := by
    change C.tube.spatialLinearization C.background C.domain C.domain_open g f
      C.principal_smooth C.residual_smooth =
      stripJetOperator δ C.planes 4 (C.tube.spatialCentreJetCoefficient C.background C.domain
        C.domain_open g f C.principal_smooth C.residual_smooth)
    exact C.tube.spatialLinearization_eq_centreJetOperator C.background C.domain C.domain_open
      g f C.principal_smooth C.residual_smooth
  have hOnto' : Surjective (stripJetOperator δ C.planes 4 (sectionCoefficient C)) := by
    rw [← hEq]
    exact hOnto
  have hA : ∀ᵐ z ∂(volume.restrict Floer.openStrip), ∀ w : Dart E → EuclideanSpace ℝ (Fin 2),
      sectionCoefficient C z (0, w, 0) = w := by
    change ∀ᵐ z ∂(volume.restrict Floer.openStrip), ∀ w : Dart E → EuclideanSpace ℝ (Fin 2),
      C.tube.spatialCentreJetCoefficient C.background C.domain C.domain_open g f
        C.principal_smooth C.residual_smooth z (0, w, 0) = w
    filter_upwards [C.tube.spatialCentreJetCoefficient_ae C.background C.domain C.domain_open g f
      C.principal_smooth C.residual_smooth C.background_mem] with z hz w
    simpa only [map_zero, add_zero] using hz (0, w, 0)
  exact exists_stripDirectional_rightInverse δ a' ha' C.planes 4 (by norm_num)
    (sectionCoefficient C) hA hFred hOnto'

/-- All stages of the same ordinary family use the original supplied C.
The empty stage uses the already retained initial cap, and the final
disjoint stage has no chord with which to instantiate this theorem. -/
theorem isFredholm_originalOrdinary_directional_allStages
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {a : Dart E → Vec3} {ε δ : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) (hw : StageWeight G φ P δ)
    (hBase : ∃ cap : ℝ, BaseModelWeightCap G φ ε cap ∧ δ < cap)
    {stage : Finset E} {i o : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) i o) (axes : Dart E → Vec3)
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (C : CompletedPhysicalSection G φ axes u δ) (a' : ℝ) (ha' : |a'| ≤ δ) :
    (stripJetOperator 0 C.planes 4
      (stripDirectionalSymbol (sectionCoefficient C) a')).IsFredholm := by
  by_cases hEmpty : stage = ∅
  · subst stage
    obtain ⟨cap, hcap, hδcap⟩ := hBase
    exact isFredholm_originalOrdinary_directional_empty G φ P hcap hδcap u axes hH C a' ha'
  · have hs : HeightStage G stage := by
      refine ⟨hEmpty, ?_⟩
      rintro ⟨rfl, hFinal⟩
      letI : IsEmpty (mixedStageChord G (P.data Finset.univ) Finset.univ) := hw.2.2 hFinal
      exact isEmptyElim i
    exact isFredholm_originalOrdinary_directional G φ P hw hs u axes hH C a' ha'

/-- Actual original-chart directional right inverses at every stage,
using the same already selected family, weight, chart and source planes. -/
theorem exists_originalOrdinary_directional_rightInverse_allStages
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {a : Dart E → Vec3} {ε δ : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) (hw : StageWeight G φ P δ)
    (hBase : ∃ cap : ℝ, BaseModelWeightCap G φ ε cap ∧ δ < cap)
    {stage : Finset E} {i o : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) i o) (axes : Dart E → Vec3)
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (C : CompletedPhysicalSection G φ axes u δ)
    (hOnto : Surjective C.linearization) (a' : ℝ) (ha' : |a'| ≤ δ) :
    ∃ I : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ] StripW1p 0 C.planes 4,
      (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol (sectionCoefficient C) a')).comp I =
        ContinuousLinearMap.id ℝ _ := by
  by_cases hEmpty : stage = ∅
  · subst stage
    obtain ⟨cap, hcap, hδcap⟩ := hBase
    exact exists_originalOrdinary_directional_rightInverse_empty
      G φ P hcap hδcap u axes hH C hOnto a' ha'
  · have hs : HeightStage G stage := by
      refine ⟨hEmpty, ?_⟩
      rintro ⟨rfl, hFinal⟩
      letI : IsEmpty (mixedStageChord G (P.data Finset.univ) Finset.univ) := hw.2.2 hFinal
      exact isEmptyElim i
    exact exists_originalOrdinary_directional_rightInverse G φ P hw hs u axes hH C hOnto a' ha'

/-- The production product-factor argument bounds the original weighted
base kernel; the genuine full directional inverse interval transfers
that bound to each directional operator on exactly the same C. -/
theorem originalOrdinary_empty_directional_ker_finrank_le_one
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {a : Dart E → Vec3} {ε cap rate δ : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL)
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hcap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    {i o : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) i o)
    (hu : u.Nonstationary)
    (hIso : IsOpen ({stripPoint (P.data ∅) i o ⟨u, hu⟩} : Set (StripModuli i o)))
    (axes : Dart E → Vec3)
    (hH : (P.data ∅).hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (C : CompletedPhysicalSection G φ axes u δ)
    (hOnto : Surjective C.linearization) (a' : ℝ) (ha' : |a'| ≤ δ) :
    Module.finrank ℝ
      (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol (sectionCoefficient C) a')).ker ≤ 1 := by
  have hδ : 0 < δ := C.realized.2.2.2.1
  have hK := NativeOrdinaryStagePhaseSliceInverse.baseExterior_ker_finrank_le_one
    G φ P hPacket u hu hIso axes hH C
  exact NativeOrdinaryStagePhaseSliceInverse.sectionDirectional_finrank_ker_le_of_growing
    G φ C hδ.le hOnto hK (fun a' ha' ↦
      ⟨isFredholm_originalOrdinary_directional_empty G φ P hcap hδcap u axes hH C a' ha',
        exists_originalOrdinary_directional_rightInverse_empty
          G φ P hcap hδcap u axes hH C hOnto a' ha'⟩) a' ha'

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
