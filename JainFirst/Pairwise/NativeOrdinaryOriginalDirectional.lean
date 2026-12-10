module

public import JainFirst.Pairwise.NativeOrdinaryCertifiedReference
public import JainFirst.Pairwise.NativeOrdinaryCentredDirectionalConjugacy
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.Directional

/-!
# Directional inverses for the original height-stage ordinary section

UNCOMPILED RESEARCH CANDIDATE.

A separately constructed certified reference proves Fredholmness.
Actual bounded frame conjugacy transfers it to the literal original C.
The original weighted surjectivity then supplies the directional right
inverse by the existing production theorem. No frame-tail certificate is
assumed for C, and C, its weight, radius and ordinary datum are unchanged.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageGluing.RightInverse
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {a : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
  (hw : StageWeight G φ P δ) {stage : Finset E} (hs : HeightStage G stage)
  {i o : mixedStageChord G (P.data stage) stage} (u : Strip (P.data stage) i o)
  (axes : Dart E → Vec3)
  (hH : (P.data stage).hamiltonian = (mixedStageRoundData axes).hamiltonian)
  (C : CompletedPhysicalSection G φ axes u δ)

include hw hs hH

/-- Every allowed directional operator of the literal original section
is Fredholm. No tail certificate of its already selected frame is needed. -/
theorem isFredholm_originalOrdinary_directional (a' : ℝ) (ha' : |a'| ≤ δ) :
    (stripJetOperator 0 C.planes 4
      (stripDirectionalSymbol (sectionCoefficient C) a')).IsFredholm := by
  obtain ⟨Cref, hCert⟩ := exists_certifiedOrdinary_referenceSection G φ P hw hs u axes hH
  have hFred := isFredholm_sectionDirectional G φ P hw hs u axes hH Cref hCert a' ha'
  exact isFredholm_centredOrdinary_directional_transfer G φ axes hH u Cref C a' hFred

/-- Original weighted surjectivity gives an actual bounded right inverse
for every directional slope in the same permitted interval. -/
theorem exists_originalOrdinary_directional_rightInverse
    (hOnto : Surjective C.linearization) (a' : ℝ) (ha' : |a'| ≤ δ) :
    ∃ I : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ] StripW1p 0 C.planes 4,
      (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol (sectionCoefficient C) a')).comp I =
        ContinuousLinearMap.id ℝ _ := by
  have hFred := isFredholm_originalOrdinary_directional G φ P hw hs u axes hH C a' ha'
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let g := mixedStageCompatibleCoreSpatialPrincipal G φ axes m (P.data stage).complexStructure
  let f := mixedStageCompatibleCoreSpatialZerothResidual G φ axes m (P.data stage).complexStructure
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

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
