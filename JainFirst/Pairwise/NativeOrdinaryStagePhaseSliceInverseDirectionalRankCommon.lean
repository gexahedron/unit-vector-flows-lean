module

public import JainFirst.Native.StripAnalysis.StripDirectionalRetainedIndex
public import JainFirst.Unconditional.StageGluing.RightInverse.Interfaces
public import TauCeti.Analysis.Fredholm.LevelSet.Basic

/-! Local kernel rank in the actual ordinary exterior splice symbols.
The completed physical growing-weight linearization and the signed
directions share the exact same original symbol and trace spaces. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer Floer.V4 NativeInterface.V2 Analysis Native.StripAnalysis
open Unconditional.SelectedSection
open Unconditional.StageGluing.RightInverse (sectionCoefficient)

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Y" => StripLp (E := Fibre) 4
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

theorem sectionDirectional_finrank_ker_le_of_growing
    {b : Dart E → Vec3} {s : Finset E} {A : StripData (sphereProductForm (Dart E))}
    {i o : mixedStageChord G A s} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ b u δ) (hδ : 0 ≤ δ)
    (hOnto : Surjective C.linearization) (hK : Module.finrank ℝ C.linearization.ker ≤ 1)
    (hDir : ∀ a : ℝ, |a| ≤ δ →
      (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol (sectionCoefficient C) a)).IsFredholm ∧
      ∃ I : Y →L[ℝ] StripW1p 0 C.planes 4,
        (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol (sectionCoefficient C) a)).comp I =
          ContinuousLinearMap.id ℝ Y) (a : ℝ) (ha : |a| ≤ δ) :
    Module.finrank ℝ (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol (sectionCoefficient C) a)).ker
      ≤ 1 := by
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let g := mixedStageCompatibleCoreSpatialPrincipal G φ b m A.complexStructure
  let f := mixedStageCompatibleCoreSpatialZerothResidual G φ b m A.complexStructure
  have hd : C.linearization = stripJetOperator δ C.planes 4 (sectionCoefficient C) := by
    change C.tube.spatialLinearization C.background C.domain C.domain_open g f
      C.principal_smooth C.residual_smooth =
      stripJetOperator δ C.planes 4 (C.tube.spatialCentreJetCoefficient C.background C.domain
        C.domain_open g f C.principal_smooth C.residual_smooth)
    exact C.tube.spatialLinearization_eq_centreJetOperator C.background C.domain C.domain_open
      g f C.principal_smooth C.residual_smooth
  have hA : ∀ᵐ z ∂μ, ∀ w : Fibre, sectionCoefficient C z (0,w,0) = w := by
    change ∀ᵐ z ∂μ, ∀ w : Fibre, C.tube.spatialCentreJetCoefficient C.background C.domain
      C.domain_open g f C.principal_smooth C.residual_smooth z (0,w,0) = w
    filter_upwards [C.tube.spatialCentreJetCoefficient_ae C.background C.domain C.domain_open g f
      C.principal_smooth C.residual_smooth C.background_mem] with z hz w
    simpa only [map_zero,add_zero] using hz (0,w,0)
  have hEq := directional_index_eq_growing_of_full_slope_interval C.planes
    (sectionCoefficient C) hδ hA hDir a ha
  obtain ⟨I,hI⟩ := (hDir a ha).2
  have hO : Surjective (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol (sectionCoefficient C) a)) :=
    fun y ↦ ⟨I y,DFunLike.congr_fun hI y⟩
  have hIdxC : C.linearization.index = (Module.finrank ℝ C.linearization.ker : ℤ) :=
    (ContinuousLinearMap.finrank_ker_eq_iff_index_eq _ hOnto).1 rfl
  have hNum : Module.finrank ℝ
      (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol (sectionCoefficient C) a)).ker =
      Module.finrank ℝ C.linearization.ker :=
    (ContinuousLinearMap.finrank_ker_eq_iff_index_eq _ hO).2
      (hEq.trans ((congrArg ContinuousLinearMap.index hd).symm.trans hIdxC))
  exact hNum.le.trans hK


end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.sectionDirectional_finrank_ker_le_of_growing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.sectionDirectional_finrank_ker_le_of_growing
