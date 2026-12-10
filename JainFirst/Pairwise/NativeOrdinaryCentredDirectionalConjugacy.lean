module

public import JainFirst.Pairwise.NativeOrdinaryCentredFrameMaps
public import JainFirst.Unconditional.StageRegularity.Frame.RelativeFrameJetIdentity
public import JainFirst.Unconditional.StageGluing.RightInverse.Interfaces
public import JainFirst.Native.StripAnalysis.FibreGaugeConjugacy
public import JainFirst.Native.StripAnalysis.StripDirectionalGauge
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Directional operator conjugacy for the unchanged ordinary section

UNCOMPILED RESEARCH CANDIDATE.

The two original completed sections represent the same actual solution.
Their full geometric first jets intertwine under the actual bounded
variable frame field. Subtracting the same scalar directional coefficient
commutes with that field. Production completed-jet transport therefore
gives a genuine conjugacy at weight zero, for every directional slope.
There is no inverse of an unbounded directional weight map.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.RightInverse
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField stripFibreJetField_apply)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

variable {A : StripData (sphereProductForm (Dart E))}
  (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
  {stage : Finset E} {i o : mixedStageChord G A stage}
  (u : Strip A i o) {δ : ℝ}
  (C₀ C₁ : CompletedPhysicalSection G φ axes u δ)

local notation "g" => mixedStageCompatibleCoreSpatialPrincipal G φ axes (core u) A.complexStructure
local notation "f" => mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) A.complexStructure
local notation "ξ₀" => C₀.tube.fullBoundedValue 0
local notation "ξ₁" => C₁.tube.fullBoundedValue 0
local notation "M₀₁" => mixedStageCompatibleCoreSpatialFrameChange G φ axes (core u) (core u)
  C₀.frame C₁.frame ξ₀ ξ₁

include hH

/-- Exact covariance of all raw derivative slots at the two original
centres. Both residual-zero facts follow from the original strip equation. -/
theorem centredOrdinary_coefficientFirstJet_intertwines
    {z : Point} (hz : z ∈ Floer.openStrip) (j : Fibre × Fibre × Fibre) :
    spatialCoefficientFirstJet g f (C₁.background z) 0 0
      (stripFibreJetField M₀₁ z j) =
      M₀₁ z (spatialCoefficientFirstJet g f (C₀.background z) 0 0 j) := by
  have hzC : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  obtain ⟨hDom₀, hDom₁, ⟨hSmooth, _, _⟩, _⟩ :=
    centredOrdinary_frameChange_memLp G φ axes u C₀ C₁
  have hξ₀zero : ξ₀ = 0 := map_zero _
  have hξ₁zero : ξ₁ = 0 := map_zero _
  have hξ₀ : ContDiffOn ℝ ∞ ξ₀ Floer.closedStrip := by
    rw [hξ₀zero]
    exact contDiff_const.contDiffOn
  have hξ₁ : ContDiffOn ℝ ∞ ξ₁ Floer.closedStrip := by
    rw [hξ₁zero]
    exact contDiff_const.contDiffOn
  have hR₀ := C₀.tube.zero_mem_region
  have hR₁ := C₁.tube.zero_mem_region
  have hBall₀ (w : Point) (_ : w ∈ Floer.closedStrip) :
      ξ₀ w ∈ ball 0 C₀.tube.radius := by
    rw [C₀.tube.fullBoundedValue_apply]
    exact C₀.tube.value_ball hR₀ _
  have hBall₁ (w : Point) (_ : w ∈ Floer.closedStrip) :
      ξ₁ w ∈ ball 0 C₁.tube.radius := by
    rw [C₁.tube.fullBoundedValue_apply]
    exact C₁.tube.value_ball hR₁ _
  have hMap : C₀.tube.map 0 = C₁.tube.map 0 := C₀.map_zero.trans C₁.map_zero.symm
  have hPhysical (w : Point) (hw : w ∈ Floer.closedStrip) :
      C₀.tube.tube (w, ξ₀ w) = C₁.tube.tube (w, ξ₁ w) := by
    rw [← C₀.tube.stripMap_eq_tube_fullBoundedValue hR₀ hw,
      ← C₁.tube.stripMap_eq_tube_fullBoundedValue hR₁ hw, hMap]
  have hFrames (w : Point) (hw : w ∈ Floer.closedStrip) :
      M₀₁ w = (C₁.tube.tube_frame w (ξ₁ w) (hBall₁ w hw) : Fibre ≃L[ℝ] Fibre
        ).toContinuousLinearMap.comp
        (C₀.tube.tube_frame w (ξ₀ w) (hBall₀ w hw) : Fibre ≃L[ℝ] Fibre
        ).symm.toContinuousLinearMap := by
    have h := mixedStageCompatibleCoreSpatialFrameChange_eq_frames G φ axes (core u) (core u)
      C₀.frame C₁.frame C₀.tube C₁.tube C₀.compactTube_eq C₁.compactTube_eq
      0 0 hR₀ hR₁ hMap hw (hDom₁ w hw)
    rw [C₀.tube.frame_eq_tubeFrame_fullBoundedValue hR₀ hw (hBall₀ w hw),
      C₁.tube.frame_eq_tubeFrame_fullBoundedValue hR₁ hw (hBall₁ w hw)] at h
    exact h
  have hResidual₀ : stripResidual A (C₀.tube.map 0) z = 0 := by
    rw [C₀.map_zero]
    exact u.equation z hz
  have hResidual₁ : stripResidual A (C₁.tube.map 0) z = 0 := by
    rw [C₁.map_zero]
    exact u.equation z hz
  have hZero₀ : C₀.tube.shiftedPairResidual ξ₀ A z 0 = 0 := by
    rw [C₀.tube.shiftedPairResidual_fullBoundedValue_zero A C₀.tube.zero_mem_core hz,
      hResidual₀, map_zero]
  have hZero₁ : C₁.tube.shiftedPairResidual ξ₁ A z 0 = 0 := by
    rw [C₁.tube.shiftedPairResidual_fullBoundedValue_zero A C₁.tube.zero_mem_core hz,
      hResidual₁, map_zero]
  have hSmoothAt := ((hSmooth z hzC).contDiffAt (stripClosed_mem_nhds hz)).differentiableAt
    (by simp)
  have hInter := C₀.tube.shiftedPairFirstJet_intertwines C₁.tube A ξ₀ ξ₁
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
    hξ₀ hξ₁ hBall₀ hBall₁ hPhysical M₀₁ hz hSmoothAt hFrames hZero₀ hZero₁ j
  have hHeight := mixedStageCompatibleCore_chordVectorField axes hH
  have hOld := mixedStageCompatibleCoreSpatial_coefficientFirstJet_eq_shiftedPair
    G φ axes (core u) C₀.frame C₀.tube A C₀.compactTube_eq hHeight ξ₀ hz
    (hBall₀ z hzC) (hDom₀ z hzC) j
  have hNew := mixedStageCompatibleCoreSpatial_coefficientFirstJet_eq_shiftedPair
    G φ axes (core u) C₁.frame C₁.tube A C₁.compactTube_eq hHeight ξ₁ hz
    (hBall₁ z hzC) (hDom₁ z hzC) (stripFibreJetField M₀₁ z j)
  rw [C₁.background_eq z hzC, C₀.background_eq z hzC]
  simpa [hξ₀zero, hξ₁zero] using
    hNew.trans (hInter.trans (congrArg (M₀₁ z) hOld.symm))

/-- The same scalar directional correction commutes with the actual
variable frame, while its product-rule jet keeps both derivatives of M. -/
theorem centredOrdinary_directionalSymbol_intertwines (a' : ℝ) :
    ∀ᵐ z ∂μ, ∀ j : Fibre × Fibre × Fibre,
      stripDirectionalSymbol (sectionCoefficient C₁) a' z (stripFibreJetField M₀₁ z j) =
        M₀₁ z (stripDirectionalSymbol (sectionCoefficient C₀) a' z j) := by
  have hCoeff₀ : ∀ᵐ z ∂μ, ∀ j : Fibre × Fibre × Fibre,
      sectionCoefficient C₀ z j =
        spatialCoefficientFirstJet g f (C₀.background z) 0 0 j := by
    filter_upwards [C₀.tube.spatialCentreJetCoefficient_ae C₀.background C₀.domain C₀.domain_open
      g f C₀.principal_smooth C₀.residual_smooth C₀.background_mem] with z hz j
    exact (hz j).trans (by simp [spatialCoefficientFirstJet])
  have hCoeff₁ : ∀ᵐ z ∂μ, ∀ j : Fibre × Fibre × Fibre,
      sectionCoefficient C₁ z j =
        spatialCoefficientFirstJet g f (C₁.background z) 0 0 j := by
    filter_upwards [C₁.tube.spatialCentreJetCoefficient_ae C₁.background C₁.domain C₁.domain_open
      g f C₁.principal_smooth C₁.residual_smooth C₁.background_mem] with z hz j
    exact (hz j).trans (by simp [spatialCoefficientFirstJet])
  filter_upwards [hCoeff₀, hCoeff₁,
    stripDirectionalSymbol_ae (sectionCoefficient C₀) a',
    stripDirectionalSymbol_ae (sectionCoefficient C₁) a',
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with z hC₀ hC₁ hD₀ hD₁ hz
  intro j
  rw [hD₁, hD₀, hC₁, hC₀,
    centredOrdinary_coefficientFirstJet_intertwines G φ axes hH u C₀ C₁ hz j,
    map_sub, map_smul]
  rfl

/-- One pair of actual completed source and target equivalences
intertwines every directional slope. The source space here is unweighted;
the geometric sections and their original weight remain unchanged. -/
theorem exists_centredOrdinary_directionalConjugacy :
    ∃ (e : StripW1p 0 C₀.planes 4 ≃L[ℝ] StripW1p 0 C₁.planes 4)
      (t : StripLp (E := Fibre) 4 ≃L[ℝ] StripLp (E := Fibre) 4),
      ∀ a' : ℝ,
        (stripJetOperator 0 C₁.planes 4 (stripDirectionalSymbol (sectionCoefficient C₁) a')
          ).comp e.toContinuousLinearMap =
        t.toContinuousLinearMap.comp
          (stripJetOperator 0 C₀.planes 4 (stripDirectionalSymbol (sectionCoefficient C₀) a')) := by
  obtain ⟨forward, reverse, hForward, _, hLeft, hRight⟩ :=
    exists_centredOrdinary_frameMaps G φ axes u C₀ C₁
  have hLeftAE : ∀ᵐ z ∂μ, ∀ v, reverse.toFun z (forward.toFun z v) = v := by
    filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
    exact hLeft z (Ioo_subset_Icc_self hz)
  have hRightAE : ∀ᵐ z ∂μ, ∀ v, forward.toFun z (reverse.toFun z v) = v := by
    filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
    exact hRight z (Ioo_subset_Icc_self hz)
  refine ⟨forward.sourceEquiv reverse hLeftAE hRightAE 0 le_rfl 4,
    forward.targetEquiv reverse hLeftAE hRightAE 4, fun a' ↦ ?_⟩
  change (stripJetOperator 0 C₁.planes 4 (stripDirectionalSymbol (sectionCoefficient C₁) a')
      ).comp (forward.sourceMap 0 4) =
    (forward.targetMap 4).comp
      (stripJetOperator 0 C₀.planes 4 (stripDirectionalSymbol (sectionCoefficient C₀) a'))
  apply stripJetOperator_intertwines_fibreMap
  filter_upwards [centredOrdinary_directionalSymbol_intertwines G φ axes hH u C₀ C₁ a']
    with z hz
  intro j
  rw [hForward]
  exact hz j

/-- Transfer directional Fredholmness to the original section through the
actual completed equivalences; no certificate is demanded of that section. -/
theorem isFredholm_centredOrdinary_directional_transfer (a' : ℝ)
    (hFred : (stripJetOperator 0 C₀.planes 4
      (stripDirectionalSymbol (sectionCoefficient C₀) a')).IsFredholm) :
    (stripJetOperator 0 C₁.planes 4
      (stripDirectionalSymbol (sectionCoefficient C₁) a')).IsFredholm := by
  let : CompleteSpace (StripW1p 0 C₀.planes 4) := Submodule.topologicalClosure.completeSpace _
  let : CompleteSpace (StripW1p 0 C₁.planes 4) := Submodule.topologicalClosure.completeSpace _
  obtain ⟨e, t, hConj⟩ := exists_centredOrdinary_directionalConjugacy G φ axes hH u C₀ C₁
  have h := t.isFredholm.comp hFred
  rw [← hConj a'] at h
  exact ContinuousLinearMap.isFredholm_comp_equiv.mp h

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
