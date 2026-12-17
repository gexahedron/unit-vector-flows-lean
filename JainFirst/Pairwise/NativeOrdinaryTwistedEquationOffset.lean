module

public import JainFirst.Pairwise.NativeOrdinaryTwistedEquationBackground
public import JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourceConsumers
public import JainFirst.Pairwise.TrineSpatialGluingParameterOffset
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection

/-!
The genuine weighted centre term of the original restored equation.
One fixed compact-neck inclusion into the unchanged weighted L⁴
target suffices: for every neck the literal preglue solves the equation
off the same fixed window, including on the empty stage.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue JainFirst.Analysis
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  (W : RetainedFrames G φ hw u v)

local notation "D" => Dart E
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Raw" => D → Fin 3 → ℝ
local notation "Rot" => D → M₃
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jet" => RoundGraphSpatialJetFeatures E
local notation "Point" => ℝ × ℝ
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => volume.restrict Floer.openStrip
local notation "T" R:max => W.frames.transport (R : ℝ) (Subtype.property R)
local notation "B" R:max => W.restored (R : ℝ) (Subtype.property R)

local instance : ProperSpace (Jet × Fibre) := by
  let : FiniteDimensional ℝ M₃ := Matrix.finiteDimensional
  let : FiniteDimensional ℝ Rot := inferInstance
  let : FiniteDimensional ℝ Raw := inferInstance
  let : FiniteDimensional ℝ Features := by
    change FiniteDimensional ℝ (ℝ × (Raw × Rot))
    infer_instance
  let : FiniteDimensional ℝ Jet := by
    change FiniteDimensional ℝ (Features × (Features × Features))
    infer_instance
  exact FiniteDimensional.proper ℝ (Jet × Fibre)

/-- The retained literal offset has exactly this common off-neck zero.
This is the actual coefficient (not merely a uniform estimate on its norm). -/
theorem restoredCentreResidual_zero_off_window (R : NeckRay W) (z : Point)
    (hz : z ∈ Floer.openStrip) (hOut : z ∉ chordPreglueWindow) :
    mixedStageCompatibleCoreSpatialZerothResidual G φ (B R).auxiliaryAxes
      (FullPhysicalPreglue.core G ((B R).construction.physical G φ P)) (P.data stage).complexStructure
      ((B R).coefficientSection.background z, 0) = 0 := by
  have hn : 1 < |z.1| := by
    by_contra hle
    exact hOut ⟨abs_le.mp (le_of_not_gt hle), hz⟩
  have hZero := ((B R).construction.physical G φ P).2.2.2.2.2.2.2 z hz hn
  change stripResidual (P.data stage) (B R).map z = 0 at hZero
  apply norm_eq_zero.mp
  rw [(B R).coefficientSection.centreResidual_norm hz]
  change ‖(show Fibre from stripResidual (P.data stage) (B R).map z)‖ = 0
  rw [hZero, norm_zero]

/-- Joint finite-feature superposition of the actual zero-displacement
coefficient in the fixed twisted model. -/
def fixedReferenceCentreResidual (a R : NeckRay W) : Point →ᵇ Fibre :=
  boundedOpenComposition (fixedReferenceResidual φ W a) (fixedReferenceCoefficientDomain φ W a)
    (contDiffOn_fixedReferenceResidual φ W a).continuousOn
    (fiberFeatureBackground (V := Fibre) (fixedReferenceBackground φ W a R))

theorem fixedReferenceCentreResidual_exact (a R : NeckRay W) {z : Point}
    (hz : z ∈ Floer.openStrip)
    (hb : fiberFeatureBackground (V := Fibre) (fixedReferenceBackground φ W a R) ∈
      boundedCompositionDomain (fixedReferenceCoefficientDomain φ W a)) :
    fixedReferenceCentreResidual φ W a R z =
      (cornerTwist (T R)).symm (mixedStageCompatibleCoreSpatialZerothResidual G φ (B R).auxiliaryAxes
        (FullPhysicalPreglue.core G ((B R).construction.physical G φ P)) (P.data stage).complexStructure
        ((B R).coefficientSection.background z, 0)) := by
  have hd := hb (subset_closure (mem_range_self z))
  rw [fiberFeatureBackground_apply, fixedReferenceBackground_apply φ W a R z
    (Ioo_subset_Icc_self hz)] at hd
  rw [fixedReferenceCentreResidual, boundedOpenComposition_apply _ _ _ hb, fiberFeatureBackground_apply,
    fixedReferenceBackground_apply φ W a R z (Ioo_subset_Icc_self hz),
    ← fixedReferenceResidual_exact φ W a R (neckJet W R z) 0 hd, map_zero,
    (restoredCoefficients_eq_neckCore φ W R z (Ioo_subset_Icc_self hz) 0).2.2]

/-- The continuous offset map is literally V_R⁻¹ of the original offset.
Both classes are identified in the original infinite strip measure,
via vanishing outside the common compact neck. -/
theorem fixedReferenceOffset_eq_literal (a R : NeckRay W)
    (hb : fiberFeatureBackground (V := Fibre) (fixedReferenceBackground φ W a R) ∈
      boundedCompositionDomain (fixedReferenceCoefficientDomain φ W a)) :
    spatialGluingParameterOffsetMap δ (fixedReferenceCentreResidual φ W a R) =
      (literalTargetTwist W R).symm (B R).offset := by
  have hs : ∀ z ∈ Floer.openStrip, z ∉ chordPreglueWindow →
      fixedReferenceCentreResidual φ W a R z = 0 := by
    intro z hz hOut
    rw [fixedReferenceCentreResidual_exact φ W a R hz hb,
      restoredCentreResidual_zero_off_window φ W R z hz hOut, map_zero]
  apply Lp.ext
  filter_upwards [spatialGluingParameterOffsetMap_ae_of_support δ
      (fixedReferenceCentreResidual φ W a R) hs,
    literalTargetTwist_symm_ae W R (B R).offset, (B R).offset_ae, Floer.openStrip_ae]
    with z hfixed htw ho hz
  rw [hfixed, htw, ho, map_smul, fixedReferenceCentreResidual_exact φ W a R hz hb]

theorem continuousOn_literalTwistedOffset (a : NeckRay W) (hW : NeckContinuousFrames W)
    {N : Set (NeckRay W)}
    (hb : ∀ R ∈ N, fiberFeatureBackground (V := Fibre) (fixedReferenceBackground φ W a R) ∈
      boundedCompositionDomain (fixedReferenceCoefficientDomain φ W a)) :
    ContinuousOn (fun R : NeckRay W ↦ (literalTargetTwist W R).symm (B R).offset) N := by
  have hBG : Continuous (fun R ↦ fiberFeatureBackground (V := Fibre)
      (fixedReferenceBackground φ W a R)) :=
    ((ContinuousLinearMap.inl ℝ Jet Fibre).compLeftContinuousBounded Point).continuous.comp
      (continuous_fixedReferenceBackground φ W hW a)
  have hc : ContinuousOn (fixedReferenceCentreResidual φ W a) N :=
    (contDiffOn_boundedOpenComposition (isOpen_fixedReferenceCoefficientDomain φ W a)
      (contDiffOn_fixedReferenceResidual φ W a)).continuousOn.comp hBG.continuousOn hb
  exact ((spatialGluingParameterOffsetMap (E := Fibre) δ).continuous.comp_continuousOn hc).congr
    (fun R hR ↦ (fixedReferenceOffset_eq_literal φ W a R (hb R hR)).symm)

end JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.continuousOn_literalTwistedOffset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.continuousOn_literalTwistedOffset
