module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeGeometry
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutMovingInjective
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutDirectionalConjugacy

/-! Use the original retained geometry to read the entire moving tube at every point of the displacement ball. -/

@[expose] public noncomputable section

open MeasureTheory
open JainFirst.Native.StripAnalysis JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open _root_.JainFirst.Unconditional.ContinuationData _root_.JainFirst.Unconditional.ContinuationEndJets
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeSelectedContinuationSection JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeSelectedContinuationZeroCharts JainFirst.Pairwise.NativeSelectedContinuationUniversal

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 240000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "MoverTarget[" n "]" => CobordismFixedBoundaryAmbient (n → UnitSphere)
local notation "Target" => MoverTarget[D]
local notation "MoverModel[" n "]" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel n))
local notation "I" => MoverModel[D]
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Base" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => Point × (ℝ × Base)
local notation "Jet" => Feature × (Point →L[ℝ] Feature)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance movingBallGeometryBaseNormedGroup : NormedAddCommGroup Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingBallGeometryBaseNormedSpace : NormedSpace ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingBallGeometryFeatureNormedSpace : NormedSpace ℝ Feature :=
  Prod.normedSpace
local instance movingBallGeometryFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingBallGeometryJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

local instance movingBallGeometryFeatureComplete : CompleteSpace Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  exact FiniteDimensional.completeSpace ℝ Feature

local instance movingBallGeometryJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

variable {form : SmoothTwoForm MoverModel[D] MoverTarget[D]} {D₀ : ContinuationData form} {Pminus Pplus : StripData form}
  {O K : Set MoverTarget[D]}


local notation "LowerOf[" j₀ "]" => movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart
local notation "UpperOf[" j₁ "]" => movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish


theorem moving_readout
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
    {δ : ℝ} {input output : C(ChordInterval, Target)}
    (centre : C(Square, Target))
    (C : RetainedNativeChart (Z := Jet) family δ
      (fun t ↦ cobordismFixedBoundaryLower
        (NativeCylindricalSelectedComparison.movingProfile W forward t) K₀)
      (fun _ ↦ range j₁) (LowerOf[j₀]) (UpperOf[j₁]) input output)
    (h : RetainedNativeMovingGeometry W forward j₀ j₁ K₀ centre C) :
    Nonempty (ChartReadoutGeometry incl C) := by
  obtain ⟨F,T,c,Raw,hv₀,hv₁,_,_,_,_,_,hRadius,_,_,hbg,hRead,_⟩ := h
  let feature := compactContinuationPhysicalFeature forward c
    (cobordismFixedBoundaryFeature incl (planarGaugePullbackCenter W forward centre) F.matrix)
  refine ⟨{
    feature := feature
    readout := continuationPhysicalReadout W T.smoothReadout
    readout_smooth := contDiff_continuationPhysicalReadout W T.readout_smooth
    background_jet := hbg
    fibre_injective := ?_
    readout_eq_tube := hRead }⟩
  intro q v hv
  exact movingReadout_fibre_injective W forward F T c q (ball_subset_ball hRadius hv)

end JainFirst.Unconditional.ContinuationActualIndexAttachment
