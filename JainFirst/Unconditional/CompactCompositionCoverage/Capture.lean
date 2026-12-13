module
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame

public import JainFirst.Unconditional.CompactCompositionCoverage.Trace
public import JainFirst.Unconditional.CompactCompositionCoverage.Recovery
public import JainFirst.Unconditional.CompactCompositionCoverage.Outer
public import JainFirst.Unconditional.MovingCompositionCoverage.Capture
public import JainFirst.GraphNativeStripConcentration

public import JainFirst.Unconditional.CompactCompositionInverse.Finite
public import JainFirst.Unconditional.CompactCompositionFrames.Bounds

/-! All sufficiently close solutions at the same parameter have the chosen corrected map. Only their uniform physical distance is tested. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionCoverage

open CompactCompositionInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance ccCaptureFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters


open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Param" => ℝ × HilbertParameters
local notation "Times" => Set.prod (Icc (-6 : ℝ) 6) (Icc (0 : ℝ) 1)

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "Feature" => ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => (((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance ccCaptureDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance ccCaptureDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance ccCaptureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


open JainFirst.Unconditional.ContinuationBreakingPreglue
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "S₀" => Floer.closedStrip
local notation "Target" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)


open JainFirst.Unconditional.CompactCompositionFrames
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

variable {R : RoundTrip E} {p : R.Matched} {δ : ℝ} (W : Family p δ)

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "Ω" T:max => spatialSpliceFramePatch T 1


set_option quotPrecheck false in
local notation "sol" q:max t:max => ContinuationStrip (RoundTrip.datum R t)
  (fun _ ↦ R.lower) (fun _ ↦ R.upper) (RoundTrip.Matched.input q).val (RoundTrip.Matched.output q).val
local notation "ν" => (volume.restrict openStrip : Measure Point)

open JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationNearbyCoordinates


open JainFirst.Unconditional.MovingCompositionCoverage
  JainFirst.Unconditional.ContinuationSmoothRecovery

theorem actual_readout (a : Feature) (ha : a ∈ W.coefficients.featureSet) :
    ∃ x : Target, W.coefficients.readout (a,0) = (J) x ∧
      ∃ e : Fibre ≃L[ℝ] TangentSpace Iₛ x,
        fiberDerivative W.coefficients.readout (a,0) =
          (mfderiv Iₛ 𝓘(ℝ,Amb) J x).comp e.toContinuousLinearMap := by
  obtain ⟨x,hx,e,he⟩ := W.flow.features_actual _ (W.featureSet_flow _ ha)
  obtain ⟨hy,hf⟩ := W.readout_centre a ha
  refine ⟨x,hy.trans hx.symm,e,?_⟩
  unfold fiberDerivative
  rw [hf]
  exact ContinuousLinearMap.ext he

def Captures (B r η ρ T : ℝ) (hT : W.start ≤ T)
    (x : StripW1p δ (W.equation T hT).planes 4) : Prop :=
  let S := W.equation T hT
  SmallCorrection S B r η x ∧
  RecoveredMap (I := Iₛ) (fun _ ↦ R.lower) (fun _ ↦ R.upper)
    p.input.val p.output.val (S.tube.map x) ∧
  ∀ v : sol p T, dist v.map (p.preglue T) < ρ → S.tube.map x = v.map

theorem late_capture (hδ : 0 ≤ δ) (hl : IsCompact R.lower) (hu : IsCompact R.upper)
    (hb : BaseWeight R δ) (hm : MiddleWeight R δ)
    {B : ℝ} (hB : 0 < B)
    (hinv : ∀ᶠ T in atTop, ∃ hT : W.start ≤ T, InverseAt W B T hT) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      ∃ (hT : W.start ≤ T) (x : StripW1p δ (W.equation T hT).planes 4),
        Captures W B r η ρ T hT x := by
  let m := R.transverse
  have := m.low_boundaryless
  have := m.high_boundaryless
  have := m.low_manifold
  have := m.high_manifold
  obtain ⟨l,h₀,h₁,htr⟩ := composition_traces (form := sphereProductForm (Dart E))
    W.coefficients hl hu m.low m.high m.nondegenerate.1.isSmoothEmbedding
    m.nondegenerate.2.1.isSmoothEmbedding m.low_support m.high_support
  have hi : Isometry (J) := by
    rw [cobordismFixedBoundary_sphereProductInclusion,SmoothEmbedding.coe_ofIsSmoothEmbedding]
    exact sphereProductInclusion_isometry (Dart E)
  obtain ⟨ρ,hρ,r,hr,η,hη,hcap⟩ := uniform_capture (form := sphereProductForm (Dart E))
    W.coefficients δ hδ hi h₀ h₁ (actual_readout W) hB
  refine ⟨r,hr,η,hη,ρ,hρ,?_⟩
  have hpos : 0 < 2 * B := by positivity
  filter_upwards [hinv,W.small hδ (div_pos hr hpos)] with T hi' hs
  obtain ⟨hT,e,he,hb'⟩ := hi'
  obtain ⟨hlo,hhi⟩ := htr (W.equation T hT)
  obtain ⟨x,hx,hnear⟩ := hcap (W.equation T hT) e he hb'
    ((le_div_iff₀' hpos).mp (hs hT).le) hlo hhi
  exact ⟨hT,x,hx,recovery W hδ hT hx.1 hx.2.1,fun v ↦ hnear v (outer_jets W hb hm hT v)⟩

end JainFirst.Unconditional.CompactCompositionCoverage
