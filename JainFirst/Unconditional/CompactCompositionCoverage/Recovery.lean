module

public import JainFirst.Unconditional.ContinuationSmoothRecovery.Compact

public import JainFirst.Unconditional.CompactCompositionInverse.Finite
public import JainFirst.Unconditional.CompactCompositionFrames.Bounds

/-! Recovery on both edges and at all four corners for the solutions in the selected compact frames. -/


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

local instance ccRecoveryFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance ccRecoveryDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance ccRecoveryDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance ccRecoveryJetProper : ProperSpace Jet := by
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



open JainFirst.Unconditional.ContinuationSmoothRecovery

theorem recovery (hδ : 0 ≤ δ) {T : ℝ} (hT : W.start ≤ T)
    {x : StripW1p δ (W.equation T hT).planes 4}
    (hx : x ∈ (W.equation T hT).tube.region)
    (hz : (W.equation T hT).sectionMap x = 0) :
    RecoveredMap (I := Iₛ) (fun _ ↦ R.lower) (fun _ ↦ R.upper)
      p.input.val p.output.val ((W.equation T hT).tube.map x) := by
  let S := W.equation T hT
  have hb := p.boundary (W.atLength T hT).good
  refine ⟨?_,S.full_boundary_of_centre (fun t ↦ (hb t).1) (fun t ↦ (hb t).2) hx,
    S.full_ends x,S.full_chord_limits x⟩
  let m := R.transverse
  have := m.low_boundaryless
  have := m.high_boundaryless
  have := m.low_manifold
  have := m.high_manifold
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding m.low.embedding
    m.nondegenerate.1.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding m.high.embedding
    m.nondegenerate.2.1.isSmoothEmbedding
  apply S.zero_smooth_closedStrip_fixed hδ hx hz hND j₀ j₁
  · simpa only [j₀,SmoothEmbedding.coe_ofIsSmoothEmbedding] using m.nondegenerate.1
  · simpa only [j₁,SmoothEmbedding.coe_ofIsSmoothEmbedding] using m.nondegenerate.2.1
  · intro _
    simpa only [j₀,SmoothEmbedding.coe_ofIsSmoothEmbedding,BraneData.support]
      using m.low_support.symm
  · intro _
    simpa only [j₁,SmoothEmbedding.coe_ofIsSmoothEmbedding,BraneData.support]
      using m.high_support.symm

end JainFirst.Unconditional.CompactCompositionCoverage
