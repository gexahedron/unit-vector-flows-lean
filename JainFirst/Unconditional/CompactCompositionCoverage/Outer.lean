module

public import JainFirst.Unconditional.MovingCompositionCoverage.Jets
public import JainFirst.Unconditional.RelativeContinuationFredholm.CompactSelected

public import JainFirst.Unconditional.CompactCompositionInverse.Finite
public import JainFirst.Unconditional.CompactCompositionFrames.Bounds

/-! Original weighted jets for an arbitrary relative solution compared to the same spliced pair, using the two fixed outer chord paths. -/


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

local instance ccOuterFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance ccOuterDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance ccOuterDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance ccOuterJetProper : ProperSpace Jet := by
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


theorem matched_jets (hb : BaseWeight R δ) (hm : MiddleWeight R δ) :
    ContinuationStripFullEndJets p.left δ ∧ ContinuationStripFullEndJets p.right δ := by
  obtain ⟨rx,hx,hx',hxj⟩ := hm.2 false (s₀ := 1) (R.forward.family.exact_positive R.bf)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) p.left p.chord rfl
  obtain ⟨ro,ho,ho',hoj⟩ := hb.2 true (s₀ := 0) (R.forward.family.exact_negative R.bf)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) p.left p.output rfl
  obtain ⟨ri,hi,hi',hij⟩ := hb.2 false (s₀ := 1) (R.reverse.family.exact_positive R.br)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) p.right p.input rfl
  obtain ⟨ry,hy,hy',hyj⟩ := hm.2 true (s₀ := 0) (R.reverse.family.exact_negative R.br)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) p.right p.chord rfl
  exact ⟨⟨rx,ro,hx,ho,hx',ho',hxj,hoj,continuationGlobalClosedStripJets_of_twoEnds p.left
    p.chord.property.2.2.1 p.output.property.2.2.1 hx ho hxj hoj⟩,
    ⟨ri,ry,hi,hy,hi',hy',hij,hyj,continuationGlobalClosedStripJets_of_twoEnds p.right
    p.input.property.2.2.1 p.chord.property.2.2.1 hi hy hij hyj⟩⟩

theorem outer_jets (hb : BaseWeight R δ) (hm : MiddleWeight R δ)
    {T : ℝ} (hT : W.start ≤ T) (v : sol p T) :
    MemLp (stripJet δ (fun z : Point ↦ (J) (stripMap v.map z) -
      (J) (stripMap (p.preglue T) z))) 4 ν := by
  have he : EndpointEndJets R.base R.lower R.upper δ := by
    intro K l u i o d t h hl hu w g hg
    exact hb.2 d h hl hu w g hg
  have hv := RelativeContinuationFredholm.compactRelative_fullEndJets_of_endpointSupplier
    R.forward R.reverse R.bf R.br (T,R.c) he (input := p.input) (output := p.output) v
  obtain ⟨hl,hr⟩ := matched_jets (p := p) hb hm
  have h := (W.atLength T hT).good
  exact composition_ambientDifference_memLp (x := p.input) (y := p.output) (R := T)
    p.left p.right v hl hr hv _ h.smooth
    (fun z hz h' ↦ (h.read z hz).trans (formula_left _ _ _ h'))
    (fun z hz h' ↦ (h.read z hz).trans (formula_right _ _ _ h'))
    J (J).contMDiff 4

end JainFirst.Unconditional.CompactCompositionCoverage
