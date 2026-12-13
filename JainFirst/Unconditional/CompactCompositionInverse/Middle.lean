module

public import JainFirst.Unconditional.CompactCompositionInverse.Defect

/-! Stationary model and both trace identifications on the same growing middle region. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionInverse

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

local instance compactMiddleFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactMiddleDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactMiddleDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactMiddleJetProper : ProperSpace Jet := by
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

local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Triple" => (Fibre × Fibre × Fibre)
local notation "Symbol" => Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν

theorem central_model {gap : ℝ} (hδ : 0 ≤ δ) (hg : δ < gap)
    (hSpec : EndSpectralRealization R.middle R.transverse.low R.transverse.high
      (chordFlow R.middle 0) p.chord gap) :
    Nonempty (Model W 1) := by
  let _ := R.transverse.low_boundaryless
  let _ := R.transverse.high_boundaryless
  let N := atChord p
  have hl := R.transverse.nondegenerate.1
  have hu := R.transverse.nondegenerate.2.1
  have hs := R.transverse.low_support
  have ht := R.transverse.high_support
  obtain ⟨M,hm,hds,hI⟩ :=
    N.stationary hσ R.transverse.low R.transverse.high hl hu hs ht hδ hg hSpec
  obtain ⟨L,hL,hB⟩ := control_middle W
  let B := fun T ↦ N.fromModel hND (restored W T).tube
  let G := fun T ↦ N.toModel hND (restored W T).tube
  refine ⟨⟨N.planes,stripSmoothWeightSpliceSymbol M δ,hds,hI,B,G,L,L,L,L,hL,hL,hL,hL,?_,?_⟩⟩
  · filter_upwards [hB,centre_small W 1 zero_lt_one] with T hb h
    let S := restored W T
    have low (s) (hz : (s,0) ∈ (Ω T)) :
        MapsTo (B T (s,0)) (N.planes false s) (S.planes false s) ∧
        MapsTo (G T (s,0)) (S.planes false s) (N.planes false s) := by
      have hm : stripMap (S.tube.map 0) (s,0) ∈ R.lower := by
        change S.tube.map 0 (stripParameter s,chordParameter 0) ∈ R.lower
        rw [show chordParameter (0 : ℝ) = chordStart from projIcc_of_mem zero_le_one chordStart.property]
        exact (S.full_sides _ S.tube.zero_mem_region s).1
      exact N.lower_planes S.tube hσ _ hl hs s hm (S.lower_tangent 0 S.tube.zero_mem_core s)
        (h _ ⟨hz,show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩⟩).1
    have high (s) (hz : (s,1) ∈ (Ω T)) :
        MapsTo (B T (s,1)) (N.planes true s) (S.planes true s) ∧
        MapsTo (G T (s,1)) (S.planes true s) (N.planes true s) := by
      have hm : stripMap (S.tube.map 0) (s,1) ∈ R.upper := by
        change S.tube.map 0 (stripParameter s,chordParameter 1) ∈ R.upper
        rw [show chordParameter (1 : ℝ) = chordFinish from projIcc_of_mem zero_le_one chordFinish.property]
        exact (S.full_sides _ S.tube.zero_mem_region s).2
      exact N.upper_planes S.tube hσ _ hu ht s hm (S.upper_tangent 0 S.tube.zero_mem_core s)
        (h _ ⟨hz,show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩⟩).1
    refine ⟨hb.2.1,hb.1,fun s ↦ ⟨fun hz ↦ (low s hz).1,fun hz ↦ (high s hz).1⟩,
      fun s ↦ ⟨fun hz ↦ (low s hz).2,fun hz ↦ (high s hz).2⟩,?_,?_⟩
    · intro z hz x
      exact (N.invertible hND S.tube hz.2 (h _ hz).1).inverse_apply_self x
    · intro z hz
      have hw := hb.2.2 z hz
      exact ⟨hw.2.2.1,hw.2.2.2.1,hw.1,hw.2.1⟩
  · intro ε hε
    filter_upwards [middle_defect W M hm ε hε] with T ht
    filter_upwards [ht] with z hz hp
    change ‖_ - (B T z).comp (stripSmoothWeightSpliceSymbol M δ
      (z + ((0 : ℝ),0)))‖ ≤ ε
    rw [show ((0:ℝ),(0:ℝ)) = (0 : Point) from rfl,add_zero]
    exact hz hp

end JainFirst.Unconditional.CompactCompositionInverse
