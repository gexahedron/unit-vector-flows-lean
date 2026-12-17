module
public import JainFirst.Unconditional.CompactEndInverse.Compare
public import JainFirst.Unconditional.CompactEndInverse.Spectral
public import JainFirst.Unconditional.CompactEndInverse.Combine
public import JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndPhase.Component
public import JainFirst.Unconditional.MovingEndInverse.NeckControl
public import JainFirst.Unconditional.MovingEndInverse.Stable
public import JainFirst.Unconditional.CompactEndInverse.Centre

public import JainFirst.Unconditional.CompactCompositionInverse.Reader
public import JainFirst.Unconditional.CompactCompositionInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Chosen

import all JainFirst.Native.BlockF2ClosedCore

/-! The stationary patch uses the actual Hamiltonian flow, both trace planes and the signed end weight. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndInverse
open JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.CompactEndResidual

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

local instance compactEndStationaryFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactEndStationaryDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactEndStationaryDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactEndStationaryJetProper : ProperSpace Jet := by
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

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
open JainFirst.Unconditional.ContinuationEndJets

variable {R : RoundTrip E} {m : NondegenerateEnd R.base R.lower R.upper} {e : Breaking R}
  {δ : ℝ} (W : JainFirst.Unconditional.CompactEndFrames.Family m e δ)

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "Ω" T:max => domain (sideOf e) T
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Triple" => (Fibre × Fibre × Fibre)
local notation "Symbol" => Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν

open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField stripWeightLogDerivative)


open JainFirst.Native.Slice.Block

theorem stationary_patch (hδ : 0 ≤ δ) (hw : BaseWeight R δ) :
    ∃ B : EndPatch Fibre (fun T ↦ (memberAt W T).planes) (fun T ↦ (memberAt W T).stateSymbol)
      (sideOf e) δ 1, (stripJetOperator 0 B.X 4 B.A).IsInvertible := by
  let _ := R.transverse.low_boundaryless
  let _ := R.transverse.high_boundaryless
  let N := chartAt m e
  have hl := R.transverse.nondegenerate.1
  have hu := R.transverse.nondegenerate.2.1
  have hs := R.transverse.low_support
  have ht := R.transverse.high_support
  obtain ⟨gap,hg,hSpec⟩ := hw.1 e.chord
  obtain ⟨M₀,hm,hds,hI⟩ :=
    N.signed_at_chord hσ R.transverse.low R.transverse.high hl hu hs ht
      ((abs_breakingSlope (sideOf e) hδ).trans_lt hg.2) hSpec
  obtain ⟨B,hB,hcontrol⟩ := control_on_neck W
  let c := breakingCenter (sideOf e)
  let b := fun T (z : Point) ↦ N.fromModel hND (memberAt W T).tube (z+(c T,0))
  let a := fun T (z : Point) ↦ N.toModel hND (memberAt W T).tube (z+(c T,0))
  refine ⟨⟨N.planes,_,hds,b,a,B,B,B,B,hB,hB,hB,hB,?_,
    compare_neck W hδ M₀ hm⟩,hI⟩
  filter_upwards [hcontrol,small_on_neck W 1 zero_lt_one] with T hc h
  let S := memberAt W T
  have hmap : MapsTo (fun z : Point ↦ z+(c T,0))
      (spatialSpliceFramePatch T 1 ∩ S₀) ((Ω T) ∩ S₀) := by
    intro z hz
    refine ⟨shift_mem hz.1,?_⟩
    change (z+(c T,0)).2 ∈ Icc (0:ℝ) 1
    rw [Prod.snd_add,add_zero]
    exact hz.2
  have htrace (r : ℝ) (hz : (r,0) ∈ spatialSpliceFramePatch T 1) :
      (MapsTo (b T (r,0)) (N.planes false r) (S.planes false (r+c T)) ∧
        MapsTo (a T (r,0)) (S.planes false (r+c T)) (N.planes false r)) ∧
      (MapsTo (b T (r,1)) (N.planes true r) (S.planes true (r+c T)) ∧
        MapsTo (a T (r,1)) (S.planes true (r+c T)) (N.planes true r)) := by
    have hz₀ : (r+c T,(0:ℝ)) ∈ (Ω T) ∩ S₀ := by
      have hh := hmap (x := (r,0)) ⟨hz,show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩⟩
      simpa only [Prod.mk_add_mk,add_zero] using hh
    have hz₁ : (r+c T,(1:ℝ)) ∈ (Ω T) ∩ S₀ := by
      have hh := hmap (x := (r,1)) ⟨hz,show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩⟩
      simpa only [Prod.mk_add_mk,add_zero] using hh
    have low : stripMap (S.tube.map 0) (r+c T,0) ∈ R.lower := by
      change S.tube.map 0 (stripParameter _,chordParameter 0) ∈ _
      rw [show chordParameter (0 : ℝ) = chordStart from projIcc_of_mem zero_le_one chordStart.property]
      exact (S.full_sides _ S.tube.zero_mem_region _).1
    have high : stripMap (S.tube.map 0) (r+c T,1) ∈ R.upper := by
      change S.tube.map 0 (stripParameter _,chordParameter 1) ∈ _
      rw [show chordParameter (1 : ℝ) = chordFinish from projIcc_of_mem zero_le_one chordFinish.property]
      exact (S.full_sides _ S.tube.zero_mem_region _).2
    have hlow := N.lower_planes S.tube hσ _ hl hs _ low
      (S.lower_tangent 0 S.tube.zero_mem_core _) (h _ hz₀).1
    have hhigh := N.upper_planes S.tube hσ _ hu ht _ high
      (S.upper_tangent 0 S.tube.zero_mem_core _) (h _ hz₁).1
    simpa only [b,a,Prod.mk_add_mk,add_zero,MiddleChart.planes,S] using And.intro hlow hhigh
  refine ⟨hc.2.1.comp (contDiff_id.add contDiff_const).contDiffOn hmap,
    hc.1.comp (contDiff_id.add contDiff_const).contDiffOn hmap,
    fun r ↦ ⟨fun hz ↦ (htrace r hz).1.1,fun hz ↦ (htrace r hz).2.1⟩,
    fun r ↦ ⟨fun hz ↦ (htrace r hz).1.2,fun hz ↦ (htrace r hz).2.2⟩,?_,?_⟩
  · intro z hz x
    exact (N.invertible hND S.tube (hmap hz).2 (h _ (hmap hz)).1).inverse_apply_self x
  · intro z hz
    have ho : z+(c T,0) ∈ Floer.openStrip := by
      change (z+(c T,0)).2 ∈ Ioo (0:ℝ) 1
      rw [Prod.snd_add,add_zero]
      exact hz.2
    have hw := hc.2.2 _ ⟨shift_mem hz.1,ho⟩
    unfold b a
    rw [fderiv_comp_add_right,fderiv_comp_add_right]
    exact ⟨hw.2.2.1,hw.2.2.2.1,hw.1,hw.2.1⟩

end JainFirst.Unconditional.CompactEndInverse
