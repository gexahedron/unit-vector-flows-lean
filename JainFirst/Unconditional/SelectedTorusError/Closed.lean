module
public import JainFirst.Unconditional.CompactEndInverse.Marked
public import JainFirst.Unconditional.SelectedTorusError.Word
public import JainFirst.Unconditional.CompactBasedHomotopies.Subsequence
public import JainFirst.Unconditional.SelectedTorusError.Level
public import JainFirst.Unconditional.CompactBasedHomotopies.Sew
public import JainFirst.Unconditional.FixedContinuationChain.Caps

import all JainFirst.Floer.HamiltonianStationaryStripCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative

/-! Read the signed difference with the constant strip on any closed word. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.SelectedTorusError

open JainFirst.Unconditional.CompactEndInverse
open JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.CompactEndResidual

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance basedClosedFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

variable {R : RoundTrip E} {δ : ℝ}

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Triple" => (Fibre × Fibre × Fibre)
local notation "Symbol" => Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν



open JainFirst.Unconditional.FixedContinuationChain.Compact
open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
  JainFirst.Unconditional.ContinuationActualIndex
  JainFirst.Unconditional.RelativeParameterRegularity
  JainFirst.Unconditional.RelativeHomotopyChartCover
  JainFirst.NativeInterface
  JainFirst.Pairwise.NativeRelativeContinuationSection

local notation "Low" => R.transverse.low
local notation "High" => R.transverse.high
local notation "labels" => stripLabels R.transverse.low.support R.transverse.high.support



open JainFirst.Unconditional.FixedContinuationFiniteness.CompactDebit
  JainFirst.Unconditional.FixedContinuationEnergy
  JainFirst.Unconditional.ContinuationNearbyCoordinates
  JainFirst.Unconditional.ContinuationChordEnds

local notation "cl" w:max => signedSquareClass labels false true
  (ContinuationStrip.map w)
  (fun t ↦ R.transverse.low_support.symm.subset (ContinuationStrip.atLower w t))
  (fun t ↦ R.transverse.high_support.symm.subset (ContinuationStrip.atUpper w t))
local notation "markedAt" P:max Q:max x:max y:max w:max l:max =>
  FixedContinuationChain.Compact.Represents Low High (endKey P (Subtype.val y))
    (endKey Q (Subtype.val x)) (cl w) l
local notation "closedEven" h₀:max h₁:max =>
  (∀ z : (PolygonClass.boundary (X := TopCat.of Target) labels).ker,
    Even (compactMaslov Low High h₀ h₁ z))


open JainFirst.Unconditional.CompactBasedHomotopies
  JainFirst.Unconditional.CompactHomotopyEquationPassage
  JainFirst.Unconditional.FixedContinuationFiniteness
  JainFirst.Unconditional.ContinuationChordMatching

open CategoryTheory

local notation "Form" => sphereProductForm (Dart E)
local notation "Neck" => Ici (0 : ℝ)
local notation "closedCl" => ↥(PolygonClass (TopCat.of Target) labels)
local notation "paths" => (fun t : Neck ↦ R.datum t.val)
local notation "counted" => (fun (t : Neck) (x y : R.Outer) (v : Relative R t.val x y) ↦
  MeasuredAt R x y v (-1))
local notation "steps" => TorusHomotopy.Level paths counted
local notation "records" x:max y:max => Represents Low High
  (endKey R.base (Subtype.val y)) (endKey R.base (Subtype.val x))

variable [Nonempty (Dart E)]

theorem stationary_record (H : Readings R δ) (i : R.Outer) : (records i i) 0 0 := by
  have hd : R.datum 0 = Floer.ContinuationData.ofStripData R.base :=
    selectedCompactRelativeData_identity R.forward R.reverse R.bf R.br R.c
  obtain ⟨w,hm,hcl⟩ : ∃ w : Relative R 0 i i,
      w.map = (chordStationaryStrip R.base i).map ∧ w.polygonClass = 0 := by
    unfold Relative
    rw [hd]
    exact ⟨(chordStationaryStrip R.base i).toContinuation,rfl,by
      rw [Strip.toContinuation_polygonClass,chordStationaryStrip_polygonClass_zero]⟩
  have hk := (face_time H.calibrated.low H.calibrated.high H.base H.face i w hm).1
  have hc : cl w = 0 := by
    have hc := rebase_add R.transverse.low_support R.transverse.high_support w w w
      (by rw [hcl,zero_add])
    exact (add_left_cancel ((add_zero _).trans hc)).symm
  rw [← hc]
  exact hk

variable [SimplyConnectedSpace (Dart E → UnitSphere)]

theorem closed_word (H : Readings R δ) (hs : Supplied R δ)
    (x : R.Outer) (a : ℝ) (i : ℤ)
    (h : TorusHomotopy.Matched steps x x a i) :
    ∃ μ : ℤ, 0 - i = μ ∧ 0 - a = Real.pi * (μ : ℝ) := by
  let _ := R.transverse.low_boundaryless
  let _ := R.transverse.high_boundaryless
  obtain ⟨n,u,v,s,k,hv,hu,hm,hL,rfl,rfl⟩ := enumerate h
  obtain ⟨A,ha,hcal⟩ := pair_calibration Low High (x.val chordStart)
    H.calibrated.low H.calibrated.high H.calibrated.lower H.calibrated.upper
  obtain ⟨c,hc⟩ := level_class H hs ha
  choose B hB hs' using (fun j ↦ hc (hL j))
  obtain ⟨z,hz,hk⟩ := matched_indices Low High H.calibrated.low H.calibrated.high (N := n)
    (left := fun j ↦ endKey R.base (v j).val) (right := fun j ↦ endKey R.base (u j).val)
    (A := 0) (B := B) (l := k)
    (congrArg (fun y : R.Outer ↦ endKey R.base y.val) hv)
    (congrArg (fun y : R.Outer ↦ endKey R.base y.val) hu)
    (fun j ↦ congrArg (fun y : R.Outer ↦ endKey R.base y.val) (hm j))
    (stationary_record H x) hB
  refine ⟨_,hk,?_⟩
  have he := FixedContinuationChain.matched_cap_difference c
    (a := v) (b := u) (A 0) (fun j ↦ A (B j)) hv hu hm
  rw [add_sub_cancel_right,map_zero] at he
  simp_rw [hs']
  rw [he,← map_sum]
  have heq := hcal z
  rw [hz,map_sub,map_zero] at heq
  exact heq


end JainFirst.Unconditional.SelectedTorusError
