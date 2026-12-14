module
public import JainFirst.Unconditional.CompactEndInverse.Marked
public import JainFirst.Unconditional.SelectedTorusError.Word
public import JainFirst.Unconditional.CompactBasedHomotopies.Subsequence

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Validation.OriginalCompactMatchedCorrectionLimits

/-! Both types of level use the same end keys and the same cap function. -/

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

local instance basedLevelFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

theorem signed_area {x y : R.Outer} {P : Floer.ContinuationData Form}
    (w : ContinuationStrip P (fun _ ↦ R.lower) (fun _ ↦ R.upper) x.val y.val) :
    TorusHomotopy.area Form w.map = w.energy - CompactCorrection.correction w := by
  exact (sub_sub_cancel w.energy (TorusHomotopy.area Form w.map)).symm

theorem level_class (H : Readings R δ) (hs : Supplied R δ)
    {A : closedCl →ₗ[ℤ] ℝ} (ha : ReadsArea labels Form A) :
    ∃ c : R.Outer → ℝ, ∀ {x y : R.Outer} {a : ℝ} {k : ℤ}, steps x y a k →
      ∃ B : closedCl, (records x y) B k ∧ a = A B + c x - c y := by
  obtain ⟨c,hc⟩ := common_caps ha R.transverse.low_support R.transverse.high_support
  refine ⟨fun x ↦ c x.val,?_⟩
  rintro x y a k (⟨u,hi,rfl,rfl⟩ | ⟨t,v,ht,hv,rfl,rfl⟩)
  · have hm := compact_measured_one_of_isolated hs
      (i := x) (o := y) (fun w ↦ H.face w) u.val u.property hi
    refine ⟨cl u.val.toContinuation,hm,?_⟩
    exact (signed_area (R := R) (x := x) (y := y) u.val.toContinuation).trans
      (hc x y u.val.toContinuation
        (autonomous_exact (R := R) H.calibrated.outer (x := x) (y := y) u.val.toContinuation))
  refine ⟨cl v,hv,?_⟩
  exact (signed_area (R := R) (x := x) (y := y) v).trans
    (hc x y v (finite_exact H.calibrated.outer ht.le v))


end JainFirst.Unconditional.SelectedTorusError
