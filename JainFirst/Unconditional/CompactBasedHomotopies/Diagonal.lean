module
public import JainFirst.Unconditional.CompactEndInverse.Marked
public import JainFirst.Unconditional.CompactBasedHomotopies.Charts
public import JainFirst.Unconditional.MovingTotalHomotopy.Germ
public import JainFirst.Unconditional.CompactRelativeEnergy.Energy
public import JainFirst.Unconditional.CompactBasedHomotopies.Stationary

import all JainFirst.Validation.OriginalCompactIdentityFaceDiagonal
import JainFirst.Validation.OriginalCompactIdentityFaceConverse
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
import all JainFirst.Floer.HamiltonianStationaryStripCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! The length-zero boundary has one point on a diagonal entry and none off the diagonal. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactBasedHomotopies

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

local instance basedDiagonalFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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


open JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart
open TopologicalSpace

local notation "Fam" => (fun b : Param ↦
  selectedCompactRelativeData R.forward R.reverse R.bf R.br (Prod.fst b) (Prod.snd b))
local notation "Lo" => (fun (_ : Param) (_ : ChordInterval) ↦ R.lower)
local notation "Hi" => (fun (_ : Param) (_ : ChordInterval) ↦ R.upper)
local notation "FibreAt" i:max o:max => NativeAt (nativeParameter Fam Lo Hi
  (Subtype.val i) (Subtype.val o)) R.c
local notation "readTime" z:max => Prod.fst (Prod.fst (Subtype.val (Subtype.val z)))
local notation "readMap" z:max => Prod.snd (Subtype.val (Subtype.val z))
local notation "atPoint" i:max o:max => nativePoint Fam Lo Hi (Subtype.val i) (Subtype.val o)
local notation "frozen" i:max o:max => point (R := R) i o
local notation "zerosAt" i:max o:max => zeroLocus (R := R) i o
local notation "posZeros" i:max o:max => positiveZeroLocus (R := R) i o

open RelativeIdentityRegularity RelativeContinuationFredholm ContinuationNearbyCoordinates
  Pairwise.NativeSelectedContinuationFredholm
attribute [local instance] matchedBasedNeckLpFour matchedBasedNeckStateNormedSpace
variable [Nonempty (Dart E)]

theorem stationary_characterization
    (h₀ : (Low).Valid hND) (h₁ : (High).Valid hND) (hw : BaseWeight R δ)
    (hId : IdentityRegular R δ)
    {i o : R.Outer} (z : FibreAt i o) (ht : readTime z = 0) (hz : z ∈ (zerosAt i o)) :
    i = o ∧ ∀ u : Square, (readMap z) u = i.val u.2 := by
  obtain ⟨t,v,hv,rfl⟩ := hz
  change t = 0 at ht
  subst t
  exact (face_index h₀ h₁ hw hId v hv).2 rfl

theorem stationary_end
    (h₀ : (Low).Valid hND) (h₁ : (High).Valid hND) (hw : BaseWeight R δ)
    (hId : IdentityRegular R δ) (hreg : FibreRegular R δ) (i : R.Outer) :
    ∃ w : Relative R 0 i i, w.polygonClass = 0 ∧
      TimeGerm (fun z : FibreAt i i ↦ readTime z) ((frozen i i) 0 w) ∧
      (∀ᶠ z in 𝓝 ((frozen i i) 0 w), z ∈ (zerosAt i i)) ∧
      ∀ z ∈ (zerosAt i i), readTime z = 0 → z = (frozen i i) 0 w := by
  have hd : R.datum 0 = Floer.ContinuationData.ofStripData R.base :=
    selectedCompactRelativeData_identity R.forward R.reverse R.bf R.br R.c
  obtain ⟨w,hm,hcl⟩ : ∃ w : Relative R 0 i i,
      w.map = (chordStationaryStrip R.base i).map ∧ w.polygonClass = 0 := by
    unfold Relative
    rw [hd]
    exact ⟨(chordStationaryStrip R.base i).toContinuation,rfl,by
      rw [Strip.toContinuation_polygonClass,chordStationaryStrip_polygonClass_zero]⟩
  obtain ⟨hk,ht⟩ := face_time h₀ h₁ hw hId i w hm
  refine ⟨w,hcl,ht,(zero_chart h₀ h₁ hw hreg le_rfl w hk).2,?_⟩
  intro z hz htz
  refine frozen_ext (R := R) (i := i) (o := i) htz ?_
  change (readMap z) = w.map
  rw [hm]
  exact ContinuousMap.ext (stationary_characterization h₀ h₁ hw hId z htz hz).2

end JainFirst.Unconditional.CompactBasedHomotopies
