module
public import JainFirst.Unconditional.CompactEndInverse.Marked
public import JainFirst.Unconditional.CompactCompositionCoverage.Branch
public import JainFirst.Unconditional.MovingTotalHomotopy.Value
public import JainFirst.Unconditional.MovingTotalHomotopy.Splice
public import JainFirst.Unconditional.MovingTotalHomotopy.Shape
public import JainFirst.Unconditional.MovingTotalHomotopy.Smooth
public import JainFirst.Unconditional.ContinuationFiniteEnergy.FramedEnergy

import all JainFirst.Validation.OriginalCompactEndCentreLongitudinal
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery
import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization

/-! Recover a native relative strip from the chosen correction of a compact composition. -/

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

local instance basedPairNativeFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

open JainFirst.Unconditional.MovingTotalHomotopy
  JainFirst.Unconditional.CompactCompositionCoverage

variable {p : R.Matched} {W : CompactCompositionFrames.Family p δ}

open JainFirst.Unconditional.ContinuationFiniteEnergy
  JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

theorem pair_native (q : CompactCompositionCoverage.Tail W) (hδ : 0 < δ)
    (hb : BaseWeight R δ) (hm : MiddleWeight R δ) :
    ∀ᶠ T in atTop, ∀ h : q.start ≤ T,
      ∃ u : Relative R T p.input p.output, u.map = q.read T h := by
  obtain ⟨hl,hr⟩ := matched_jets (p := p) hb hm
  filter_upwards [p.admissible] with T ht h
  let S := W.equation T (q.start_le.trans h)
  let x := q.state T h
  have ha := CompactEndCoverage.two_ends_longitudinal (R := R)
    (x := p.input) (y := p.output) p.left p.right hδ.le hl hr T T 1 1
    (stripMap (p.preglue T)) ht.smooth
    (fun z hz h' ↦ (ht.read z hz).trans (formula_left _ _ _ h'))
    (fun z hz h' ↦ (ht.read z hz).trans (formula_right _ _ _ h'))
  have hx : x ∈ S.tube.region := (q.capture T h).1.1
  have hz : S.sectionMap x = 0 := (q.capture T h).1.2.1
  have hr' := (q.capture T h).2.1
  have hSmooth := hr'.smooth
  have hEq := equation_of_smooth_zero S hND hδ.le hx hz hSmooth
  have hds := framedSection_physicalLongitudinal_memLp_two S hδ x hx hSmooth ha
  have hIncl : ⇑J = sphereProductInclusion (Dart E) := by
    rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hImage : range ⇑J ⊆ (sphereProductAmbientOpen (Dart E) : Set Amb) := by
    rw [hIncl]
    rintro _ ⟨y, rfl⟩
    exact sphereProductInclusion_mem_ambientOpen (Dart E) y
  have hLeft : LeftInverse (sphereProductNormalize (Dart E)) ⇑J := by
    rw [hIncl]
    exact sphereProductNormalize_inclusion (Dart E)
  have hEnergy := compactRelative_finiteEnergy_of_longitudinal_memLp
    R.forward R.reverse R.bf R.br J (sphereProductNormalize (Dart E))
    (sphereProductAmbientOpen (Dart E)).isOpen (contMDiffOn_sphereProductNormalize (Dart E))
    hImage hLeft T R.c (S.tube.map x) hSmooth hEq hds
  exact ⟨⟨S.tube.map x,fun t ↦ (hr'.ends t).1,fun t ↦ (hr'.ends t).2,
    fun t ↦ (hr'.boundary t).1,fun t ↦ (hr'.boundary t).2,hSmooth,hEq,hEnergy⟩,rfl⟩


end JainFirst.Unconditional.CompactBasedHomotopies
