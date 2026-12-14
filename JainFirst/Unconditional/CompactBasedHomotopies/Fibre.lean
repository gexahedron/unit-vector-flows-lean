module
public import JainFirst.Unconditional.CompactEndInverse.Marked
public import JainFirst.Unconditional.MovingTotalHomotopy.Near

/-! The compact relative fibre with a fixed perturbation and its intrinsic index-zero locus. -/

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

local instance basedFibreFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
def point (i o : R.Outer) (t : ℝ) (w : Relative R t i o) : FibreAt i o :=
  ⟨(atPoint i o) (t,R.c) w,rfl⟩

def zeroLocus (i o : R.Outer) : Set (FibreAt i o) :=
  {z | ∃ (t : ℝ) (w : Relative R t i o), MeasuredAt R i o w 0 ∧ point (R := R) i o t w = z}

def positiveZeroLocus (i o : R.Outer) : Set (FibreAt i o) :=
  {z | 0 < (readTime z) ∧ z ∈ zeroLocus (R := R) i o}

theorem point_of_frozen {i o : R.Outer} (z : FibreAt i o) :
    ∃ (t : ℝ) (w : Relative R t i o), point (R := R) i o t w = z := by
  obtain ⟨⟨⟨⟨t,c'⟩,f⟩,w,hw⟩,hc⟩ := z
  change c' = R.c at hc
  subst c'
  exact ⟨t,w,Subtype.ext (Subtype.ext (Prod.ext rfl hw))⟩

theorem frozen_ext {i o : R.Outer} {x y : FibreAt i o}
    (ht : readTime x = readTime y) (hm : readMap x = readMap y) : x = y := by
  have hc : x.val.val.1.2 = y.val.val.1.2 := x.property.trans y.property.symm
  exact Subtype.ext (Subtype.ext (Prod.ext (Prod.ext ht hc) hm))

theorem frozen_time_continuous (i o : R.Outer) :
    Continuous (fun z : FibreAt i o ↦ readTime z) :=
  (continuous_nativeTime Fam Lo Hi i.val o.val).comp continuous_subtype_val

theorem frozen_map_continuous (i o : R.Outer) :
    Continuous (fun z : FibreAt i o ↦ readMap z) :=
  (continuous_nativeMap Fam Lo Hi i.val o.val).comp continuous_subtype_val

theorem frozen_countable (i o : R.Outer) :
    SecondCountableTopology (FibreAt i o) := by
  let : SecondCountableTopology Λ := JainFirst.Analysis.secondCountableTopology_hilbertParameters
  let : SecondCountableTopology (NativeCarrier Fam Lo Hi i.val o.val) :=
    nativeCarrier_secondCountable Fam Lo Hi i.val o.val
  infer_instance

end JainFirst.Unconditional.CompactBasedHomotopies
