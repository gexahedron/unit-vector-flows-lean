module
public import JainFirst.Unconditional.CompactEndInverse.Marked
public import JainFirst.Unconditional.CompactBasedHomotopies.Fibre

/-! The registered state index at every regular marked zero of a compact relative section. -/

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

local instance basedIndexFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

variable [Nonempty (Dart E)]

theorem measured_chart
    (h₀ : (Low).Valid hND) (h₁ : (High).Valid hND) (hw : BaseWeight R δ)
    {i o : R.Outer} {t : ℝ} (v : Relative R t i o)
    (r : Param)
    (j₀ : SmoothEmbedding (Low).model Iₛ ∞ (Low).carrier Target)
    (j₁ : SmoothEmbedding (High).model Iₛ ∞ (High).carrier Target)
    (u : ContinuationStrip (Fam r) (fun _ ↦ range j₀) (fun _ ↦ range j₁) i.val o.val)
    (P : RetainedCompactSectionConstruction R.forward R.reverse R.bf R.br r j₀ j₁ u δ)
    (hj₀ : (j₀ : (Low).carrier → Target) = (Low).embedding)
    (hj₁ : (j₁ : (High).carrier → Target) = (High).embedding)
    (N : Set ((StripW1p δ P.reference.planes 4) × Param))
    (hN : N ⊆ P.reference.tube.region ×ˢ compactNeckNeighborhood r.1)
    (C : OriginalZeroChart (nativeTime Fam Lo Hi i.val o.val)
      (nativeParameter Fam Lo Hi i.val o.val) (nativeMap Fam Lo Hi i.val o.val)
      P.sectionMap (fun x : StripW1p δ P.reference.planes 4 × Param ↦
        P.reference.tube.map x.1) N)
    (hz : C.RegularAt (P.linearization.index + 1) ((frozen i o) t v).val) :
    MeasuredAt R i o v P.linearization.index ∧ -1 ≤ P.linearization.index := by
  have := R.transverse.low_boundaryless
  have := R.transverse.high_boundaryless
  obtain ⟨q,hq,_,_,_,_,_,_,_,hi,hle⟩ :=
    compact_finite_neck_state_index_lower_bound Low High R.forward R.reverse R.bf R.br δ
      R.lower R.upper i o t R.c v r j₀ j₁ u P N hN C hz
  exact ⟨represents_based_finite Low High R.forward R.reverse R.bf R.br R.c δ
    R.transverse.low_support R.transverse.high_support h₀ h₁ hw
    ⟨t,i,o,v,rfl,rfl,rfl,r,j₀,j₁,u,P,hj₀,hj₁,Or.inr ⟨N,hN,C,hz,q,hq,hi.symm⟩⟩,hi ▸ hle⟩

theorem finite_mark
    (h₀ : (Low).Valid hND) (h₁ : (High).Valid hND) (hw : BaseWeight R δ)
    (hreg : FibreRegular R δ)
    {i o : R.Outer} {t : ℝ} (ht : 0 ≤ t) (v : Relative R t i o) :
    ∃ k, MeasuredAt R i o v k ∧ -1 ≤ k := by
  obtain ⟨r,_,_,_,j₀,j₁,u,P,hj₀,hj₁,_,_,_,_,_,N,_,hN,C,hC⟩ := hreg i o t ht v
  exact ⟨_,measured_chart h₀ h₁ hw v r j₀ j₁ u P hj₀ hj₁ N hN C hC⟩

end JainFirst.Unconditional.CompactBasedHomotopies
