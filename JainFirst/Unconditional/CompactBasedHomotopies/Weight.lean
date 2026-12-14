module
public import JainFirst.Unconditional.CompactEndInverse.Marked
public import JainFirst.Unconditional.CompactBasedHomotopies.Fibre
public import JainFirst.Unconditional.ContinuationLevelClass.ContinuousSquareClassSewing

import JainFirst.Floer.CompactControlledEmbeddedRetracts
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
import all JainFirst.Pairwise.ContinuationNativeLabelledClass

/-! The signed class is locally constant on the original relative fibre with fixed full endpoints. -/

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

local instance basedWeightFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

open CategoryTheory
local notation "SqClass" => ↥(PolygonClass (TopCat.of Target) (stripLabels R.lower R.upper))
local notation "readClock" i:max o:max => (fun z : FibreAt i o ↦ readTime z)
local notation "readSquare" i:max o:max => (fun z : FibreAt i o ↦ readMap z)

open AlgebraicTopology

theorem retracts (i : R.Outer) :
    Nonempty (SquareNeighborhoodRetracts Target (Dart E → Vec3) R.lower R.upper) := by
  let m := R.transverse
  have := m.low_boundaryless
  have := m.high_boundaryless
  have := m.low_manifold
  have := m.high_manifold
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding m.low.embedding
    m.nondegenerate.1.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding m.high.embedding
    m.nondegenerate.2.1.isSmoothEmbedding
  have h₀ : range j₀ = R.lower := by
    simpa only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support] using m.low_support
  have h₁ : range j₁ = R.upper := by
    simpa only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support] using m.high_support
  have hn₀ : R.lower.Nonempty := ⟨_, i.property.1⟩
  have hn₁ : R.upper.Nonempty := ⟨_, i.property.2.1⟩
  let : Nonempty Target := ⟨i.val 0⟩
  let : Nonempty m.low.carrier := range_nonempty_iff_nonempty.mp (h₀.symm ▸ hn₀)
  let : Nonempty m.high.carrier := range_nonempty_iff_nonempty.mp (h₁.symm ▸ hn₁)
  have hr := nonempty_squareNeighborhoodRetracts_of_ambientEmbedding
    (cobordismFixedBoundary_sphereProductInclusion (Dart E)) j₀ j₁
  exact (congrArg₂ (fun A B : Set Target ↦
    Nonempty (SquareNeighborhoodRetracts Target (Dart E → Vec3) A B)) h₀ h₁) ▸ hr

theorem signed_near (hl : IsClosed R.lower) (hu : IsClosed R.upper)
    {i o : R.Outer} {t : ℝ} (u : Relative R t i o) :
    ∃ ε > 0, ∀ {s : ℝ} (v : Relative R s i o),
      dist v.map u.map < ε → v.polygonClass = u.polygonClass := by
  obtain ⟨r⟩ := retracts (R := R) i
  obtain ⟨ε,hε,h⟩ := r.exists_pos_fixed_end_homotopy_near_compact
    (K := range u.map) (isCompact_range u.map.continuous) hl hu
  refine ⟨ε,hε,?_⟩
  intro s v hd
  have hc : ∀ z, dist (u.map z) (v.map z) < ε := fun z ↦
    (dist_comm _ _).trans_lt ((ContinuousMap.dist_lt_iff hε).mp hd z)
  obtain ⟨H,h₀,h₁,hf⟩ := h u.map v.map Subset.rfl u.atLower u.atUpper v.atLower v.atUpper hc
  symm
  exact signedSquareClass_eq_of_fixed_end_homotopy (stripLabels R.lower R.upper) false true
    u.map v.map u.atLower u.atUpper v.atLower v.atUpper H o.val i.val h₀ h₁
    (fun τ t ↦ (hf 0 (fun j ↦ (u.atOutput j).trans (v.atOutput j).symm) τ t).trans
      (u.atOutput t))
    (fun τ t ↦ (hf 1 (fun j ↦ (u.atInput j).trans (v.atInput j).symm) τ t).trans
      (u.atInput t))

def Carries (i o : R.Outer) {k : Type} (f : SqClass → k) (w : FibreAt i o → k) : Prop :=
  IsLocallyConstant w ∧ ∀ (t : ℝ) (u : Relative R t i o),
    w ((frozen i o) t u) = f u.polygonClass

theorem based_weight (hl : IsClosed R.lower) (hu : IsClosed R.upper)
    (i o : R.Outer) {k : Type} (f : SqClass → k) :
    ∃ w, Carries (R := R) i o f w := by
  choose T u he using fun z : FibreAt i o ↦ point_of_frozen (R := R) (i := i) (o := o) z
  have hm (z : FibreAt i o) : (u z).map = readMap z :=
    congrArg (readSquare i o) (he z)
  let w := fun z : FibreAt i o ↦ f (u z).polygonClass
  refine ⟨w,(IsLocallyConstant.iff_eventually_eq w).2 ?_,?_⟩
  · intro z
    obtain ⟨ε,hε,h⟩ := signed_near hl hu (u z)
    have hd : ∀ᶠ y in 𝓝 z, dist (readMap y) (readMap z) < ε :=
      ((frozen_map_continuous (R := R) i o).tendsto z).eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [hd] with y hy
    exact congrArg f (h (u y) (by rw [hm,hm]; exact hy))
  intro t v
  obtain ⟨ε,hε,h⟩ := signed_near hl hu v
  exact congrArg f (h (u ((frozen i o) t v)) (by rw [hm]; exact (dist_self _).trans_lt hε))


end JainFirst.Unconditional.CompactBasedHomotopies
