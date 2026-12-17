module
public import JainFirst.Unconditional.CompactEndInverse.Member
public import JainFirst.Unconditional.CompactEndInverse.Measured
public import JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndPhase.Component
public import JainFirst.Unconditional.MovingEndInverse.NeckControl
public import JainFirst.Unconditional.MovingEndInverse.Stable
public import JainFirst.Unconditional.CompactEndInverse.Centre

public import JainFirst.Unconditional.CompactCompositionInverse.Reader
public import JainFirst.Unconditional.CompactCompositionInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Chosen

import all JainFirst.Native.BlockF2ClosedCore

/-! The regular marked zero of the selected compact fibre supplies its exact index minus one member. -/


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

local instance compactEndMarkedFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactEndMarkedDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactEndMarkedDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactEndMarkedJetProper : ProperSpace Jet := by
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

theorem brane_eq (L : BraneData Iₛ Target)
    (j : SmoothEmbedding L.model Iₛ ∞ L.carrier Target)
    (hj : (j : L.carrier → Target) = L.embedding) :
    cobordismFixedBoundary_embeddingBrane j = L := by
  cases L
  simp only [cobordismFixedBoundary_embeddingBrane,hj]

def FibreRegular (R : RoundTrip E) (δ : ℝ) : Prop :=
  CompactFibreRegular R.transverse.low R.transverse.high R.forward R.reverse R.bf R.br
    δ R.lower R.upper R.c

theorem marked_member [Nonempty (Dart E)]
    (h₀ : (Low).Valid hND) (h₁ : (High).Valid hND) (hw : BaseWeight R δ)
    (hreg : FibreRegular R δ)
    {t : ℝ} (ht : 0 ≤ t) (i o : R.Outer)
    (v : Relative R t i o) (hi : MeasuredAt R i o v (-1)) :
    MemberModel v δ := by
  have := R.transverse.low_boundaryless
  have := R.transverse.high_boundaryless
  obtain ⟨r,w,_,_,j₀,j₁,u,P,hj₀,hj₁,_,⟨G⟩,_,_,_,N,_,hN,C,hC⟩ := hreg i o t ht v
  obtain ⟨q,hq,htq,hm,_,_,hon,_,hf,_,_⟩ := compact_finite_neck_state_index_lower_bound Low High
    R.forward R.reverse R.bf R.br δ R.lower R.upper i o t R.c v r j₀ j₁ u P N hN C hC
  have ht' : t ∈ Ioo (r.1-1) (r.1+1) := by
    have hh := (hN q.property.1).2
    rw [htq] at hh
    exact hh
  have hk : MeasuredAt R i o v (fderiv ℝ (fun y ↦ P.sectionMap (y,(t,R.c))) q.val.1).index := by
    exact represents_based_finite Low High R.forward R.reverse R.bf R.br R.c δ
      R.transverse.low_support R.transverse.high_support h₀ h₁ hw
      ⟨t,i,o,v,rfl,rfl,rfl,r,j₀,j₁,u,P,hj₀,hj₁,Or.inr ⟨N,hN,C,hC,q,hq,rfl⟩⟩
  obtain ⟨_,hg,_⟩ := hw.1 i
  exact member_model P G hg.1.le (brane_eq _ _ hj₀) (brane_eq _ _ hj₁) ht' v q.val.1
    (hN q.property.1).1 hm ((jets hw).1 v) hf (measured_unique h₀ h₁ i o v hk hi) hon

end JainFirst.Unconditional.CompactEndInverse
