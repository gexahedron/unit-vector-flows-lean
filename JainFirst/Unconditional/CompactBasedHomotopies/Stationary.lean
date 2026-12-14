module
public import JainFirst.Unconditional.CompactEndInverse.Marked
public import JainFirst.Unconditional.CompactBasedHomotopies.Charts
public import JainFirst.Unconditional.MovingTotalHomotopy.Germ
public import JainFirst.Unconditional.CompactRelativeEnergy.Energy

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

/-! Characterize the length-zero solutions at the registered index and recover the physical time coordinate. -/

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

local instance basedStationaryFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

def IdentityRegular (R : RoundTrip E) (δ : ℝ) : Prop :=
  ∀ {i o : R.Outer} (w : Relative R 0 i o),
    CompactIdentityRegularAt R.transverse.low R.transverse.high R.forward R.reverse
      R.bf R.br (0,R.c) δ R.lower R.upper w.map i.val o.val

theorem face_index
    (h₀ : (Low).Valid hND) (h₁ : (High).Valid hND) (hw : BaseWeight R δ)
    (hId : IdentityRegular R δ)
    {i o : R.Outer} (w : Relative R 0 i o) {k : ℤ} (hk : MeasuredAt R i o w k) :
    0 ≤ k ∧ (k = 0 → i = o ∧ ∀ z : Square, w.map z = i.val z.2) := by
  have := R.transverse.low_boundaryless
  have := R.transverse.high_boundaryless
  obtain ⟨j₀,j₁,u,P,hj₀,hj₁,hu,_,hF,_,_,_,hon⟩ := hId w
  let L := fderiv ℝ (fun x : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (x,(0,R.c))) 0
  have hLev := CompactRelativeEnergy.measured_level Low High
    R.forward R.reverse R.bf R.br R.c δ R.transverse.low_support R.transverse.high_support
    i o 0 w L.index ⟨(0,R.c),j₀,j₁,u,P,hj₀,hj₁,Or.inl ⟨rfl,hu,hF,rfl⟩⟩
  have hm : MeasuredAt R i o w L.index := represents_based_finite Low High R.forward R.reverse
    R.bf R.br R.c δ R.transverse.low_support R.transverse.high_support h₀ h₁ hw hLev
  have h := measured_unique h₀ h₁ i o w hm hk
  constructor
  · rw [← h,L.index_of_surjective hon]
    exact Int.natCast_nonneg _
  intro hz
  rw [h.trans hz] at hLev
  exact compact_identity_stationary_of_measured_zero
    (i := i) (o := o) Low High R.forward R.reverse R.bf R.br R.c δ
    R.transverse.low_support R.transverse.high_support h₀ h₁ hw w (hId w) hLev

theorem face_time
    (h₀ : (Low).Valid hND) (h₁ : (High).Valid hND) (hw : BaseWeight R δ)
    (hId : IdentityRegular R δ)
    (i : R.Outer) (w : Relative R 0 i i) (hd : w.map = (chordStationaryStrip R.base i).map) :
    MeasuredAt R i i w 0 ∧ TimeGerm (fun z : FibreAt i i ↦ readTime z) ((frozen i i) 0 w) := by
  have := R.transverse.low_boundaryless
  have := R.transverse.high_boundaryless
  obtain ⟨j₀,j₁,u,P,hj₀,hj₁,hu,_,hF,_,_,hChart,hon⟩ := hId w
  let L := fderiv ℝ (fun x : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (x,(0,R.c))) 0
  have hLev := CompactRelativeEnergy.measured_level Low High
    R.forward R.reverse R.bf R.br R.c δ R.transverse.low_support R.transverse.high_support
    i i 0 w L.index ⟨(0,R.c),j₀,j₁,u,P,hj₀,hj₁,Or.inl ⟨rfl,hu,hF,rfl⟩⟩
  have hm : MeasuredAt R i i w L.index := represents_based_finite Low High R.forward R.reverse
    R.bf R.br R.c δ R.transverse.low_support R.transverse.high_support h₀ h₁ hw hLev
  have hzero : L.index = 0 := by
    apply diagonal_measured_index Low High R.forward R.reverse R.bf R.br R.c δ
      R.transverse.low_support R.transverse.high_support h₀ h₁ hw i
    rw [← diagonal_signed_class R.transverse.low_support R.transverse.high_support i w.map hd
      (fun t ↦ R.transverse.low_support.symm.subset (w.atLower t))
      (fun t ↦ R.transverse.high_support.symm.subset (w.atUpper t))]
    exact hLev
  refine ⟨hzero ▸ hm,?_⟩
  obtain ⟨_,hs,hZero,hD,_⟩ := P.nativeSection
  have hEq : L = P.linearization := hD.fderiv
  have hb : Bijective P.linearization :=
    P.linearization.bijective_of_surjective_of_index_eq_zero hF.finite_ker
      (hEq ▸ (show Surjective L from hon)) (hEq ▸ hzero)
  let : CompleteSpace (StripW1p δ P.reference.planes 4) := Submodule.topologicalClosure.completeSpace _
  obtain ⟨N,h0,hSub,C,_⟩ := CompactJointZeroChart.original P hChart
  let q : {x // x ∈ N ∧ P.sectionMap x = 0} := ⟨(0,(0,R.c)),h0,hZero⟩
  have hc : (C.zeroHomeomorph q).val = ((frozen i i) 0 w).val := by
    apply Subtype.ext
    refine Prod.ext (Prod.ext (C.time_readout q) (C.parameter_readout q)) ?_
    exact (C.map_readout q).trans (P.reference.map_zero.trans hu)
  have he : (C.restrictChart R.c ⟨⟨(0,0),hZero⟩,h0⟩).val = (frozen i i) 0 w := Subtype.ext hc
  have hsN : ContDiffOn ℝ ∞ P.sectionMap N :=
    hs.mono fun _ hx ↦ ⟨(hSub hx).1,mem_univ _⟩
  rw [← he]
  exact C.native_time_germ R.c h0 hZero hsN hD hb

end JainFirst.Unconditional.CompactBasedHomotopies
