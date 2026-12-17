module
public import JainFirst.Unconditional.CompactEndInverse.Marked
public import JainFirst.Unconditional.CompactBasedHomotopies.Index
public import JainFirst.Unconditional.CompactBasedHomotopies.Regular

/-! Joint regularity gives intervals at state index zero and isolated points at state index minus one. -/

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

local instance basedChartsFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

theorem zero_chart
    (h₀ : (Low).Valid hND) (h₁ : (High).Valid hND) (hw : BaseWeight R δ)
    (hreg : FibreRegular R δ)
    {i o : R.Outer} {t : ℝ} (ht : 0 ≤ t) (v : Relative R t i o) (hk : MeasuredAt R i o v 0) :
    (∃ e : OpenPartialHomeomorph (FibreAt i o) ℝ,
      (frozen i o) t v ∈ e.source ∧ e ((frozen i o) t v) = 0) ∧
    ∀ᶠ z in 𝓝 ((frozen i o) t v), z ∈ (zerosAt i o) := by
  obtain ⟨r,_,_,_,j₀,j₁,u,P,hj₀,hj₁,_,_,_,_,_,N,_,hN,C,hC⟩ := hreg i o t ht v
  have he := measured_unique h₀ h₁ i o v
    (measured_chart h₀ h₁ hw v r j₀ j₁ u P hj₀ hj₁ N hN C hC).1 hk
  obtain ⟨q,hq,hb,_,hfr,hidx,hon,_⟩ :=
    compact_finite_neck_state_index_lower_bound Low High R.forward R.reverse R.bf R.br δ
      R.lower R.upper i o t R.c v r j₀ j₁ u P N hN C hC
  obtain ⟨_,hs,_,_⟩ := P.nativeSection
  have hsN : ContDiffOn ℝ ∞ P.sectionMap N :=
    hs.mono fun _ hx ↦ ⟨(hN hx).1,mem_univ _⟩
  let : CompleteSpace (StripW1p δ P.reference.planes 4) := Submodule.topologicalClosure.completeSpace _
  have htq : q.val.2.1 = t := congrArg Prod.fst hb
  refine ⟨(C.real_near_point R.c ((frozen i o) t v) q hq hsN (by
    rw [htq]
    exact ⟨hfr,hon,hidx.trans (by omega)⟩)).1,?_⟩
  have hnear := C.regular_near_point R.c ((frozen i o) t v) q hq hsN
    (k := P.linearization.index + 1) (by rw [htq]; exact ⟨hfr,hon,hidx⟩)
  filter_upwards [hnear] with z hz
  obtain ⟨t',v',rfl⟩ := point_of_frozen (R := R) (i := i) (o := o) z
  exact ⟨t',v',he ▸ (measured_chart h₀ h₁ hw v' r j₀ j₁ u P hj₀ hj₁ N hN C hz).1,rfl⟩

theorem positive_intervals
    (h₀ : (Low).Valid hND) (h₁ : (High).Valid hND) (hw : BaseWeight R δ)
    (hreg : FibreRegular R δ) (i o : R.Outer) :
    JainFirst.Topology.ProperRay.LocallyReal (posZeros i o) := by
  apply real_open_locus
  rintro _ ⟨ht,t,v,hk,rfl⟩
  change 0 < t at ht
  obtain ⟨he,hz⟩ := zero_chart h₀ h₁ hw hreg ht.le v hk
  refine ⟨he,?_⟩
  have hc := (frozen_time_continuous (R := R) i o).continuousAt (x := (frozen i o) t v)
  filter_upwards [hz,hc.eventually (lt_mem_nhds ht)] with y hy hty
  exact ⟨hty,hy⟩

theorem negative_isolated
    (h₀ : (Low).Valid hND) (h₁ : (High).Valid hND) (hw : BaseWeight R δ)
    (hreg : FibreRegular R δ)
    {i o : R.Outer} {t : ℝ} (ht : 0 ≤ t) (v : Relative R t i o) (hk : MeasuredAt R i o v (-1)) :
    ∀ᶠ z in 𝓝 ((frozen i o) t v), z = (frozen i o) t v := by
  obtain ⟨r,_,_,_,j₀,j₁,u,P,hj₀,hj₁,_,_,_,_,_,N,_,hN,C,hC⟩ := hreg i o t ht v
  have he := measured_unique h₀ h₁ i o v
    (measured_chart h₀ h₁ hw v r j₀ j₁ u P hj₀ hj₁ N hN C hC).1 hk
  obtain ⟨q,hq,hb,_,hfr,hidx,hon,_⟩ :=
    compact_finite_neck_state_index_lower_bound Low High R.forward R.reverse R.bf R.br δ
      R.lower R.upper i o t R.c v r j₀ j₁ u P N hN C hC
  obtain ⟨_,hs,_,_⟩ := P.nativeSection
  have hsN : ContDiffOn ℝ ∞ P.sectionMap N :=
    hs.mono fun _ hx ↦ ⟨(hN hx).1,mem_univ _⟩
  let : CompleteSpace (StripW1p δ P.reference.planes 4) := Submodule.topologicalClosure.completeSpace _
  have htq : q.val.2.1 = t := congrArg Prod.fst hb
  have hqc : q.val.2.2 = R.c := congrArg Prod.snd hb
  have hh := C.isolated_in_fibre q (hsN.contDiffAt (C.sourceDomain_open.mem_nhds q.property.1))
    (by rw [htq,hqc]; exact ⟨hfr,hon,hidx.trans (by omega)⟩)
  rw [hq] at hh
  have hc : ContinuousAt (fun z : FibreAt i o ↦ z.val) ((frozen i o) t v) :=
    continuous_subtype_val.continuousAt
  filter_upwards [hc.eventually hh] with z hz
  exact Subtype.ext (hz (z.property.trans hqc.symm))

end JainFirst.Unconditional.CompactBasedHomotopies
