module

public import JainFirst.Validation.OriginalCompactMatchedClampedReadout
public import JainFirst.Unconditional.ContinuationActualIndex.CompactRegular
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalFrameIndex
import all JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactChart
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Pairwise.NativeSelectedContinuationUniversalReadout

/-! Compare the given physical operator with the calibrated section at
the very same centre. No universal Sard choice, offset bound, or
assertion about the complex structure of a different datum is used. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationSection JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Pairwise.NativeSelectedContinuationZeroCharts JainFirst.Pairwise.NativeSelectedContinuationUniversal

open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open JainFirst.Unconditional.ContinuationActualIndexAttachment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => D → R²
local notation "A" => D → Vec3
local notation "ModelTarget[" n "]" => n → UnitSphere
local notation "Target" => ModelTarget[D]
local notation "I" => sphereProductModel D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre A
local notation "Jet" => Feature × (Point →L[ℝ] Feature)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local instance matchedKeptOSameCentreLpFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance matchedCentreFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  infer_instance

local instance matchedCentreFeatureComplete : CompleteSpace Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  exact FiniteDimensional.completeSpace ℝ Feature

local instance matchedCentreJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "hω" => sphereProductForm_isSymplectic D
variable {D₀ : ContinuationData (sphereProductForm D)} {Pminus Pplus : StripData (sphereProductForm D)}
  {O K : Set ModelTarget[D]}

/-- A comparison section at a prescribed solution, even before a
regularity choice. This also exposes the literal physical jet identity. -/
theorem compact_physical_comparator
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (a₀ : HilbertParameters) (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (hLag₀ : (hω).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : (hω).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (input : HamiltonianChord Pplus (range j₀) (range j₁))
    (output : HamiltonianChord Pminus (range j₀) (range j₁))
    (u : ContinuationStrip (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    {δ gapPos gapNeg : ℝ} (hPos : AdmissibleWeight δ gapPos) (hNeg : AdmissibleWeight δ gapNeg)
    (hSpecPos : EndSpectralRealization Pplus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pplus 0) input gapPos)
    (hSpecNeg : EndSpectralRealization Pminus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pminus 0) output gapNeg)
    (hEnd : ContinuationStripFullEndJets u δ) :
    ∃ (planes : Bool → ℝ → Submodule ℝ Fibre) (S : SpatialStripTube I (M := Target) δ planes)
      (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4),
      S.map 0 = u.map ∧
      (∀ s v, S.frame 0 (s,0) v ∈ planes false s ↔
        (cobordismFixedBoundary_embeddingBrane j₀).TangentAt (stripMap (S.map 0) (s,0)) v) ∧
      (∀ s v, S.frame 0 (s,1) v ∈ planes true s ↔
        (cobordismFixedBoundary_embeddingBrane j₁).TangentAt (stripMap (S.map 0) (s,1)) v) ∧
      IsPhysicalState S (family.data a₀) L ∧ L.IsFredholm ∧
      HasIndex (cobordismFixedBoundary_embeddingBrane j₀) (cobordismFixedBoundary_embeddingBrane j₁)
        Pminus Pplus input.val output.val u.map L.index ∧
      Nonempty (PhysicalReadout incl S Feature) := by
  obtain ⟨planes,S,Ψ,L,_,hMap,_,_,hSide₀,hSide₁,_,_,_,_,_,_,_,_,
      F,T,l,C,hPlanes,_,hRadius,hZeroFrame,hl,hbg,hRead,Ft,hCert,hFrame⟩ :=
    exists_fixedSphereProduct_nativeContinuationSection_withGeometry j₀ j₁
      (hω).isNondegenerate family a₀ u hPos.1.le hEnd
  subst F
  obtain ⟨hFred,hAtt⟩ :=
    actualCompactRetainedChart_attached family a₀ j₀ j₁ hLag₀ hLag₁
      input output u hPos hNeg hSpecPos hSpecNeg hEnd S C Ft hCert T l hl
      hMap hZeroFrame hPlanes hbg hRead
  refine ⟨planes,S,L,hMap,hSide₀ 0 S.zero_mem_core,hSide₁ 0 S.zero_mem_core,
    nativeState_readout_of_coefficients C,hFred,hAtt,?_⟩
  let ℓ : C(Square,ℝ) := ⟨l ∘ Prod.fst, l.continuous.comp continuous_fst⟩
  let base : C(Square,CobordismFixedBoundaryFeatures Fibre A) :=
    cobordismFixedBoundaryFeature incl u.map (continuationRetainedCertFrameSphereProduct u.map Ft).matrix
  let χ : C(Square,Feature) := ℓ.prodMk base
  have hBase : ContDiffOn ℝ ∞ (stripMap base) Floer.closedStrip :=
    contDiffOn_cobordismFixedBoundary_physicalFeatures incl u.map
      (continuationRetainedCertFrameSphereProduct u.map Ft) u.smooth
  have hClock : ContDiffOn ℝ ∞ (stripMap ℓ) Floer.closedStrip := by
    change ContDiffOn ℝ ∞ (fun z : Point ↦ l (stripParameter z.1)) Floer.closedStrip
    simp only [hl]
    exact ((contDiff_continuationBoundedLength 1).comp contDiff_fst).contDiffOn
  have hχ : ContDiffOn ℝ ∞ (stripMap χ) Floer.closedStrip := hClock.prodMk hBase
  let readout : Feature × Fibre → A := fun x ↦ T.smoothReadout (x.1.2,x.2)
  have hReadSmooth : ContDiff ℝ ∞ readout :=
    T.readout_smooth.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hPhysical : ∀ z ∈ Floer.closedStrip, ∀ x ∈ Metric.ball (0 : Fibre) S.radius,
      readout (stripMap χ z,x) = incl (S.tube (z,x)) := hRead
  refine physicalReadout_of_compact_features incl S χ hχ readout hReadSmooth hPhysical
    C.background hbg ?_
  intro q
  have hV : fiberDerivative readout (χ q,0) =
      fiberDerivative T.smoothReadout (base q,0) := by
    have hQ := hasFDerivAt_fiberDerivative readout
      (hReadSmooth.differentiable (by simp) (χ q,0))
    have hT := hasFDerivAt_fiberDerivative T.smoothReadout
      (T.readout_smooth.differentiable (by simp) (base q,0))
    exact hQ.unique hT
  rw [hV]
  exact T.readout_deriv_injective q 0
    (ball_subset_ball hRadius (mem_ball_self S.radius_pos))

/-- The measured physical derivative, rather than a newly selected
section, receives the same geometric attachment at this very solution. -/
theorem compact_same_centre_attached
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (a₀ : HilbertParameters) (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (hLag₀ : (hω).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : (hω).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (input : HamiltonianChord Pplus (range j₀) (range j₁))
    (output : HamiltonianChord Pminus (range j₀) (range j₁))
    (u : ContinuationStrip (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    {δ gapPos gapNeg : ℝ} (hPos : AdmissibleWeight δ gapPos) (hNeg : AdmissibleWeight δ gapNeg)
    (hSpecPos : EndSpectralRealization Pplus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pplus 0) input gapPos)
    (hSpecNeg : EndSpectralRealization Pminus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pminus 0) output gapNeg)
    (hEnd : ContinuationStripFullEndJets u δ)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {P : Bool → ℝ → Submodule ℝ Fibre}
    {U : SpatialStripTube I (M := Target) δ P}
    {L' : StripW1p δ P 4 →L[ℝ] StripLp (E := Fibre) 4}
    (R : PhysicalReadout incl U X) (hMap : U.map 0 = u.map)
    (hLower : ∀ s v, U.frame 0 (s,0) v ∈ P false s ↔
      (cobordismFixedBoundary_embeddingBrane j₀).TangentAt (stripMap (U.map 0) (s,0)) v)
    (hUpper : ∀ s v, U.frame 0 (s,1) v ∈ P true s ↔
      (cobordismFixedBoundary_embeddingBrane j₁).TangentAt (stripMap (U.map 0) (s,1)) v)
    (hL' : IsPhysicalState U (family.data a₀) L') :
    L'.IsFredholm ∧
    HasIndex (cobordismFixedBoundary_embeddingBrane j₀) (cobordismFixedBoundary_embeddingBrane j₁)
      Pminus Pplus input.val output.val u.map L'.index := by
  obtain ⟨_,S,L,hS,hl,hu,hL,hFred,hAtt,⟨R₀⟩⟩ :=
    compact_physical_comparator family a₀ j₀ j₁ hLag₀ hLag₁ input output u hPos hNeg
      hSpecPos hSpecNeg hEnd
  have hTr : SameTraces S U := by
    intro s
    constructor
    · intro v
      have h := hl s v
      have h' := hLower s v
      rw [hS] at h
      rw [hMap] at h'
      exact h.trans h'.symm
    intro v
    have h := hu s v
    have h' := hUpper s v
    rw [hS] at h
    rw [hMap] at h'
    exact h.trans h'.symm
  obtain ⟨hF,hI⟩ := physicalFrame_index R₀ R (family.data a₀) (hω).isNondegenerate u
    hS hMap hTr hPos.1.le (L := L) (L' := L') hL hL' hFred
  exact ⟨hF,hI.symm ▸ hAtt⟩

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationRegularity.compact_physical_comparator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compact_physical_comparator

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationRegularity.compact_same_centre_attached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compact_same_centre_attached

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
