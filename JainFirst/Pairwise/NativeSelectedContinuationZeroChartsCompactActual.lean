module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsCompactAttachment
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactActual

/-! Compact original continuation: make one actual chart once, then apply
Fredholmness and the native homeomorphism on that very same section and
retained positive weight. No well-posedness beyond the fixed original end
jets and the actual retained spectral certificates is assumed. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationSection JainFirst.Pairwise.NativeSelectedContinuationFredholm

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
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance compactLocalZeroFeatureComplete : CompleteSpace Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  exact FiniteDimensional.completeSpace ℝ Feature

local instance compactLocalZeroJetProper : ProperSpace Jet := by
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

variable {form : SmoothTwoForm (sphereProductModel D) ModelTarget[D]} {D₀ : ContinuationData form} {Pminus Pplus : StripData form}
  {O K : Set ModelTarget[D]}

/-- The selected fixed-brane original chart carries the literal compact-open
family topology and the Fredholm fixed-state derivative simultaneously. -/
theorem exists_actualCompactContinuation_localZeroChart
    (hω : form.IsSymplectic) (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (a₀ : HilbertParameters) (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (hLag₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (input : HamiltonianChord Pplus (range j₀) (range j₁))
    (output : HamiltonianChord Pminus (range j₀) (range j₁))
    (u : ContinuationStrip (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    {δ gapPos gapNeg : ℝ} (hPos : AdmissibleWeight δ gapPos) (hNeg : AdmissibleWeight δ gapNeg)
    (hSpecPos : EndSpectralRealization Pplus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pplus 0) input gapPos)
    (hSpecNeg : EndSpectralRealization Pminus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pminus 0) output gapNeg)
    (hEnd : ContinuationStripFullEndJets u δ)
    (hAllEnd : ∀ a (v : ContinuationStrip (family.data a)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val),
      ContinuationStripFullEndJets v δ) :
    ∃ (planes : Bool → ℝ → Submodule ℝ Fibre) (S : SpatialStripTube I (M := Target) δ planes)
      (Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := Fibre) 4)
      (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4)
      (B : HilbertParameters →L[ℝ] StripLp (E := Fibre) 4),
      S.map 0 = u.map ∧ Ψ (0,a₀) = 0 ∧
      ContDiffOn ℝ ∞ Ψ (S.region ×ˢ (univ : Set HilbertParameters)) ∧
      HasFDerivAt (fun b ↦ Ψ (b,a₀)) L 0 ∧ HasFDerivAt Ψ (L.coprod B) (0,a₀) ∧ L.IsFredholm ∧
      Nonempty (ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L) ∧
      (∀ x ∈ S.core, ∀ b, Ψ (x,b) = 0 ↔
        ∀ z ∈ Floer.openStrip, continuationNativeResidual (family.data b) (S.map x) z = 0) ∧
      ∃ (N : Set (StripW1p δ planes 4 × HilbertParameters)) (P : Set (HilbertParameters × C(Square,Target))),
        IsOpen N ∧ (0,a₀) ∈ N ∧ IsOpen P ∧ (a₀,u.map) ∈ P ∧
        ∃ e : {x : StripW1p δ planes 4 × HilbertParameters // x ∈ N ∧ Ψ x = 0} ≃ₜ
          {q : HilbertParameters × C(Square,Target) // q ∈ P ∧
            ∃ v : ContinuationStrip (family.data q.1)
              (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val, v.map = q.2},
        ∀ x, (e x).val = (x.val.2, S.map x.val.1) := by
  obtain ⟨planes,S,Ψ,L,B,hMap,hEnds,hSides,hSide₀,hSide₁,hSmooth,hZero,hL,hB,_,_,_,hCoreZero,
      F,T,l,C,hPlanes,hTube,_,_,hl,hbg,hRead,Ft,hCert,hFrame⟩ :=
    exists_fixedSphereProduct_nativeContinuationSection_withGeometry j₀ j₁
      hω.isNondegenerate family a₀ u hPos.1.le hEnd
  subst F
  have hFred : L.IsFredholm :=
    actualCompactRetainedChart_isFredholm hω family a₀ j₀ j₁ hLag₀ hLag₁
      input output u hPos hNeg hSpecPos hSpecNeg hEnd S C Ft hCert T l hl
      hSides hSide₀ hSide₁ hPlanes hbg hRead
  subst planes
  refine ⟨_,S,Ψ,L,B,hMap,hZero,hSmooth,hL,hB,hFred,⟨C⟩,hCoreZero,?_⟩
  exact exists_fixedContinuation_nativeZero_homeomorph_of_retainedChart
    j₀ j₁ hω.isNondegenerate family a₀ u _ T l hLag₀ hLag₁ hPos.1 hEnd hAllEnd
    input.property.2.2.1 output.property.2.2.1 S Ψ L C hMap hTube hEnds hSides hCoreZero hl hbg
    hRead hFred.isClosed_range hFred.finite_ker

end JainFirst.Pairwise.NativeSelectedContinuationZeroCharts
