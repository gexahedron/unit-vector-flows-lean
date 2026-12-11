module

public import JainFirst.Pairwise.CobordismFixedBoundaryFramedEndWeights
public import JainFirst.Pairwise.CobordismFixedBoundaryOriginalSideTangents
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmZeroHNormalized
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmClosedWidth
public import JainFirst.Native.StripAnalysis.CRCoefficientCore
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTimeEnd
import all JainFirst.Pairwise.NativeSelectedContinuationFredholmZeroHNormalized
import all JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral
import all JainFirst.NativeInterface.V2.Data

/-!
The original identity-flow spectral realization supplies every retained
directional slope of the literal cylindrical end, in the supplied physical
frame. One bounded symbol is chosen before the slope. Its principal is
also read back through the same native section C.

This is an endpoint result. It does not assert a whole-strip Fredholm
operator or a compact-core signed inverse. No weight, frame, tube, section,
full chord, or brane is reselected.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis
open NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M}
  {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "Jet" => E × E × E
local notation "Endo" => E →L[ℝ] E

/-- The complete signed interval is obtained from the retained physical
spectral gap, measured in that certificate's original coordinates. The
native section and its original limiting frame remain literal inputs. -/
theorem exists_cobordismFixedBoundary_originalSpectralDirectionalEnd
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (hω : form.IsSymplectic) (positive : Bool)
    (hFace : ∀ t, u (side positive, t) = u (side positive, mid))
    (hFrame : ∀ t, F.matrix (side positive, t) = F.matrix (side positive, mid))
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (g : HamiltonianChord A (range j₀) (range j₁))
    (hPoint : u (side positive, mid) = g.val chordStart)
    (p : N₀) (q : N₁)
    (hp : j₀ p = u (side positive, mid))
    (hq : j₁ q = u (side positive, mid))
    {gap : ℝ} (hGap : δ < gap)
    (hSpec : EndSpectralRealization A
      (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (fun _ x ↦ x) g gap) :
    let Q := cobordismFixedBoundary_framedEndpointPlanes
      (I₀ := I₀) (I₁ := I₁) F positive j₀ j₁ p q
    ∃ B : Lp (Jet →L[ℝ] E) ∞ ν,
      (∀ᵐ z ∂ν, ∀ v : Jet,
        B z v = v.2.1 +
          (cobordismFixedBoundary_timeEndComplex A F positive z.2)
            .toLinearMap.toContinuousLinearMap v.2.2) ∧
      (∀ᵐ z ∂ν, ∀ v : Jet,
        B z v = v.2.1 +
          C.principal (cobordismFixedBoundary_limitBackground i u F positive z.2, 0)
            v.2.2) ∧
      ∀ a : ℝ, |a| ≤ δ →
        (stripJetOperator 0 Q 4 (stripDirectionalSymbol B a)).IsInvertible := by
  let e : E ≃L[ℝ] TangentSpace I (g.val chordStart) :=
    F.frame (side positive, mid)
  let σ := (hω.isNondegenerate.symplecticFormAt (g.val chordStart))
    .transport e.symm.toLinearEquiv
  let J := zeroHEndNormalizedACS A (g.val chordStart) e
  let Q₀ := (mfderiv I₀ I j₀ p).range.map e.symm.toLinearEquiv.toLinearMap
  let Q₁ := (mfderiv I₁ I j₁ q).range.map e.symm.toLinearEquiv.toLinearMap
  have hJ (t : ℝ) :
      (J t).toLinearMap.toContinuousLinearMap =
        (cobordismFixedBoundary_timeEndComplex A F positive t)
          .toLinearMap.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    change e.symm (A.complexStructure.tangentEndomorphism
      (t, g.val chordStart) (e v)) =
      e.symm ((A.complexStructure.freezeSmooth t)
        .almostComplexStructureAt (u (side positive, mid)) (e v))
    rw [fixedBoundary_frozen_native_apply, hPoint]
  have hJs : ContDiffOn ℝ ∞
      (fun t ↦ (J t).toLinearMap.toContinuousLinearMap) Width :=
    (contDiffOn_cobordismFixedBoundary_timeEndComplex C positive hFace hFrame)
      .congr (fun t _ ↦ hJ t)
  have hJc : Continuous (fun t ↦ (J t).toLinearMap.toContinuousLinearMap) :=
    zeroHEndNormalizedACS_continuous A (g.val chordStart) e
  have hComp (t : ℝ) (_ : t ∈ Width) : σ.Compatible (J t) :=
    zeroHEndNormalizedACS_compatible A hω (g.val chordStart) e t
  have hBase₀ :
      (hω.isNondegenerate.symplecticFormAt (g.val chordStart))
        .IsLagrangian (mfderiv I₀ I j₀ p).range := by
    rw [← hp.trans hPoint]
    exact hω.isNondegenerate.isLagrangianMap_iff_forall.1 hL₀.isLagrangianMap p
  have hBase₁ :
      (hω.isNondegenerate.symplecticFormAt (g.val chordStart))
        .IsLagrangian (mfderiv I₁ I j₁ q).range := by
    rw [← hq.trans hPoint]
    exact hω.isNondegenerate.isLagrangianMap_iff_forall.1 hL₁.isLagrangianMap q
  have hQ₀ : σ.IsLagrangian Q₀ := hBase₀.map_transport
  have hQ₁ : σ.IsLagrangian Q₁ := hBase₁.map_transport
  have hTrace₀ (v : E) (hv : v ∈ Q₀) :
      (cobordismFixedBoundary_embeddingBrane j₀).TangentAt
        (g.val chordStart) (e v) := by
    rcases hv with ⟨w, hw, rfl⟩
    refine ⟨p, hp.trans hPoint, ?_⟩
    change e (e.symm w) ∈ (mfderiv I₀ I j₀ p).range.map
      (tangentSpaceCast I (j₀ p) (g.val chordStart)).toLinearMap
    rw [e.apply_symm_apply]
    exact ⟨w, hw, rfl⟩
  have hTrace₁ (v : E) (hv : v ∈ Q₁) :
      (cobordismFixedBoundary_embeddingBrane j₁).TangentAt
        (g.val chordStart) (e v) := by
    rcases hv with ⟨w, hw, rfl⟩
    refine ⟨q, hq.trans hPoint, ?_⟩
    change e (e.symm w) ∈ (mfderiv I₁ I j₁ q).range.map
      (tangentSpaceCast I (j₁ q) (g.val chordStart)).toLinearMap
    rw [e.apply_symm_apply]
    exact ⟨w, hw, rfl⟩
  let J₀ (z : Point) : Endo := (J z.2).toLinearMap.toContinuousLinearMap
  have hJ₀ : ContinuousOn J₀ Floer.openStrip :=
    (hJc.comp continuous_snd).continuousOn
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hJs.continuousOn
  obtain ⟨B, hB⟩ := exists_stripCRJetCoefficient_lp J₀ (0 : Point → Endo)
    hJ₀ continuousOn_const (C := 0)
    (fun z hz ↦ hL z.2 (Ioo_subset_Icc_self hz)) (fun _ _ ↦ by simp)
  have hBN : ∀ᵐ z ∂ν, ∀ v : Jet,
      B z v = v.2.1 + J z.2 v.2.2 := by
    filter_upwards [hB] with z hz v
    simpa only [Pi.zero_apply, ContinuousLinearMap.zero_apply, add_zero, J₀,
      LinearMap.coe_toContinuousLinearMap'] using hz v
  have hBT : ∀ᵐ z ∂ν, ∀ v : Jet,
      B z v = v.2.1 +
        (cobordismFixedBoundary_timeEndComplex A F positive z.2)
          .toLinearMap.toContinuousLinearMap v.2.2 := by
    filter_upwards [hBN] with z hz v
    have hApply := DFunLike.congr_fun (hJ z.2) v.2.2
    exact (hz v).trans (congrArg (fun w : E ↦ v.2.1 + w) hApply)
  refine ⟨B, hBT, ?_, ?_⟩
  · filter_upwards [hBT, Floer.openStrip_ae] with z hz hzo v
    rw [hz, cobordismFixedBoundary_timeEndComplex_eq_limitPrincipal
      C positive hFace hFrame z.2 (Ioo_subset_Icc_self hzo)]
  · intro a ha
    have hTrans := zeroHEndNormalizedACS_shiftTransverse A
      (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁)
      g hSpec e Q₀ Q₁ hTrace₀ hTrace₁ (ha.trans_lt hGap)
    have hInv := signedEnd_isInvertible_of_shiftTransverse_on_closedWidth
      σ J hComp hJc hJs hQ₀ hQ₁ hTrans B hBN
    have hPlanes :
        cobordismFixedBoundary_framedEndpointPlanes
          (I₀ := I₀) (I₁ := I₁) F positive j₀ j₁ p q =
          (fun b (_ : ℝ) ↦ if b = true then Q₁ else Q₀) := by
      funext b s
      cases b <;> rfl
    rw [hPlanes]
    exact hInv

end JainFirst.Pairwise
