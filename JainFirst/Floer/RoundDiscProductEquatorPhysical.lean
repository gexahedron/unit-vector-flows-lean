module

public import JainFirst.Floer.RoundDiscProductEquatorCartesian
public import JainFirst.Floer.RoundDiscProductEquatorNativeFredholm
import all JainFirst.Floer.RoundDiscProductEquatorFrame
import all JainFirst.Floer.RoundDiscProductEquatorCartesian
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube
import all JainFirst.Floer.RoundDiscProductEquatorNativeFredholm
import all JainFirst.Floer.RoundDiscProductEquatorCoordinates
import all JainFirst.Floer.RoundDiscProductEquatorRealChart
import all JainFirst.Floer.RoundDiscProductConstantNative
import all JainFirst.Floer.RoundDiscProductConstantFredholm
import all JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.Native.CompactDiscWeakCompletion

/-! Read the actual constant factor section and the actual geometric map on
the entire represented smooth core of the original native completion. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : ℂ) 1
local notation "W" => RoundDiscEquatorNativeGraph (q := q)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "L" => roundDiscEquatorModelLinear
local notation "G" => roundDiscEquatorNativeEquiv (q := q)
local notation "D" => compactDiscResidualL (p := (q : ℝ≥0∞)) roundDiscConstantPlanes
local notation "J" => TiltedTorus.sphereStructure
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "I𝕍" => 𝓘(ℝ, F)
local notation "t" => roundDiscEquatorPhysicalFibre

/-- The placed finite coordinate is pointwise the genuinely represented raw value. -/
theorem roundDiscEquatorNativeValue_of_represented (hq : 2 < q) (x : W) {ξ : ℂ → F}
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc) (hx : (x.val : ℂ → F × F × F) =ᵐ[μ] jet ξ) (z : K) :
    roundDiscEquatorNativeValue hq x z = ξ z := by
  have h := compactDiscRawSlotMapLp_represented (L).toContinuousLinearMap x.val hξ hx
  have hv : (G x).val = compactDiscRawSlotMapLp (L).toContinuousLinearMap x.val :=
    realCompactDiscJetEquiv_val _ _ x
  rw [← hv] at h
  apply (L).injective
  rw [roundDiscEquatorNativeValue_complex]
  exact representativeL_compactDiscWeakL_of_represented _ hq (G x) ((L) ∘ ξ)
    ((L).continuous.comp_continuousOn hξ.continuousOn) h z

/-- Within the finite source disc, the physical map is the literal original tube. -/
theorem roundDiscEquatorNativeMap_apply (hq : 2 < q) (a : Circle) (x : W) (z : K) :
    roundDiscEquatorNativeMap hq a x z = t a (roundDiscEquatorNativeValue hq x z) := by
  rw [roundDiscEquatorNativeMap, dite_eq_left z.property]
  rfl

/-- This actual inverse vertical frame agrees with the exact finite frame on the
whole active domain. Outside the chart choose the model cast only for totality. -/
def roundDiscEquatorNativeFrame (hq : 2 < q) (a : Circle) (x : W) (z : ℂ) :
    TangentSpace (𝓡 2) (roundDiscEquatorNativeMap hq a x z) ≃L[ℝ] F := by
  classical
  exact if hz : z ∈ K then
    if hv : ‖roundDiscEquatorNativeValue hq x ⟨z, hz⟩‖ < 1 / 2 then
      (tangentSpaceCastModel (𝓡 2) (roundDiscEquatorNativeMap hq a x z)).trans
      ((tangentSpaceCastModel (𝓡 2) (t a (roundDiscEquatorNativeValue hq x ⟨z, hz⟩))).symm.trans
        (roundDiscEquatorFrameAt a (roundDiscEquatorNativeValue hq x ⟨z, hz⟩) hv))
    else tangentSpaceCastModel (𝓡 2) (roundDiscEquatorNativeMap hq a x z)
  else tangentSpaceCastModel (𝓡 2) (roundDiscEquatorNativeMap hq a x z)

/-- The exact zero-twist boundary graph forces the literal continuous value
to be real at every boundary point, not just at almost every point. -/
theorem roundDiscEquatorNativeValue_boundary_real (hq : 2 < q) (x : W) (w : Circle) :
    (L (roundDiscEquatorNativeValue hq x (circleInclusion w))).im = 0 := by
  rw [roundDiscEquatorNativeValue_complex]
  let y := roundDiscConstantWeakL hq (G x)
  have h := (mem_boundarySubmodule hq id (rotatingLine 0)).1 y.property w
  change roundDiscConstantValue hq (G x) (circleInclusion w) ∈ rotatingLine 0 w at h
  rw [← roundDiscConstantPlanes_circle, roundDiscConstantPlanes_mem] at h
  exact h

/-- The bound on a native state implies the stated uniform radius at each point. -/
theorem roundDiscEquatorNativeValue_lt (hq : 2 < q) {x : W}
    (hx : x ∈ roundDiscEquatorNativeRegion hq) (z : K) :
    ‖roundDiscEquatorNativeValue hq x z‖ < 1 / 2 :=
  (ContinuousMap.norm_coe_le_norm (roundDiscEquatorNativeValue hq x) z).trans_lt (mem_ball_zero_iff.1 hx)

/-- The literal native map takes the whole actual boundary into the actual
embedded equator, with the real local Cayley parameter at each point. -/
theorem roundDiscEquatorNativeMap_real_boundary (hq : 2 < q) (a : Circle) (x : W) (w : Circle) :
    roundDiscEquatorNativeMap hq a x w = (roundDiscEquatorRealPoint a
      (L (roundDiscEquatorNativeValue hq x (circleInclusion w))).re).val := by
  change roundDiscEquatorNativeMap hq a x ((circleInclusion w : K) : ℂ) = _
  rw [roundDiscEquatorNativeMap_apply]
  let η := L (roundDiscEquatorNativeValue hq x (circleInclusion w))
  have he : (η.re : ℂ) = η := Complex.ext rfl (by
    rw [ofReal_im, roundDiscEquatorNativeValue_boundary_real hq x w])
  change (roundDiscEquatorCoordinate a).symm η = (roundDiscEquatorCoordinate a).symm (η.re : ℂ)
  rw [he]

/-- Every state in the genuine core has a smooth representation in the actual
sphere chart, in the round structure and up to the closed boundary. -/
theorem roundDiscEquatorNativeCore_smooth (hq : 2 < q) (a : Circle) {x : W}
    (hx : x ∈ roundDiscEquatorNativeCore hq) :
    ContMDiffOn Iℂ (𝓡 2) ∞ (roundDiscEquatorNativeMap hq a x) closedDisc := by
  obtain ⟨η, hη, hraw⟩ := hx.2
  let ξ := (L).symm ∘ η
  let ψ := roundDiscEquatorCoordinate a
  have hξ : ContDiffOn ℝ ∞ ξ closedDisc := (L).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hη
  have hraw' : (x.val : ℂ → F × F × F) =ᵐ[μ] jet ξ := by
    have H := compactDiscRawSlotMapLp_represented (L).symm.toContinuousLinearMap (G x).val hη hraw
    have hh : (G x).val = compactDiscRawSlotMapLp (L).toContinuousLinearMap x.val :=
      realCompactDiscJetEquiv_val _ _ x
    rwa [hh, compactDiscRawSlotMapLp_symm_left] at H
  have hval (z : K) : roundDiscEquatorNativeValue hq x z = ξ z :=
    roundDiscEquatorNativeValue_of_represented hq x hξ hraw' z
  have hv (z : K) : ‖ξ z‖ < 1 / 2 := by
    rw [← hval z]
    exact roundDiscEquatorNativeValue_lt hq hx.1 z
  have hC : ContMDiffOn Iℂ Iℂ ∞ (fun w ↦ L (ξ w)) closedDisc :=
    ((L).toContinuousLinearMap.contDiff.comp_contDiffOn hξ).contMDiffOn
  have hh : ContMDiffOn Iℂ (𝓡 2) ∞ (t a ∘ ξ) closedDisc :=
    ψ.symm.contMDiffOn.comp hC (fun z hz ↦ roundDiscEquatorCoordinate_target_halfBall a (ξ z) (hv ⟨z, hz⟩))
  apply hh.congr
  intro z hz
  rw [roundDiscEquatorNativeMap_apply hq a x ⟨z, hz⟩, hval ⟨z, hz⟩]
  rfl

/-- The original real completed residual reads the two literal geometric
Cartesian derivative slots of any represented smooth field. -/
theorem roundDiscEquatorNativeResidual_represented (x : W) {ξ : ℂ → F}
    (_hξ : ContDiffOn ℝ ∞ ξ closedDisc) (hx : (x.val : ℂ → F × F × F) =ᵐ[μ] jet ξ) :
    roundDiscEquatorNativeResidual x =ᵐ[μ] fun z ↦
      (L).symm (L (fderivWithin ℝ ξ closedDisc z I) - I * L (fderivWithin ℝ ξ closedDisc z 1)) := by
  let A : (ℂ × ℂ × ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)) -
      I • ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)))
  have hA : D (G x) =ᵐ[μ] fun z ↦ A ((G x).val z) := A.coeFn_compLpL (G x).val
  have hT : roundDiscEquatorNativeResidual x =ᵐ[μ] fun z ↦ (L).symm (D (G x) z) :=
    (L).symm.toContinuousLinearMap.coeFn_compLpL (D (G x))
  have hG := compactDiscRawSlotMapLp_ae (L).toContinuousLinearMap x.val
  have hh : (G x).val = compactDiscRawSlotMapLp (L).toContinuousLinearMap x.val :=
    realCompactDiscJetEquiv_val _ _ x
  rw [← hh] at hG
  filter_upwards [hT, hA, hG, hx] with z h₀ h₁ h₂ hₓ
  rw [h₀, h₁, h₂, hₓ]
  simp [A, compactDiscRawSlotMap, surfaceJet, compactDiscNorm, smul_eq_mul]

end JainFirst.NativeInterface.V2
