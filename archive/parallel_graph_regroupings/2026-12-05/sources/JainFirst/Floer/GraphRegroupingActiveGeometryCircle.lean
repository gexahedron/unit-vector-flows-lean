module

public import JainFirst.Floer.GraphRegroupingPhysicalClauses
public import JainFirst.Floer.GraphCliffordDiscSection
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscBoundaryFrame
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeVariation
public import JainFirst.Floer.RoundDiscProductEquatorVariation
public import JainFirst.Floer.RoundDiscHamiltonianTransportStateAtBase
public import JainFirst.Floer.V4.PairExistence.SphereRawTransport
import all JainFirst.Floer.GraphCliffordDiscSection
import all JainFirst.Floer.GraphCliffordDiscTube
import all JainFirst.Floer.RoundDiscProductEquatorBoundaryFrame
import all JainFirst.Floer.RoundDiscProductEquatorCircleTangent
import all JainFirst.Floer.RoundDiscProductEquatorPhysical
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube
import all JainFirst.Floer.RoundDiscProductEquatorLiftedChart
import all JainFirst.Floer.RoundDiscHamiltonianTransportBrane
import all JainFirst.Floer.RoundDiscHamiltonianTransportTube
import all JainFirst.EquatorAreaSymmetry
import all JainFirst.Floer.RoundDiscProductTrineEquatorBrane
import all JainFirst.DiscSobolev
import all Mathlib.Analysis.Complex.Circle

/-!
# Geometry of the literal scalar graph-disc sections

Both moving hemispheres and every inactive equator retain the original
map, frame and completion. The outer hemisphere uses the genuine round
reciprocal rotation and its actual intrinsic circle reparametrization.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "B" => roundDiscEquatorEndpointBrane
local notation "R" => roundTorusMovingHemisphereDiscReciprocalRotation
local notation "rot" => TiltedTorus.sphereRotation R
local notation "e" => (fun a : Circle ↦ Subtype.val (roundDiscSphereEquatorPoint a))
local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc

private def graphRegroupingCircleInversion : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv
  contMDiff_toFun := smooth_circleInv
  contMDiff_invFun := smooth_circleInv

private theorem reciprocal_equator_tangent_reparametrized
    (x : UnitSphere) (v : TangentSpace (𝓡 2) x) :
    (roundDiscHamiltonianTransportBrane rot B).TangentAt x v ↔ (B).TangentAt x v := by
  let B' := roundDiscHamiltonianTransportBrane rot B
  let κ := graphRegroupingCircleInversion
  let b' : Circle → UnitSphere := rot ∘ e
  have h (a : Circle) : b' a = e (κ a) := roundTorusMovingHemisphereDiscReciprocal_circle a
  have he : b' = e ∘ κ := funext h
  have hd (a : Circle) :
      mfderiv (𝓡 1) (𝓡 2) b' a =
        (mfderiv (𝓡 1) (𝓡 2) e (κ a)).comp (mfderiv (𝓡 1) (𝓡 1) κ a) := by
    rw [he]
    exact mfderiv_comp a (contMDiff_roundDiscEquatorEndpointBrane.mdifferentiable (by simp) _)
      (κ.mdifferentiable (by simp) _)
  constructor
  · rintro ⟨a, ha, _, ⟨w, hw⟩, hv⟩
    change Circle at a
    change TangentSpace (𝓡 1) a at w
    let w' := mfderiv (𝓡 1) (𝓡 1) κ a w
    have H : B'.embedding a = (B).embedding (κ a) := h a
    refine ⟨κ a, H.symm.trans ha, mfderiv (𝓡 1) (𝓡 2) e (κ a) w', ⟨w', rfl⟩, ?_⟩
    have H' := DFunLike.congr_fun (hd a) w
    change (mfderiv (𝓡 1) (𝓡 2) b' a w : F) = mfderiv (𝓡 1) (𝓡 2) e (κ a) w' at H'
    exact H'.symm.trans (hw.trans hv)
  · rintro ⟨a, ha, _, ⟨w, hw⟩, hv⟩
    change Circle at a
    obtain ⟨a₀, rfl⟩ := κ.surjective a
    change TangentSpace (𝓡 1) (κ a₀) at w
    let L := κ.mfderivToContinuousLinearEquiv (by simp) a₀
    let w₀ := L.symm w
    have H := DFunLike.congr_fun (κ.mfderivToContinuousLinearEquiv_coe (by simp) (x := a₀)) w₀
    have hW : mfderiv (𝓡 1) (𝓡 1) κ a₀ w₀ = w := H.symm.trans (L.apply_symm_apply w)
    have H' : B'.embedding a₀ = (B).embedding (κ a₀) := h a₀
    refine ⟨a₀, H'.trans ha, mfderiv (𝓡 1) (𝓡 2) b' a₀ w₀, ⟨w₀, rfl⟩, ?_⟩
    have H'' := DFunLike.congr_fun (hd a₀) w₀
    change (mfderiv (𝓡 1) (𝓡 2) b' a₀ w₀ : F) =
      mfderiv (𝓡 1) (𝓡 2) e (κ a₀) (mfderiv (𝓡 1) (𝓡 1) κ a₀ w₀) at H''
    rw [hW] at H''
    exact H''.trans (hw.trans hv)

private theorem reciprocal_equator_tangentAt
    (x : UnitSphere) (v : TangentSpace (𝓡 2) x) :
    (B).TangentAt (rot x) (mfderiv (𝓡 2) (𝓡 2) rot x v) ↔ (B).TangentAt x v :=
  (reciprocal_equator_tangent_reparametrized (rot x)
    (mfderiv (𝓡 2) (𝓡 2) rot x v)).symm.trans
      (roundDiscHamiltonianTransportBrane_tangentAt rot B contMDiff_roundDiscEquatorEndpointBrane x v)

private theorem reciprocal_frame_tangent
    (x : UnitSphere) (b : TangentSpace (𝓡 2) x ≃L[ℝ] F) (P : Submodule ℝ F)
    (h : ∀ w, b w ∈ P ↔ (B).TangentAt x w) (v : TangentSpace (𝓡 2) (rot x)) :
    roundDiscHamiltonianTransport_frame rot b v ∈ P ↔ (B).TangentAt (rot x) v := by
  let w := ((rot).mfderivToContinuousLinearEquiv (by simp) x).symm v
  have hw : mfderiv (𝓡 2) (𝓡 2) rot x w = v := by
    rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe rot (by simp)]
    exact ((rot).mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply v
  rw [← hw, roundDiscHamiltonianTransport_frame_read, reciprocal_equator_tangentAt]
  exact h w

private theorem reciprocal_frame_bounds
    (x : UnitSphere) (b : TangentSpace (𝓡 2) x ≃L[ℝ] F) (C : ℝ)
    (h : ∀ w, ‖b w‖ ≤ C * ‖tangentSpaceCastModel (𝓡 2) x w‖ ∧
      ‖tangentSpaceCastModel (𝓡 2) x w‖ ≤ C * ‖b w‖)
    (v : TangentSpace (𝓡 2) (rot x)) :
    ‖roundDiscHamiltonianTransport_frame rot b v‖ ≤ C * ‖tangentSpaceCastModel (𝓡 2) (rot x) v‖ ∧
      ‖tangentSpaceCastModel (𝓡 2) (rot x) v‖ ≤ C * ‖roundDiscHamiltonianTransport_frame rot b v‖ := by
  let w := ((rot).mfderivToContinuousLinearEquiv (by simp) x).symm v
  have hw : mfderiv (𝓡 2) (𝓡 2) rot x w = v := by
    rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe rot (by simp)]
    exact ((rot).mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply v
  have hn := norm_cast_mfderiv_sphereRotation R x w
  rw [hw] at hn
  change ‖b w‖ ≤ C * ‖tangentSpaceCastModel (𝓡 2) (rot x) v‖ ∧
    ‖tangentSpaceCastModel (𝓡 2) (rot x) v‖ ≤ C * ‖b w‖
  rw [hn]
  exact h w

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
local notation:max "W(" P ")" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) P

private theorem constant_equator_frame_tangent
    (hq : 2 < q) (a : Circle) {x : W(roundDiscEquatorNativePlanes)}
    (hx : x ∈ roundDiscEquatorNativeRegion hq) (w : Circle)
    (v : TangentSpace (𝓡 2) (roundDiscEquatorNativeMap hq a x w)) :
    roundDiscEquatorNativeFrame hq a x w v ∈ roundDiscEquatorNativePlanes w ↔
      (B).TangentAt (roundDiscEquatorNativeMap hq a x w) v := by
  let z : K := circleInclusion w
  let s := (roundDiscEquatorModelLinear (roundDiscEquatorNativeValue hq x z)).re
  have hm : roundDiscEquatorNativeMap hq a x w = (roundDiscEquatorRealPoint a s).val := by
    change roundDiscEquatorNativeMap hq a x (z : ℂ) = _
    rw [roundDiscEquatorNativeMap, dite_eq_left z.property]
    change (roundDiscEquatorCoordinate a).symm
      (roundDiscEquatorModelLinear (roundDiscEquatorNativeValue hq x z)) = _
    apply congrArg (roundDiscEquatorCoordinate a).symm
    exact Complex.ext rfl (roundDiscEquatorNativeValue_boundary_real hq x w)
  have ht := roundDiscEquatorNativeFrame_boundary hq a hx w v
  rw [roundDiscEquatorRealPoint_tangent_range] at ht
  have hb := roundDiscEquatorEndpointBrane_tangentAt (roundDiscEquatorCircleCurve a s) v
  have he : e (roundDiscEquatorCircleCurve a s) = roundDiscEquatorNativeMap hq a x w :=
    (roundDiscEquatorCircleCurve_embed a s).trans hm.symm
  exact ht.trans (hb.trans (Iff.of_eq (congrArg (fun p : UnitSphere ↦ (B).TangentAt p (v : F)) he)))

private theorem moving_equator_frame_tangent
    (hq : 2 < q) (a : Circle) {x : W(roundTorusMovingHemisphereDiscNativePlanes)}
    (hx : x ∈ roundTorusMovingHemisphereDiscNativeRegion hq) (w : Circle)
    (v : TangentSpace (𝓡 2) (roundTorusMovingHemisphereDiscNativeMap hq a x w)) :
    roundTorusMovingHemisphereDiscNativeFrame hq a x w v ∈ roundTorusMovingHemisphereDiscNativePlanes w ↔
      (B).TangentAt (roundTorusMovingHemisphereDiscNativeMap hq a x w) v := by
  obtain ⟨s, hm, ht⟩ := roundTorusMovingHemisphereDiscNativeFrame_boundary hq a hx w
  have hb := roundDiscEquatorEndpointBrane_tangentAt (roundDiscEquatorCircleCurve (a * w) (s / 2)) v
  exact (ht v).trans (hb.trans (Iff.of_eq
    (congrArg (fun p : UnitSphere ↦ (B).TangentAt p (v : F)) hm.symm)))

/-- Every literal scalar factor recognizes its ORIGINAL equator tangent. -/
theorem graphRegroupingCliffordFactor_tangent
    (hq : 2 < q) (k : Bool) (a : Circle) (moving : Bool)
    {x : W(graphCliffordFactorPlanes moving)} (hx : x ∈ graphCliffordFactorRegion hq moving)
    (w : Circle) (v : TangentSpace (𝓡 2) (graphCliffordFactorMap hq k a moving x w)) :
    graphCliffordFactorFrame hq k a moving x w v ∈ graphCliffordFactorPlanes moving w ↔
      (B).TangentAt (graphCliffordFactorMap hq k a moving x w) v := by
  cases moving
  · exact constant_equator_frame_tangent hq a hx w v
  · cases k
    · exact moving_equator_frame_tangent hq a hx w v
    · exact reciprocal_frame_tangent _ _ _
        (fun v ↦ moving_equator_frame_tangent hq a⁻¹ hx w v) v

set_option backward.isDefEq.respectTransparency true in
private theorem native_variation_under_diffeomorphism
    (φ : UnitSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere) (hq : 2 < q) (a : Circle)
    {x : RoundTorusMovingHemisphereDiscNativeGraph (q := q)}
    (hx : x ∈ roundTorusMovingHemisphereDiscNativeRegion hq)
    (v : RoundTorusMovingHemisphereDiscNativeGraph (q := q)) {ξ : ℂ → F}
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc)
    (hv : (v.val : ℂ → F × F × F) =ᵐ[μ] jet ξ)
    (z : K) :
    HasMFDerivAt 𝓘(ℝ) (𝓡 2)
      (fun t : ℝ ↦ φ (roundTorusMovingHemisphereDiscNativeMap hq a (x + t • v) z)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((roundDiscHamiltonianTransport_frame φ
          (roundTorusMovingHemisphereDiscNativeFrame hq a x z)).symm (ξ z) : F) : ℝ →L[ℝ] F) := by
  let f : ℝ → UnitSphere :=
    fun t ↦ roundTorusMovingHemisphereDiscNativeMap hq a (x + t • v) z
  have h0 : f 0 = roundTorusMovingHemisphereDiscNativeMap hq a x z := by
    change roundTorusMovingHemisphereDiscNativeMap hq a (x + (0 : ℝ) • v) z = _
    rw [zero_smul, add_zero]
  exact roundDiscHamiltonianTransport_variation_at_base (f := f) φ h0
    (roundTorusMovingHemisphereDiscNativeFrame hq a x z) (ξ z)
    (roundTorusMovingHemisphereDiscNativeVariation hq a hx v hξ hv z)

set_option backward.isDefEq.respectTransparency true in
/-- State variation is read by the same literal factor frame. -/
theorem graphRegroupingCliffordFactor_variation
    (hq : 2 < q) (k : Bool) (a : Circle) (moving : Bool)
    {x : W(graphCliffordFactorPlanes moving)} (hx : x ∈ graphCliffordFactorRegion hq moving)
    (v : W(graphCliffordFactorPlanes moving)) {ξ : ℂ → F}
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc) (hv : (v.val : ℂ → F × F × F) =ᵐ[μ] jet ξ)
    (z : ℂ) (hz : z ∈ closedDisc) :
    HasMFDerivAt 𝓘(ℝ) (𝓡 2) (fun t : ℝ ↦ graphCliffordFactorMap hq k a moving (x + t • v) z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((graphCliffordFactorFrame hq k a moving x z).symm (ξ z) : F) : ℝ →L[ℝ] F) := by
  cases moving
  · exact roundDiscEquatorNativeVariation hq a hx v hξ hv ⟨z, hz⟩
  · cases k
    · exact roundTorusMovingHemisphereDiscNativeVariation hq a hx v hξ hv ⟨z, hz⟩
    · exact native_variation_under_diffeomorphism rot hq a⁻¹ hx v hξ hv ⟨z, hz⟩

/-- The two original scalar frames have uniform genuine two-sided bounds. -/
theorem graphRegroupingCliffordFactor_frameBounds
    (hq : 2 < q) (k : Bool) (a : Circle) (moving : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ graphCliffordFactorRegion hq moving, ∀ z ∈ closedDisc, ∀ v,
      ‖graphCliffordFactorFrame hq k a moving x z v‖ ≤ C *
        ‖tangentSpaceCastModel (𝓡 2) (graphCliffordFactorMap hq k a moving x z) v‖ ∧
      ‖tangentSpaceCastModel (𝓡 2) (graphCliffordFactorMap hq k a moving x z) v‖ ≤ C *
        ‖graphCliffordFactorFrame hq k a moving x z v‖ := by
  cases moving
  · obtain ⟨C, hC, h⟩ := exists_roundDiscEquatorNativeFrame_bounds hq a
    exact ⟨C, hC, fun x hx z hz v ↦ h x hx ⟨z, hz⟩ v⟩
  · cases k
    · exact exists_roundTorusMovingHemisphereDiscNativeFrame_bounds hq a
    · obtain ⟨C, hC, h⟩ := exists_roundTorusMovingHemisphereDiscNativeFrame_bounds hq a⁻¹
      exact ⟨C, hC, fun x hx z hz v ↦ reciprocal_frame_bounds _ _ C (h x hx z hz) v⟩

/-- Geometry is certified on the literal original scalar section itself. -/
theorem graphRegroupingCliffordFactor_geometry
    (hq : 2 < q) (k : Bool) (a : Circle) (moving : Bool) :
    GraphRegroupingPhysicalClauses B (graphCliffordFactorSection hq k a moving) := by
  refine ⟨?_, ?_, graphRegroupingCliffordFactor_frameBounds hq k a moving⟩
  · intro x hx z hz v
    exact graphRegroupingCliffordFactor_tangent hq k a moving
      ((graphCliffordFactorSection hq k a moving).core_subset hx) ⟨z, hz⟩ v
  · intro x hx ξ v hξ hv z hz
    exact graphRegroupingCliffordFactor_variation hq k a moving
      ((graphCliffordFactorSection hq k a moving).core_subset hx) v hξ hv z hz

end JainFirst.NativeInterface.V2
