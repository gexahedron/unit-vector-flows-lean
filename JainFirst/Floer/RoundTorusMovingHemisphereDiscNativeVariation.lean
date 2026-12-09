module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscFrameRead
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscFrameRead

/-! State variations for the actual moving sphere, using the same physical
inverse frame and the literal entire completed coordinate chart. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : ℂ) 1
local notation "W" => RoundTorusMovingHemisphereDiscNativeGraph (q := q)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "L" => roundDiscEquatorModelLinear
local notation "G" => roundTorusMovingHemisphereDiscNativeEquiv (q := q)
local notation "J" => TiltedTorus.sphereStructure
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "V" => roundTorusMovingHemisphereDiscNativeValue
local notation "t" => roundTorusMovingHemisphereDiscPhysicalFibre
local notation "fr" => roundTorusMovingHemisphereDiscNativeFrame
local notation "u" => roundTorusMovingHemisphereDiscNativeMap

private theorem nativeMap_affine (hq : 2 < q) (a : Circle) (x v : W) {ξ : ℂ → F}
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc) (hv : (v.val : ℂ → F × F × F) =ᵐ[μ] jet ξ) (z : K) (s : ℝ) :
    u hq a (x + s • v) z = t a z (V hq x z + s • ξ z) := by
  have h := roundTorusMovingHemisphereDiscNativeMap_apply hq a (x + s • v) z
  have hV := roundTorusMovingHemisphereDiscNativeValue_of_represented hq v hξ hv z
  calc
    u hq a (x + s • v) z = t a z (V hq (x + s • v) z) := h
    _ = t a z (V hq x z + s • ξ z) := by
      rw [(V hq).map_add, (V hq).map_smul]
      change t a z (V hq x z + s • V hq v z) = _
      rw [hV]

private theorem nativeFrame_symm_value (hq : 2 < q) (a : Circle) {x : W}
    (hx : x ∈ roundTorusMovingHemisphereDiscNativeRegion hq) (z : K) (y : F) :
    ((fr hq a x z).symm y : F) =
      (roundTorusMovingHemisphereDiscFrameAt a z (V hq x z) (roundTorusMovingHemisphereDiscHalfBall _
        (roundTorusMovingHemisphereDiscNativeValue_lt hq hx z))).symm y := by
  let β := roundTorusMovingHemisphereDiscFrameAt a z (V hq x z) (roundTorusMovingHemisphereDiscHalfBall _
        (roundTorusMovingHemisphereDiscNativeValue_lt hq hx z))
  let b := fr hq a x z
  change (b.symm y : F) = β.symm y
  apply b.injective
  rw [b.apply_symm_apply]
  exact ((roundTorusMovingHemisphereDiscNativeFrame_read hq a hx z (β.symm y)).trans (β.apply_symm_apply y)).symm

/-- The actual native state variation uses the inverse vertical frame from the
physical CR readout, at every point of the closed source. -/
theorem roundTorusMovingHemisphereDiscNativeVariation (hq : 2 < q) (a : Circle) {x : W}
    (hx : x ∈ roundTorusMovingHemisphereDiscNativeRegion hq) (v : W) {ξ : ℂ → F}
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc) (hv : (v.val : ℂ → F × F × F) =ᵐ[μ] jet ξ) (z : K) :
    let D : ℝ →L[ℝ] F := (1 : ℝ →L[ℝ] ℝ).smulRight ((fr hq a x z).symm (ξ z) : F)
    HasMFDerivAt 𝓘(ℝ) (𝓡 2) (fun s : ℝ ↦ u hq a (x + s • v) z) 0 D := by
  dsimp only
  rw [nativeFrame_symm_value hq a hx z]
  have he : (fun s : ℝ ↦ u hq a (x + s • v) z) =ᶠ[𝓝 (0 : ℝ)]
      (fun s : ℝ ↦ t a z (V hq x z + s • ξ z)) :=
    Filter.Eventually.of_forall (nativeMap_affine hq a x v hξ hv z)
  let w := V hq x z
  let β := (roundTorusMovingHemisphereDiscFrameAt a z w
    (roundTorusMovingHemisphereDiscHalfBall _ (roundTorusMovingHemisphereDiscNativeValue_lt hq hx z))).symm
  let η : ℝ → F := fun s ↦ w + s • ξ z
  have hη : HasFDerivAt η ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ z)) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const (ξ z)).const_add w
  have hη₀ : η 0 = w := by simp [η]
  have hbase : HasMFDerivAt 𝓘(ℝ, F) (𝓡 2) (t a z) (η 0) β.toContinuousLinearMap := by
    rw [hη₀]
    exact roundTorusMovingHemisphereDiscFrameAt_derivative a z w _
  have H := (hbase.comp 0 hη.hasMFDerivAt).congr_of_eventuallyEq he
  apply H.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro s
  change ℝ at s
  change (β (s • ξ z) : F) = s • (β (ξ z) : F)
  exact β.map_smul s (ξ z)

end JainFirst.NativeInterface.V2
