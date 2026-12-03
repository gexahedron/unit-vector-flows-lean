module

public import JainFirst.Floer.RoundDiscProductEquatorPhysical
public import JainFirst.Floer.RoundDiscProductEquatorFibreVariation
public import JainFirst.Floer.RoundDiscProductEquatorFrameRead
import all JainFirst.Floer.RoundDiscProductEquatorPhysical
import all JainFirst.Floer.RoundDiscProductEquatorFrameRead
import all JainFirst.Floer.RoundDiscProductEquatorFrame
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube
import all JainFirst.Floer.RoundDiscRawLinearCoordinates

/-! The actual nonlinear constant sphere state map, its exact variation, and
its physical CR section on the genuine represented smooth core. -/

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
local notation "W" => RoundDiscEquatorNativeGraph (q := q)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "L" => roundDiscEquatorModelLinear
local notation "G" => roundDiscEquatorNativeEquiv (q := q)
local notation "J" => TiltedTorus.sphereStructure
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "V" => roundDiscEquatorNativeValue
local notation "t" => roundDiscEquatorPhysicalFibre
local notation "fr" => roundDiscEquatorNativeFrame
local notation "u" => roundDiscEquatorNativeMap

private theorem nativeMap_affine (hq : 2 < q) (a : Circle) (x v : W) {ξ : ℂ → F}
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc) (hv : (v.val : ℂ → F × F × F) =ᵐ[μ] jet ξ) (z : K) (s : ℝ) :
    u hq a (x + s • v) z = t a (V hq x z + s • ξ z) := by
  have h := roundDiscEquatorNativeMap_apply hq a (x + s • v) z
  have hV := roundDiscEquatorNativeValue_of_represented hq v hξ hv z
  calc
    u hq a (x + s • v) z = t a (V hq (x + s • v) z) := h
    _ = t a (V hq x z + s • ξ z) := by
      rw [(V hq).map_add, (V hq).map_smul]
      change t a (V hq x z + s • V hq v z) = _
      rw [hV]

private theorem nativeFrame_symm_value (hq : 2 < q) (a : Circle) {x : W}
    (hx : x ∈ roundDiscEquatorNativeRegion hq) (z : K) (y : F) :
    ((fr hq a x z).symm y : F) =
      (roundDiscEquatorFrameAt a (V hq x z) (roundDiscEquatorNativeValue_lt hq hx z)).symm y := by
  let β := roundDiscEquatorFrameAt a (V hq x z) (roundDiscEquatorNativeValue_lt hq hx z)
  let b := fr hq a x z
  change (b.symm y : F) = β.symm y
  apply b.injective
  rw [b.apply_symm_apply]
  exact ((roundDiscEquatorNativeFrame_read hq a hx z (β.symm y)).trans (β.apply_symm_apply y)).symm

/-- The actual native state variation uses the inverse vertical frame from the
physical CR readout, at every point of the closed source. -/
theorem roundDiscEquatorNativeVariation (hq : 2 < q) (a : Circle) {x : W}
    (hx : x ∈ roundDiscEquatorNativeRegion hq) (v : W) {ξ : ℂ → F}
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc) (hv : (v.val : ℂ → F × F × F) =ᵐ[μ] jet ξ) (z : K) :
    let D : ℝ →L[ℝ] F := (1 : ℝ →L[ℝ] ℝ).smulRight ((fr hq a x z).symm (ξ z) : F)
    HasMFDerivAt 𝓘(ℝ) (𝓡 2) (fun s : ℝ ↦ u hq a (x + s • v) z) 0 D := by
  dsimp only
  rw [nativeFrame_symm_value hq a hx z]
  have he : (fun s : ℝ ↦ u hq a (x + s • v) z) =ᶠ[𝓝 (0 : ℝ)]
      (fun s : ℝ ↦ t a (V hq x z + s • ξ z)) :=
    Filter.Eventually.of_forall (nativeMap_affine hq a x v hξ hv z)
  exact (roundDiscEquatorPhysicalFibre_variation a (V hq x z) (ξ z)
    (roundDiscEquatorNativeValue_lt hq hx z)).congr_of_eventuallyEq he

end JainFirst.NativeInterface.V2
