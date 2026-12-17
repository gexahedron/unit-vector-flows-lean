module

public import JainFirst.Floer.RoundDiscProductEquatorFrame
public import JainFirst.Floer.RoundDiscProductEquatorRealChart
import all JainFirst.Floer.RoundDiscProductEquatorRealChart
import all JainFirst.Floer.RoundDiscProductEquatorFrame
import all JainFirst.Floer.RoundDiscProductEquatorCoordinates
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube
import all JainFirst.Floer.RoundDiscProductConstantNative

/-! Physical Cartesian and boundary readouts in the same actual inverse
vertical frame at an arbitrary point of a constant equator tube. -/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 110000

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "e" => roundDiscEquatorModelLinear
local notation "J" => TiltedTorus.sphereStructure
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "I𝕍" => 𝓘(ℝ, F)
local notation "t" => roundDiscEquatorPhysicalFibre
local notation "B" => roundDiscEquatorFrameAt

/-- The actual inverse vertical sphere differential in the same complex coordinate. -/
theorem roundDiscEquatorFrameAt_symm_apply (a : Circle) (v : F) (hv : ‖v‖ < 1 / 2) (w : F) :
    (B a v hv).symm w = roundDiscEquatorCoordinateDerivative a (e v)
      ((roundDiscEquatorCoordinate_target a (e v)).1 (roundDiscEquatorCoordinate_target_halfBall a v hv))
      ((tangentSpaceCastModel Iℂ (e v)).symm (e w)) := by
  unfold roundDiscEquatorFrameAt
  rfl

/-- In the true inverse vertical frame the prescribed round structure is
multiplication by `I`, including off the reference constant map. -/
theorem roundDiscEquatorFrameAt_complex (a : Circle) (v : F) (hv : ‖v‖ < 1 / 2) (w : F) :
    e (B a v hv (J (t a v) ((B a v hv).symm w))) = I * e w := by
  let z := e v
  have hz : z + I ≠ 0 := (roundDiscEquatorCoordinate_target a z).1
    (roundDiscEquatorCoordinate_target_halfBall a v hv)
  have h := (isPseudoholomorphicAt_roundDiscEquatorCoordinate_symm a z hz).mfderiv_apply_commute
    ((tangentSpaceCastModel Iℂ z).symm (e w))
  rw [(hasMFDerivAt_roundDiscEquatorCoordinate_symm a z hz).mfderiv,
    SmoothAlmostComplexStructure.ofComplexManifold_apply, smul_eq_mul] at h
  have he : (B a v hv).symm ((e).symm (I * e w)) = J (t a v) ((B a v hv).symm w) := by
    rw [roundDiscEquatorFrameAt_symm_apply, roundDiscEquatorFrameAt_symm_apply, (e).apply_symm_apply]
    exact h
  rw [← he, (B a v hv).apply_symm_apply, (e).apply_symm_apply]

/-- The real coordinate chart's embedded tangent is exactly the original
real boundary line, in the very same frame as the CR section. -/
theorem roundDiscEquatorFrameAt_boundary_range (a : Circle) (v : F) (hv : ‖v‖ < 1 / 2)
    (hreal : (e v).im = 0) (w : TangentSpace (𝓡 2) (t a v)) :
    B a v hv w ∈ roundDiscEquatorNativePlanes 1 ↔
      w ∈ (mfderiv 𝓘(ℝ) (𝓡 2) (fun u : ℝ ↦ (roundDiscEquatorRealPoint a u).val) (e v).re).range := by
  let z := e v
  have hz : z + I ≠ 0 := (roundDiscEquatorCoordinate_target a z).1
    (roundDiscEquatorCoordinate_target_halfBall a v hv)
  have hr : (z.re : ℂ) = z := Complex.ext rfl (by simpa only [ofReal_im] using hreal.symm)
  have he (r : ℝ) :
      mfderiv 𝓘(ℝ) (𝓡 2) (fun u : ℝ ↦ (roundDiscEquatorRealPoint a u).val) z.re r =
        (B a v hv).symm ((e).symm (r : ℂ)) := by
    rw [roundDiscEquatorFrameAt_symm_apply, (e).apply_symm_apply]
    have hh := (hasMFDerivAt_roundDiscEquatorCoordinate_symm a (z.re : ℂ)
      (by rwa [hr])).comp z.re (Complex.ofRealCLM.hasFDerivAt.hasMFDerivAt)
    have eq {p q : ℂ} (h : p = q) (hp : p + I ≠ 0) (hq : q + I ≠ 0) :
        (roundDiscEquatorCoordinateDerivative a p hp (r : ℂ) : F) =
          (roundDiscEquatorCoordinateDerivative a q hq (r : ℂ) : F) := by
      subst q
      rfl
    exact (DFunLike.congr_fun hh.mfderiv r).trans (eq hr (by rwa [hr]) hz)
  change e (B a v hv w) ∈ roundDiscConstantPlanes 1 ↔ ∃ r : ℝ,
    mfderiv 𝓘(ℝ) (𝓡 2) (fun u : ℝ ↦ (roundDiscEquatorRealPoint a u).val) z.re r = w
  rw [roundDiscConstantPlanes_mem]
  constructor
  · intro h
    let r := (e (B a v hv w)).re
    have H : (r : ℂ) = e (B a v hv w) := Complex.ext rfl (by simpa only [ofReal_im] using h.symm)
    refine ⟨r, ?_⟩
    rw [he, H, (e).symm_apply_apply, (B a v hv).symm_apply_apply]
  · rintro ⟨r, hrange⟩
    rw [← hrange, he, (B a v hv).apply_symm_apply, (e).apply_symm_apply, ofReal_im]

/-- The physical off-shell residual of a smooth coordinate field, even when
not holomorphic, is exactly the Cartesian derivative in the native real frame. -/
theorem roundDiscEquatorPhysicalFibre_cartesian (a : Circle) {ξ : ℂ → F}
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc) {z : ℂ} (hz : z ∈ openDisc) (hv : ‖ξ z‖ < 1 / 2) :
    let D : TangentSpace Iℂ z →L[ℝ] TangentSpace (𝓡 2) (t a (ξ z)) :=
      mfderivWithin Iℂ (𝓡 2) (t a ∘ ξ) closedDisc z
    let ℓ := tangentSpaceCastModel Iℂ z
    B a (ξ z) hv (D (ℓ.symm Complex.I) - J (t a (ξ z)) (D (ℓ.symm 1))) =
      (e).symm (e (fderivWithin ℝ ξ closedDisc z Complex.I) - I * e (fderivWithin ℝ ξ closedDisc z 1)) := by
  have hN : closedDisc ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have hh := ((hξ z (ball_subset_closedBall hz)).contDiffAt hN).differentiableAt (by simp)
  have hhF : HasFDerivAt ξ (fderiv ℝ ξ z) z := hh.hasFDerivAt
  have hhM : HasMFDerivAt Iℂ I𝕍 ξ z (fderiv ℝ ξ z) := hhF.hasMFDerivAt
  have hd := (roundDiscEquatorFrameAt_derivative a (ξ z) hv).comp z hhM
  dsimp only
  rw [mfderivWithin_of_mem_nhds hN, fderivWithin_of_mem_nhds hN, hd.mfderiv]
  apply (e).injective
  rw [(e).apply_symm_apply]
  change e (B a (ξ z) hv ((B a (ξ z) hv).symm (fderiv ℝ ξ z I) -
      J (t a (ξ z)) ((B a (ξ z) hv).symm (fderiv ℝ ξ z 1)))) = _
  rw [map_sub, map_sub, (B a (ξ z) hv).apply_symm_apply, roundDiscEquatorFrameAt_complex]

end JainFirst.NativeInterface.V2
