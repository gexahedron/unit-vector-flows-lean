module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscFrameRead
public import JainFirst.Floer.RoundDiscProductEquatorCircleTangent
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Analysis.Complex.Circle
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscFrameRead
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarTube
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscAffineSphere
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarNative
import all JainFirst.Floer.RoundDiscProductEquatorRealChart
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube

/-! The moving native boundary line is exactly the embedded physical circle
tangent in the actual displaced inverse vertical frame, at every source
boundary point. -/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 150000

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : ℂ) 1
local notation "L" => roundDiscEquatorModelLinear
local notation "B" => roundTorusMovingHemisphereDiscFrameAt
local notation "t" => roundTorusMovingHemisphereDiscPhysicalFibre
local notation "P" => roundTorusMovingHemisphereDiscNativePlanes
local notation "I₀" => 𝓘(ℝ)

/-- The literal derivative of the compatible real source line, in the
original model and in the precise Cayley scale. -/
private def roundTorusMovingHemisphereDiscCayleyDirection (w : Circle) : ℝ →L[ℝ] F :=
  (L).symm.toContinuousLinearMap.comp ((2 * (w : ℂ)) • Complex.ofRealCLM)

private theorem roundTorusMovingHemisphereDiscCayleyDirection_apply (w : Circle) (s : ℝ) :
    L (roundTorusMovingHemisphereDiscCayleyDirection w s) = (w : ℂ) * (2 * s : ℝ) := by
  unfold roundTorusMovingHemisphereDiscCayleyDirection
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, (L).apply_symm_apply]
  simp only [smul_apply, smul_eq_mul, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem roundTorusMovingHemisphereDiscFrameAt_boundary_range (a w : Circle) (s : F)
    (hs : ‖L s‖ < 1) (r : ℝ) (hr : L s = (w : ℂ) * r)
    (v : TangentSpace (𝓡 2) (t a w s)) :
    B a w s hs v ∈ P w ↔
      v ∈ (mfderiv I₀ (𝓡 2) (fun u : ℝ ↦ (roundDiscEquatorRealPoint (a * w) u).val) (r / 2)).range := by
  let e := roundTorusMovingHemisphereDiscCayleyDirection w
  have he (u : ℝ) : L (e u) = (w : ℂ) * (2 * u : ℝ) :=
    roundTorusMovingHemisphereDiscCayleyDirection_apply w u
  have h : s = e (r / 2) := by
    apply (L).injective
    rw [hr, he, show 2 * (r / 2) = r by ring]
  subst s
  have hcurve : t a w ∘ e = fun u : ℝ ↦ (roundDiscEquatorRealPoint (a * w) u).val := by
    funext u
    change roundTorusMovingHemisphereDiscSpherePoint
      (roundTorusMovingHemisphereDiscCoordinate a w (L (e u))) =
        (roundDiscEquatorCoordinate (a * w)).symm (u : ℂ)
    rw [he, roundTorusMovingHemisphereDiscCoordinate_boundary_cayley, roundDiscEquatorCoordinate_symm_apply,
      show 2 * u / 2 = u by ring]
    rfl
  have hd := (roundTorusMovingHemisphereDiscFrameAt_derivative a w (e (r / 2)) hs).comp (r / 2)
    (e.hasFDerivAt.hasMFDerivAt)
  rw [← hcurve, hd.mfderiv]
  change L (B a w (e (r / 2)) hs v) ∈ roundTorusMovingHemisphereDiscScalarPlanes w ↔
    ∃ c : ℝ, (B a w (e (r / 2)) hs).symm (e c) = (v : F)
  rw [roundTorusMovingHemisphereDiscScalarPlanes_circle, roundTorusMovingHemisphereDisc_scalar_boundary]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c / 2, ?_⟩
    have H : e (c / 2) = B a w (e (r / 2)) hs v :=
      (L).injective (by rw [he, show 2 * (c / 2) = c by ring, hc])
    rw [H, (B a w (e (r / 2)) hs).symm_apply_apply]
  · rintro ⟨c, hc⟩
    refine ⟨2 * c, ?_⟩
    have H : e c = B a w (e (r / 2)) hs v :=
      (B a w (e (r / 2)) hs).symm.injective (by rw [hc, (B a w (e (r / 2)) hs).symm_apply_apply])
    rw [← H, he]

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "W" => RoundTorusMovingHemisphereDiscNativeGraph (q := q)
local notation "val" => roundTorusMovingHemisphereDiscNativeValue
local notation "m" => roundTorusMovingHemisphereDiscNativeMap
local notation "fr" => roundTorusMovingHemisphereDiscNativeFrame

/-- The selected native frame, not just some fibre equivalence, recognizes
exactly the tangent of the real embedded circle at its literal lift. -/
theorem roundTorusMovingHemisphereDiscNativeFrame_boundary (hq : 2 < q) (a : Circle)
    {x : W} (hx : x ∈ roundTorusMovingHemisphereDiscNativeRegion hq) (w : Circle) :
    ∃ r : ℝ, m hq a x w = (roundDiscSphereEquatorPoint (roundDiscEquatorCircleCurve (a * w) (r / 2))).val ∧
      ∀ v : TangentSpace (𝓡 2) (m hq a x w),
        fr hq a x w v ∈ P w ↔
          v ∈ (mfderiv (𝓡 1) (𝓡 2)
            (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val)
            (roundDiscEquatorCircleCurve (a * w) (r / 2))).range := by
  obtain ⟨r, hr, hm⟩ := roundTorusMovingHemisphereDiscNativeMap_real_boundary hq a x w
  refine ⟨r, hm.trans (roundDiscEquatorCircleCurve_embed (a * w) (r / 2)).symm, fun v ↦ ?_⟩
  let z : K := circleInclusion w
  change fr hq a x z v ∈ P w ↔ _
  rw [roundTorusMovingHemisphereDiscNativeFrame_read hq a hx z v, ← roundDiscEquatorRealPoint_tangent_range]
  exact roundTorusMovingHemisphereDiscFrameAt_boundary_range a w (val hq x z)
    (roundTorusMovingHemisphereDiscHalfBall _ (roundTorusMovingHemisphereDiscNativeValue_lt hq hx z)) r hr v

end JainFirst.NativeInterface.V2
