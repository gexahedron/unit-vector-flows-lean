module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscReturnNative
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeSection
public import JainFirst.Floer.RoundDiscProductEquatorLiftedChart
import all Mathlib.Basic.Complex.Basic
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscReturnNative
import all JainFirst.Floer.RoundDiscNativeSmoothCore
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeSection
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscAffineSphere
import all JainFirst.Floer.RoundDiscProductEquatorLiftedChart
import all JainFirst.Floer.RoundDiscProductEquatorRealChart
import all JainFirst.Floer.RoundDiscProductSection

/-! The explicit moving native return is the actual normalized standard
hemisphere and vanishes in the literal nonlinear physical section. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 85000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "L" => roundDiscEquatorModelLinear
local notation "W" => RoundTorusMovingHemisphereDiscNativeGraph (q := q)
local notation "g" => roundTorusMovingHemisphereDiscNativeEquiv (q := q)
local notation "Iℝ" => 𝓘(ℝ, ℂ)
local notation "J" => TiltedTorus.sphereStructure
local notation "K" => closedDisc
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "m" => roundTorusMovingHemisphereDiscNativeMap
local notation "fr" => roundTorusMovingHemisphereDiscNativeFrame
local notation "rtn" => roundTorusMovingHemisphereDiscNativeReturn
local notation "sp" => roundTorusMovingHemisphereDiscSpherePoint

/-- Smooth raw membership of the explicit return, restricted to the same chart. -/
theorem roundTorusMovingHemisphereDiscNativeReturn_mem_core (hq : 2 < q) (r : ℝ)
    (hr : rtn hq r ∈ roundTorusMovingHemisphereDiscNativeRegion hq) :
    rtn hq r ∈ roundTorusMovingHemisphereDiscNativeCore hq := by
  refine ⟨hr, ?_⟩
  change g (rtn hq r) ∈ roundDiscNativeSmoothCore (p := (q : ℝ≥0∞)) roundTorusMovingHemisphereDiscScalarPlanes
  rw [roundTorusMovingHemisphereDiscNativeReturn, (g).apply_symm_apply]
  exact ⟨roundTorusMovingHemisphereDiscReturnCoordinate r,
    (contDiff_roundTorusMovingHemisphereDiscReturn_fixed r).contDiffOn,
    roundTorusMovingHemisphereDiscReturnRaw_ae r⟩

/-- Exact normalized real physical map of the explicit moving return,
on the entire closed disc. -/
theorem roundTorusMovingHemisphereDiscNativeReturn_map (hq : 2 < q) (a : Circle) (r : ℝ) :
    EqOn (m hq a (rtn hq r)) (fun z : ℂ ↦ sp ((roundDiscEquatorCircleCurve a (r / 2) : ℂ) * z)) K := by
  intro z hz
  rw [roundTorusMovingHemisphereDiscNativeMap_apply hq a (rtn hq r) ⟨z, hz⟩]
  change sp (roundTorusMovingHemisphereDiscCoordinate a z
    (L (roundTorusMovingHemisphereDiscNativeValue hq (rtn hq r) ⟨z, hz⟩))) = _
  rw [roundTorusMovingHemisphereDiscNativeReturn_value, roundTorusMovingHemisphereDiscCoordinate_return]
  rfl

private theorem spherePhysicalResidual_eq_zero (m₀ f : ℂ → UnitSphere) {z : ℂ} (hz : z ∈ openDisc)
    (he : EqOn m₀ f K)
    (hph : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J f z)
    (b : TangentSpace (𝓡 2) (m₀ z) ≃L[ℝ] F) : roundDiscPhysicalResidual m₀ z b J = 0 := by
  have hzC := ball_subset_closedBall hz
  have hN : K ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  let d : ℂ →L[ℝ] F := mfderiv Iℝ (𝓡 2) f z
  let ν := (tangentSpaceCastModel Iℝ z).symm
  have hd (w : ℂ) : (mfderivWithin Iℝ (𝓡 2) m₀ K z (ν w) : F) = d w := by
    calc
      _ = (mfderivWithin Iℝ (𝓡 2) f K z (ν w) : F) :=
        DFunLike.congr_fun (mfderivWithin_congr_of_mem he hzC) (ν w)
      _ = _ := DFunLike.congr_fun (mfderivWithin_of_mem_nhds hN) (ν w)
  have heq := hph.mfderiv_apply_commute (1 : ℂ)
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply, smul_eq_mul, mul_one] at heq
  let B : F := J (m₀ z) (d 1)
  have hB : B = (J (f z) (d 1) : F) := congrArg (fun p : UnitSphere ↦ (J p (d 1) : F)) (he hzC)
  have hI : d I = B := heq.trans hB.symm
  have hzero : (d I - B : F) = 0 := sub_eq_zero.mpr hI
  let wI : F := mfderivWithin Iℝ (𝓡 2) m₀ K z (ν I)
  let w₁ : F := mfderivWithin Iℝ (𝓡 2) m₀ K z (ν 1)
  let C : F := J (m₀ z) w₁
  have hC : C = B := congrArg (fun w : F ↦ (J (m₀ z) w : F)) (hd 1)
  have hwI : wI = d I := hd I
  change b (wI - C : F) = 0
  rw [hwI, hC]
  exact (congrArg (fun v : F ↦ b v) hzero).trans b.map_zero

theorem roundTorusMovingHemisphereDiscNativeReturn_zero_section (hq : 2 < q) (a : Circle)
    (r : ℝ) (hr : rtn hq r ∈ roundTorusMovingHemisphereDiscNativeRegion hq) :
    roundTorusMovingHemisphereDiscNativeSection hq (rtn hq r) = 0 := by
  let a' : ℂ := roundDiscEquatorCircleCurve a (r / 2)
  let f : ℂ → UnitSphere := fun z ↦ sp (a' * z)
  have he : EqOn (m hq a (rtn hq r)) f K := roundTorusMovingHemisphereDiscNativeReturn_map hq a r
  have hc := roundTorusMovingHemisphereDiscNativeSection_ae_physical hq a
    (roundTorusMovingHemisphereDiscNativeReturn_mem_core hq r hr)
  have hz : ∀ᵐ z ∂μ, z ∈ openDisc := by
    unfold surfaceMeasure
    exact ae_restrict_mem isOpen_ball.measurableSet
  apply Lp.ext
  filter_upwards [hc, hz, Lp.coeFn_zero F q μ] with z hres hz hzero
  have hph : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J f z :=
    (isPseudoholomorphicAt_roundTorusMovingHemisphereDiscSpherePoint (a' * z)).comp
      (isPseudoholomorphicAt_ofComplexManifold_iff.mpr
        (hasDerivAt_const_mul a' (x := z)).differentiableAt.mdifferentiableAt)
  exact hres.trans ((spherePhysicalResidual_eq_zero (m hq a (rtn hq r)) f hz he hph
    (fr hq a (rtn hq r) z)).trans hzero.symm)

end JainFirst.NativeInterface.V2
