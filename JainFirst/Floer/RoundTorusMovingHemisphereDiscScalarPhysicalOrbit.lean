module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedReadouts
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFredholm
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedOrbitRaw
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFrame
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscPhysicalCartesian
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Analysis.Complex.Circle
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedDomain
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFredholm
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarFields
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscFrameRead
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarTube
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscAffineSphere
import all JainFirst.Floer.RoundDiscProductRawCoordinates
import all JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscRawLinearCoordinates

/-! Read the exact two literal conformal source directions in the true
physical sphere frame at the moving hemisphere reference. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 85000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "E" => (Fin 3 → F)
local notation "T" => (F × F × F)
local notation "K" => closedDisc
local notation "Iℝ" => 𝓘(ℝ, ℂ)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "U" => RoundTorusMovingHemisphereDiscIndexedGraph (q := q)
local notation "P" => roundTorusMovingHemisphereDiscNativePlanes
local notation "Q" => roundDiscEquatorNativePlanes
local notation "R₂" => (fun z ↦ Submodule.prod (Q z) (Q z))
local notation "L" => roundDiscEquatorModelLinear
local notation "e" => roundTorusMovingHemisphereDiscIndexedLinear
local notation "g" => roundTorusMovingHemisphereDiscNativeEquiv (q := q)
local notation "G" => roundTorusMovingHemisphereDiscIndexedDomainEquiv (q := q)
local notation "gt" => roundTorusMovingHemisphereDiscIndexedTupleEquiv (q := q)
local notation "u" => roundTorusMovingHemisphereDiscIndexedMap
local notation "m" => roundTorusMovingHemisphereDiscNativeMap
local notation "fm" => roundTorusMovingHemisphereDiscNativeFrame
local notation "t" => roundTorusMovingHemisphereDiscPhysicalFibre
local notation "B" => roundTorusMovingHemisphereDiscFrameAt
local notation "S" => roundTorusMovingHemisphereDiscSpherePoint
local notation "A" => roundTorusMovingHemisphereDiscAffineDerivative
local notation "V" => roundTorusMovingHemisphereDiscNativeValue
local notation "orb" => roundTorusMovingHemisphereDiscIndexedOrbit
local notation "o" => roundTorusMovingHemisphereDiscScalarOrbitField
local notation "s" => roundTorusMovingHemisphereDiscSourceField

/-- The nonstationary factor uses the exact physical centered frame to read
the two original source directions. -/
theorem roundTorusMovingHemisphereDiscMovingOrbit_read (hq : 2 < q) (a : Circle) (j : Fin 2) (z : K) :
    fm hq a (0 : RoundTorusMovingHemisphereDiscNativeGraph (q := q)) z
      (mfderivWithin Iℝ (𝓡 2) (m hq a 0) K z ((tangentSpaceCastModel Iℝ z.val).symm (s j z))) =
      (L).symm (o j z) := by
  have hU₀ := roundTorusMovingHemisphereDiscNative_tubularRealization hq a
  have h₀ := hU₀.2.2.1 hU₀.2.1
  have hm := roundTorusMovingHemisphereDiscNativeMap_zero hq a
  have hξ : HasFDerivAt (fun w : ℂ ↦ (a : ℂ) * w) (((a : ℂ) • ContinuousLinearMap.id ℝ ℂ)) z := by
    exact (hasFDerivAt_id z.val (𝕜 := ℝ)).const_mul (a : ℂ)
  have hS := (hasMFDerivAt_roundTorusMovingHemisphereDiscSpherePoint ((a : ℂ) * z)).comp z.val
    hξ.hasMFDerivAt
  have hx : UniqueMDiffWithinAt Iℝ K z := uniqueMDiffOn_closedDisc z z.property
  have hd := DFunLike.congr_fun (hS.hasMFDerivWithinAt.mfderivWithin hx)
    ((tangentSpaceCastModel Iℝ z.val).symm (s j z))
  rw [roundTorusMovingHemisphereDiscNativeFrame_read hq a h₀ z, hm]
  let y := V hq 0 z
  have hy : y = 0 := by
    change V hq 0 z = 0
    rw [(V hq).map_zero, ContinuousMap.zero_apply]
  have hs : ‖L (0 : F)‖ < 1 := by rw [map_zero, norm_zero]; norm_num
  have hBc {r r' : F} (h : r = r') (hr : ‖L r‖ < 1) (hr' : ‖L r'‖ < 1) (w : F) :
      B a z r hr w = B a z r' hr' w := by subst r'; rfl
  have hB (w : F) :
      B a z y (roundTorusMovingHemisphereDiscHalfBall _ (roundTorusMovingHemisphereDiscNativeValue_lt hq h₀ z)) w =
        B a z 0 hs w := hBc hy _ _ w
  change (mfderivWithin Iℝ (𝓡 2) (fun v : ℂ ↦ S ((a : ℂ) * v)) K z
    ((tangentSpaceCastModel Iℝ z.val).symm (s j z)) : F) = _ at hd
  rw [hB, hd]
  apply (B a z 0 hs).symm.injective
  rw [(B a z 0 hs).symm_apply_apply, roundTorusMovingHemisphereDiscFrameAt_symm_apply,
    (L).map_zero, (L).apply_symm_apply, roundTorusMovingHemisphereDiscCoordinate_zero]
  change (A ((a : ℂ) * z) ((a : ℂ) * s j z) : F) = A ((a : ℂ) * z)
    (((a : ℂ) * I / (1 - roundTorusMovingHemisphereDiscCoeff z * 0) ^ 2) * o j z)
  apply congrArg (fun w : ℂ ↦ (A ((a : ℂ) * z) w : F))
  simp only [mul_zero, sub_zero, one_pow, div_one, roundTorusMovingHemisphereDiscOrbitField_eq]
  calc
    (a : ℂ) * s j z = (a : ℂ) * (I * -I) * s j z := by rw [mul_neg, Complex.I_mul_I, neg_neg, mul_one]
    _ = _ := by ring

end JainFirst.NativeInterface.V2
