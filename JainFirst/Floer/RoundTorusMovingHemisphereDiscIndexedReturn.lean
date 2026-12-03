module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscReturnNative
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeReturnPhysical
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedSection
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedTube
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscPhaseGeometry
import all Mathlib.Basic.Complex.Basic
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscPhaseGeometry
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscReturnNative
import all JainFirst.Floer.RoundDiscNativeSmoothCore
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeSection
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscAffineSphere
import all JainFirst.Floer.RoundDiscProductEquatorLiftedChart
import all JainFirst.Floer.RoundDiscProductEquatorRealChart
import all JainFirst.Floer.RoundDiscProductSection

/-! Explicit original native returns of nearby actual normalized standard
hemispheres, not a weak regularity bootstrap.  The moving branch and the
two real constant branches return in the very same completed coordinates. -/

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
local notation "R" => (Fin 3 → ℝ)
local notation "C" => (Fin 3 → Circle)
local notation "U" => RoundTorusMovingHemisphereDiscIndexedGraph (q := q)
local notation "W" => RoundTorusMovingHemisphereDiscNativeGraph (q := q)
local notation "G" => roundTorusMovingHemisphereDiscIndexedDomainEquiv (q := q)
local notation "g" => roundTorusMovingHemisphereDiscNativeEquiv (q := q)
local notation "Z" => roundTorusMovingHemisphereDiscIndexedSection
local notation "Iℝ" => 𝓘(ℝ, ℂ)
local notation "J" => TiltedTorus.sphereStructure
local notation "K" => closedDisc
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "u" => roundTorusMovingHemisphereDiscIndexedMap
local notation "m" => roundTorusMovingHemisphereDiscNativeMap
local notation "c" => roundDiscEquatorNativeMap
local notation "rtn" => roundTorusMovingHemisphereDiscNativeReturn
local notation "sp" => roundTorusMovingHemisphereDiscSpherePoint
local notation "σ" => roundTorusMovingHemisphereDiscIndexedSlice
local notation "ev" => roundTorusMovingHemisphereDiscIndexedEvaluation

def roundTorusMovingHemisphereDiscConstantReturn (hq : 2 < q) (r : ℝ) :
    RoundDiscEquatorNativeGraph (q := q) := ((roundDiscEquatorNativeKernelEquiv hq).symm r).val

local notation "crt" => roundTorusMovingHemisphereDiscConstantReturn

theorem roundTorusMovingHemisphereDiscConstantReturn_map (hq : 2 < q) (a : Circle) (r : ℝ) :
    EqOn (c hq a (crt hq r)) (fun _ : ℂ ↦ (roundDiscSphereEquatorPoint (roundDiscEquatorCircleCurve a r)).val) K := by
  intro z hz
  let x := (roundDiscEquatorNativeKernelEquiv hq).symm r
  have h := roundDiscEquatorNativeKernel_value hq x ⟨z, hz⟩
  rw [(roundDiscEquatorNativeKernelEquiv hq).apply_symm_apply] at h
  rw [roundDiscEquatorNativeMap_apply hq a (crt hq r) ⟨z, hz⟩, roundDiscEquatorCircleCurve_embed]
  change (roundDiscEquatorCoordinate a).symm (L (roundDiscEquatorNativeValue hq x.val ⟨z, hz⟩)) =
    (roundDiscEquatorCoordinate a).symm (r : ℂ)
  rw [h]

/-- Nearby physical normalized standard maps are written continuously in
the original indexed lower carrier, with its exact varied-boundary tube. -/
def roundTorusMovingHemisphereDiscIndexedReturn (hq : 2 < q) (r : R) : U :=
  (G).symm (rtn hq (2 * r 0), crt hq (r 1), crt hq (r 2))

local notation "ret" => roundTorusMovingHemisphereDiscIndexedReturn

theorem continuous_roundTorusMovingHemisphereDiscIndexedReturn (hq : 2 < q) :
    Continuous (ret hq) := by
  have hc : Continuous (crt hq) := continuous_subtype_val.comp (roundDiscEquatorNativeKernelEquiv hq).symm.continuous
  exact (G).symm.continuous.comp (((continuous_roundTorusMovingHemisphereDiscNativeReturn hq).comp
    (continuous_const.mul (continuous_apply 0))).prodMk
      ((hc.comp (continuous_apply 1)).prodMk (hc.comp (continuous_apply 2))))

@[simp] theorem roundTorusMovingHemisphereDiscIndexedReturn_zero (hq : 2 < q) :
    ret hq 0 = 0 := by
  simp [roundTorusMovingHemisphereDiscIndexedReturn, roundTorusMovingHemisphereDiscConstantReturn]

theorem roundTorusMovingHemisphereDiscIndexedReturn_slice (hq : 2 < q) (r : R) :
    σ hq (ret hq r) = 0 := by
  rw [roundTorusMovingHemisphereDiscIndexedSlice_read, roundTorusMovingHemisphereDiscIndexedReturn,
    (G).apply_symm_apply, roundTorusMovingHemisphereDiscScalarSlice_zero_iff]
  change roundTorusMovingHemisphereDiscScalarValue hq (g (rtn hq (2 * r 0))) ⟨0, by simp⟩ = 0
  rw [roundTorusMovingHemisphereDiscNativeReturn, (g).apply_symm_apply,
    roundTorusMovingHemisphereDiscScalarReturn_value, roundTorusMovingHemisphereDiscReturnCoordinate_zero_source]

theorem roundTorusMovingHemisphereDiscIndexedReturn_eval (hq : 2 < q) (r : R) :
    ev hq (ret hq r) = r := by
  rw [roundTorusMovingHemisphereDiscIndexedEvaluation_read, roundTorusMovingHemisphereDiscIndexedReturn,
    (G).apply_symm_apply, roundTorusMovingHemisphereDiscNativeReturn_value]
  have h := roundTorusMovingHemisphereDiscReturnCoordinate_boundary (2 * r 0) (1 : Circle)
  rw [Circle.coe_one, one_mul] at h
  rw [h, Complex.ofReal_re, show (1 / 2 : ℝ) * (2 * r 0) = r 0 by ring]
  unfold roundTorusMovingHemisphereDiscConstantReturn
  rw [roundDiscEquatorNativeKernel_value, roundDiscEquatorNativeKernel_value,
    (roundDiscEquatorNativeKernelEquiv hq).apply_symm_apply,
    (roundDiscEquatorNativeKernelEquiv hq).apply_symm_apply, Complex.ofReal_re, Complex.ofReal_re]
  funext i
  fin_cases i <;> simp

theorem roundTorusMovingHemisphereDiscIndexedReturn_map (hq : 2 < q) (a : C) (r : R) :
    EqOn (u hq a (ret hq r)) (fun z ↦
      ![sp ((roundTorusMovingHemisphereDiscMarkedPhase a r 0 : ℂ) * z),
        (roundDiscSphereEquatorPoint (roundTorusMovingHemisphereDiscMarkedPhase a r 1)).val,
        (roundDiscSphereEquatorPoint (roundTorusMovingHemisphereDiscMarkedPhase a r 2)).val]) K := by
  intro z hz
  rw [roundTorusMovingHemisphereDiscIndexedMap_apply, roundTorusMovingHemisphereDiscIndexedReturn,
    (G).apply_symm_apply]
  have h := roundTorusMovingHemisphereDiscNativeReturn_map hq (a 0) (2 * r 0) hz
  rw [show 2 * r 0 / 2 = r 0 by ring] at h
  rw [h, roundTorusMovingHemisphereDiscConstantReturn_map hq (a 1) (r 1) hz,
    roundTorusMovingHemisphereDiscConstantReturn_map hq (a 2) (r 2) hz]
  rfl

/-- Exact nonlinear zeros for all nearby explicit normalized returns. -/
theorem eventually_roundTorusMovingHemisphereDiscIndexedReturn_zero_section (hq : 2 < q) (a : C) :
    ∀ᶠ r in 𝓝 (0 : R), Z hq (ret hq r) = 0 := by
  have hS := (roundTorusMovingHemisphereDiscNative_tubularRealization hq (a 0))
  have h0 : rtn hq 0 ∈ roundTorusMovingHemisphereDiscNativeRegion hq := by rw [roundTorusMovingHemisphereDiscNativeReturn_zero]; exact hS.2.2.1 hS.2.1
  have H : Continuous (fun r : R ↦ rtn hq (2 * r 0)) :=
    (continuous_roundTorusMovingHemisphereDiscNativeReturn hq).comp
      (continuous_const.mul (continuous_apply 0))
  have hn : ∀ᶠ r in 𝓝 (0 : R), rtn hq (2 * r 0) ∈ roundTorusMovingHemisphereDiscNativeRegion hq :=
    H.continuousAt (hS.1.mem_nhds (by simpa using h0))
  filter_upwards [hn] with r hr
  rw [roundTorusMovingHemisphereDiscIndexedSection_eq_zero, roundTorusMovingHemisphereDiscIndexedReturn,
    (G).apply_symm_apply]
  exact ⟨roundTorusMovingHemisphereDiscNativeReturn_zero_section hq (a 0) (2 * r 0) hr,
    ((roundDiscEquatorNativeKernelEquiv hq).symm (r 1)).property,
    ((roundDiscEquatorNativeKernelEquiv hq).symm (r 2)).property⟩

end JainFirst.NativeInterface.V2
