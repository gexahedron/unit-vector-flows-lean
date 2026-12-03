module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscActiveInversionGeometry
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
import all JainFirst.EquatorAreaSymmetry

/-! Read the active factor's actual intrinsic circle inversion in its
preferred stereographic charts. The linear map on the marked target is
derived from the real orthogonal geometry rather than assumed. -/

public noncomputable section

open Complex Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.Slice.Block
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000

local notation "C" => (Fin 3 → Circle)
local notation "S¹" => Metric.sphere (0 : ℂ) 1
local notation "F" => EuclideanSpace ℝ (Fin 1)
local notation "V" => (Fin 3 → F)
local notation "η" => roundTorusMovingHemisphereDiscInvertCarrier
local notation "c" => Complex.conjLIE.toLinearIsometry

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

private theorem conjugation_restrict (a : Circle) : (c).unitSphereMap a = a⁻¹ := by
  let a' : S¹ := a
  change (c).unitSphereMap a' = (show S¹ from a⁻¹)
  apply Subtype.ext
  exact (LinearIsometry.coe_unitSphereMap_apply (c) a').trans
    ((Complex.conjLIE_apply (a' : ℂ)).trans (Circle.coe_inv_eq_conj a).symm)

private theorem conjugation_restrict_neg (a : Circle) :
    (c).unitSphereMap (show S¹ from -a) = (show S¹ from -a⁻¹) :=
  (LinearIsometry.unitSphereMap_neg (c) (show S¹ from a)).trans
    (congrArg (fun x : S¹ ↦ -x) (conjugation_restrict a))

private theorem chartAt_circle (a : Circle) : chartAt F a = stereographic' 1 (-a) :=
  TauCeti.chartAt_sphere (n := 1) a

private theorem chartAt_circle_source (a : Circle) :
    (extChartAt (𝓡 1) a).source = {(-a)}ᶜ := by
  rw [extChartAt_source, chartAt_circle]
  exact stereographic'_source (n := 1) (show S¹ from -a)

private theorem inv_chart_mem {a z : Circle} (hz : z ∈ (extChartAt (𝓡 1) a).source) :
    z⁻¹ ∈ (extChartAt (𝓡 1) a⁻¹).source := by
  rw [chartAt_circle_source] at hz ⊢
  simp only [mem_compl_iff, mem_singleton_iff] at hz ⊢
  intro h
  apply hz
  exact (c).isometry_unitSphereMap.injective
    ((conjugation_restrict z).trans (h.trans (conjugation_restrict_neg a).symm))

private def circleEvalLinear (a : Circle) : F ≃L[ℝ] F := by
  let E₁ : F →ₗᵢ[ℝ] F := (c).stereographicModelMap (m := 1) (n := 1) (-a)
  exact (LinearIsometryEquiv.ofSurjective E₁
    (LinearMap.surjective_of_injective (f := E₁.toLinearMap) E₁.injective)).toContinuousLinearEquiv

private theorem circleEvalLinear_apply (a : Circle) (u : F) :
    circleEvalLinear a u = (c).stereographicModelMap (m := 1) (n := 1) (-a) u := by
  unfold circleEvalLinear
  rfl

private theorem inv_chart_apply (a z : Circle) :
    extChartAt (𝓡 1) a⁻¹ z⁻¹ = circleEvalLinear a (extChartAt (𝓡 1) a z) := by
  have h := (c).stereographic'_unitSphereMap (m := 1) (n := 1) (-a) z
  have H := congrArg₂ (fun x y : S¹ ↦ stereographic' 1 x y)
    (conjugation_restrict_neg a) (conjugation_restrict z)
  rw [circleEvalLinear_apply]
  simp only [extChartAt_coe, modelWithCornersSelf_coe, id_comp, chartAt_circle]
  exact H.symm.trans h

theorem roundTorusMovingHemisphereDiscInvertCarrier_contMDiff (i : Fin 3) : ContMDiff LowerModel LowerModel ∞ (η i) := by
  apply contMDiff_pi_iff.2
  intro j
  have hp : ContMDiff LowerModel (𝓡 1) ∞ (fun a : C ↦ a j) := contMDiff_apply
  by_cases h : j = i
  · have H : ContMDiff LowerModel (𝓡 1) ∞ (fun a : C ↦ (a j)⁻¹) := smooth_circleInv.comp hp
    simpa only [roundTorusMovingHemisphereDiscInvertCarrier, ite_eq_left h] using H
  · simpa only [roundTorusMovingHemisphereDiscInvertCarrier, ite_eq_right h] using hp

/-- The actual smooth inversion of one factor of the original intrinsic
carrier, leaving the other two coordinates unchanged. -/
@[expose] def roundTorusMovingHemisphereDiscActiveInversionCarrierDiffeomorph (i : Fin 3) :
    C ≃ₘ⟮LowerModel,LowerModel⟯ C where
  toFun := η i
  invFun := η i
  left_inv := roundTorusMovingHemisphereDiscInvertCarrier_inv i
  right_inv := roundTorusMovingHemisphereDiscInvertCarrier_inv i
  contMDiff_toFun := roundTorusMovingHemisphereDiscInvertCarrier_contMDiff i
  contMDiff_invFun := roundTorusMovingHemisphereDiscInvertCarrier_contMDiff i

/-- The exact change of the original real intrinsic chart coordinates. -/
def roundTorusMovingHemisphereDiscActiveInversionEvalLinear (i : Fin 3) (a : C) : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.piCongrRight (fun j ↦
    if j = i then circleEvalLinear (a j) else ContinuousLinearEquiv.refl ℝ F)

local notation "eL" => roundTorusMovingHemisphereDiscActiveInversionEvalLinear

/-- The genuine lower extended chart source maps to the genuine new source. -/
theorem roundTorusMovingHemisphereDiscActiveInversion_extChartAt_mem (i : Fin 3)
    {a z : C} (hz : z ∈ (extChartAt LowerModel a).source) :
    η i z ∈ (extChartAt LowerModel (η i a)).source := by
  rw [TauCeti.extChartAt_pi] at hz ⊢
  intro j hj
  change η i z j ∈ (extChartAt (𝓡 1) (η i a j)).source
  by_cases h : j = i
  · simpa only [roundTorusMovingHemisphereDiscInvertCarrier, ite_eq_left h] using
      (inv_chart_mem (hz j hj))
  · simpa only [roundTorusMovingHemisphereDiscInvertCarrier, ite_eq_right h] using (hz j hj)

/-- The actual extended chart of the original lower brane reads its
inversion by the above concrete linear equivalence. -/
theorem roundTorusMovingHemisphereDiscActiveInversion_extChartAt (i : Fin 3)
    (a z : C) : extChartAt LowerModel (η i a) (η i z) = eL i a (extChartAt LowerModel a z) := by
  funext j
  rw [TauCeti.extChartAt_pi_apply, roundTorusMovingHemisphereDiscActiveInversionEvalLinear,
    ContinuousLinearEquiv.piCongrRight_apply, TauCeti.extChartAt_pi_apply]
  by_cases h : j = i
  · simpa only [roundTorusMovingHemisphereDiscInvertCarrier, ite_eq_left h] using inv_chart_apply (a j) (z j)
  · simp only [roundTorusMovingHemisphereDiscInvertCarrier, ite_eq_right h, ContinuousLinearEquiv.refl_apply]

/-- Retain the actual curved, centred marked evaluation. -/
theorem roundTorusMovingHemisphereDiscActiveInversion_centeredExtChartAt (i : Fin 3) (a z : C) :
    extChartAt LowerModel (η i a) (η i z) - extChartAt LowerModel (η i a) (η i a) =
      eL i a (extChartAt LowerModel a z - extChartAt LowerModel a a) := by
  rw [map_sub, roundTorusMovingHemisphereDiscActiveInversion_extChartAt,
    roundTorusMovingHemisphereDiscActiveInversion_extChartAt]

end JainFirst.NativeInterface.V2
