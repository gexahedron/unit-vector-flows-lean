module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscTupleGeometry
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscActiveInversionChart
import all JainFirst.Pairwise.TrineLabelManifolds
import all JainFirst.Pairwise.TrineNativeAreaRestrictions
import all JainFirst.Floer.RoundDiscProductConstantEquator
import all JainFirst.EquatorRelativeArea
import all JainFirst.EquatorAreaSymmetry

/-! The intrinsic map goes into the literal global-equator label with
its existing pulled-back/recharted atlas. Its physical map is exactly
coordinate regrouping of the already certified lower brane inclusion. -/

public noncomputable section

open Complex Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.Slice.Block
open JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineReindex
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000

local notation "C" => (Fin 3 → Circle)
local notation "C₃" => (Circle × (Circle × Circle))
local notation "F" => EuclideanSpace ℝ (Fin 1)
local notation "V₃" => (F × (F × F))
local notation "I₁" => (𝓡 1)
local notation "Iᵥ" => 𝓘(ℝ, V₃)
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "φ" => coordinateDiffeomorph
local notation "B₀" => lowerBrane (0 : ℝ)
local notation "B₁" => trineArcBrane true

local instance : ChartedSpace V₃ C₃ :=
  inferInstanceAs (ChartedSpace (ModelProd F (ModelProd F F)) C₃)
local instance : ChartedSpace (Fin 3 → ℝ) globalEquators := globalEquatorCharts

private def circlesToTuple : C ≃ₘ⟮LowerModel, Iᵥ⟯ C₃ where
  toFun x := ((x 0)⁻¹, (x 1)⁻¹, (x 2)⁻¹)
  invFun x := ![x.1⁻¹, x.2.1⁻¹, x.2.2⁻¹]
  left_inv x := by funext i; fin_cases i <;> exact inv_inv _
  right_inv x := Prod.ext (inv_inv _) (Prod.ext (inv_inv _) (inv_inv _))
  contMDiff_toFun := by
    rw [← productTorusModel_eq]
    exact (smooth_circleInv.comp contMDiff_apply).prodMk
      ((smooth_circleInv.comp contMDiff_apply).prodMk (smooth_circleInv.comp contMDiff_apply))
  contMDiff_invFun := by
    rw [← productTorusModel_eq]
    apply contMDiff_pi_iff.2
    intro i
    fin_cases i
    · exact smooth_circleInv.comp contMDiff_fst
    · exact smooth_circleInv.comp (contMDiff_fst.comp contMDiff_snd)
    · exact smooth_circleInv.comp (contMDiff_snd.comp contMDiff_snd)

/-- Parametrize the actual nested global-equator intrinsic atlas by the
original round lower circle carrier, with its correct phases. -/
def roundTorusMovingHemisphereDiscTupleCarrier : C ≃ₘ⟮LowerModel, (B₁).model⟯ (B₁).carrier := by
  change C ≃ₘ⟮LowerModel, Iₜ⟯ globalEquators
  exact circlesToTuple.trans torusLabelDiffeomorph

local notation "κ" => roundTorusMovingHemisphereDiscTupleCarrier

private theorem tupleCarrier_apply (a : C) :
    (show globalEquators from κ a) = torusToLabel (circlesToTuple a) := by
  change torusLabelDiffeomorph (circlesToTuple a) = _
  simp only [torusLabelDiffeomorph, Homeomorph.coe_toDiffeomorphOfChartAt]

private theorem tupleEquatorComponent (a : Circle) :
    globalEquatorParam a⁻¹ = (roundDiscSphereEquatorPoint a).val := by
  rw [globalEquatorParam_eq_roundCircle, inv_inv]
  change OnePoint.homeomorphSphere ((a : ℂ) : OnePoint ℂ) = TiltedTorus.sphereCoordinates ((a : ℂ) : OnePoint ℂ)
  exact (roundRiemannSphere_apply _).symm

/-- This is exactly the physical transport of the original smooth brane
embedding, not just another parametrization of the same topological set. -/
theorem roundTorusMovingHemisphereDiscTuple_embedding (a : C) :
    (B₁).embedding (κ a) = φ ((B₀).embedding a) := by
  change (show globalEquators from κ a).val = toTuple ((B₀).embedding a)
  rw [tupleCarrier_apply, torusToLabel_val]
  change (globalEquatorParam (a 0)⁻¹, globalEquatorParam (a 1)⁻¹, globalEquatorParam (a 2)⁻¹) = _
  rw [toTuple, roundTorusMovingHemisphereDiscLower_embedding_apply,
    roundTorusMovingHemisphereDiscLower_embedding_apply, roundTorusMovingHemisphereDiscLower_embedding_apply]
  exact Prod.ext (tupleEquatorComponent (a 0))
    (Prod.ext (tupleEquatorComponent (a 1)) (tupleEquatorComponent (a 2)))

end JainFirst.NativeInterface.V2
