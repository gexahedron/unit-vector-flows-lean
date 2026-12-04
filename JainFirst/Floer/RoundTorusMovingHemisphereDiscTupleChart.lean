module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscTupleIntrinsic
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscTupleGeometry
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscTupleIntrinsic
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscActiveInversionChart
import all JainFirst.Pairwise.TrineLabelManifolds
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Read the literal `globalEquatorCharts` extended chart on the actual
curved equator carrier. It is the product of the three exact circle
stereographic chart changes followed by the pinned finite-rank rechart. -/

public noncomputable section

open Complex Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.Slice.Block
open JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineReindex
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 135000

local notation "C" => (Fin 3 → Circle)
local notation "C₃" => (Circle × (Circle × Circle))
local notation "F" => EuclideanSpace ℝ (Fin 1)
local notation "V" => (Fin 3 → F)
local notation "V₃" => (F × (F × F))
local notation "Iᵥ" => 𝓘(ℝ, V₃)
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "B₁" => trineArcBrane true
local notation "κ" => roundTorusMovingHemisphereDiscTupleCarrier
local notation "A" => (ContinuousLinearEquiv.ofFinrankEq torus_finrank)

local instance : ChartedSpace V₃ C₃ :=
  inferInstanceAs (ChartedSpace (ModelProd F (ModelProd F F)) C₃)
attribute [local instance] equatorProductCharts

local instance : ChartedSpace (Fin 3 → ℝ) globalEquators := globalEquatorCharts

private theorem tupleChartAt (a : C) :
    chartAt (Fin 3 → ℝ) (show globalEquators from κ a) =
      (torusToLabel.symm.transOpenPartialHomeomorph (chartAt V₃ (circlesToTuple a))) ≫ₕ
        (A).toHomeomorph.toOpenPartialHomeomorph := by
  rw [tupleCarrier_apply]
  rw [show chartAt (Fin 3 → ℝ) (torusToLabel (circlesToTuple a)) =
      chartAt V₃ (torusToLabel (circlesToTuple a)) ≫ₕ (A).toHomeomorph.toOpenPartialHomeomorph from
      ChartedSpace.chartAt_ofFinrankEq torus_finrank _]
  rw [show chartAt V₃ (torusToLabel (circlesToTuple a)) =
      torusToLabel.symm.transOpenPartialHomeomorph
        (chartAt V₃ (torusToLabel.symm (torusToLabel (circlesToTuple a)))) from
      Homeomorph.pullbackChartedSpace_chartAt _ _, torusToLabel.symm_apply_apply]

private theorem tupleProductSource {a z : C} (hz : z ∈ (extChartAt LowerModel a).source) :
    circlesToTuple z ∈ (extChartAt Iᵥ (circlesToTuple a)).source := by
  rw [TauCeti.extChartAt_pi] at hz
  let u : C₃ := circlesToTuple a
  let v : C₃ := circlesToTuple z
  change v ∈ (extChartAt Iᵥ u).source
  rw [← productTorusModel_eq, extChartAt_prod, PartialEquiv.prod_source]
  refine ⟨inv_chart_mem (hz 0 (by simp)), ?_⟩
  rw [extChartAt_prod, PartialEquiv.prod_source]
  exact ⟨inv_chart_mem (hz 1 (by simp)), inv_chart_mem (hz 2 (by simp))⟩

/-- The same real lifted chart sources are used at every marked state. -/
theorem roundTorusMovingHemisphereDiscTuple_extChartAt_mem {a z : C}
    (hz : z ∈ (extChartAt LowerModel a).source) : κ z ∈ (extChartAt (B₁).model (κ a)).source := by
  change (show globalEquators from κ z) ∈ (extChartAt Iₜ (show globalEquators from κ a)).source
  rw [extChartAt_source, tupleChartAt, OpenPartialHomeomorph.trans_source]
  constructor
  · change torusToLabel.symm (show globalEquators from κ z) ∈ (chartAt V₃ (circlesToTuple a)).source
    rw [tupleCarrier_apply, torusToLabel.symm_apply_apply, ← extChartAt_source (I := Iᵥ)]
    exact tupleProductSource hz
  · exact mem_univ _

/-- Actual linear transition of the physical intrinsic chart coordinates. -/
def roundTorusMovingHemisphereDiscTupleEvalLinear (a : C) : V ≃L[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearEquiv.piCongrRight (fun i ↦ circleEvalLinear (a i))).trans
    (((roundTorusMovingHemisphereDiscTupleLinearModel F).toContinuousLinearEquiv).trans A)

local notation "eL" => roundTorusMovingHemisphereDiscTupleEvalLinear

private theorem tupleProductRead (a z : C) :
    extChartAt Iᵥ (circlesToTuple a) (circlesToTuple z) =
      roundTorusMovingHemisphereDiscTupleLinearModel F (fun i ↦ circleEvalLinear (a i) (extChartAt LowerModel a z i)) := by
  let u : C₃ := circlesToTuple a
  let v : C₃ := circlesToTuple z
  change extChartAt Iᵥ u v = _
  rw [← productTorusModel_eq, TauCeti.extChartAt_prod_apply, TauCeti.extChartAt_prod_apply]
  change (extChartAt (𝓡 1) (a 0)⁻¹ (z 0)⁻¹,
    extChartAt (𝓡 1) (a 1)⁻¹ (z 1)⁻¹, extChartAt (𝓡 1) (a 2)⁻¹ (z 2)⁻¹) = _
  simp only [TauCeti.extChartAt_pi_apply]
  exact Prod.ext (inv_chart_apply (a 0) (z 0))
    (Prod.ext (inv_chart_apply (a 1) (z 1)) (inv_chart_apply (a 2) (z 2)))

/-- The original expanded chart is evaluated in the target's actual atlas. -/
theorem roundTorusMovingHemisphereDiscTuple_extChartAt (a z : C) :
    extChartAt (B₁).model (κ a) (κ z) = eL a (extChartAt LowerModel a z) := by
  change extChartAt Iₜ (show globalEquators from κ a) (show globalEquators from κ z) = _
  rw [extChartAt_coe, modelWithCornersSelf_coe, id_comp, tupleChartAt]
  change A (chartAt V₃ (circlesToTuple a) (torusToLabel.symm (show globalEquators from κ z))) = _
  rw [tupleCarrier_apply, torusToLabel.symm_apply_apply]
  have he : chartAt V₃ (circlesToTuple a) (circlesToTuple z) =
      extChartAt Iᵥ (circlesToTuple a) (circlesToTuple z) := by
    rw [extChartAt_coe, modelWithCornersSelf_coe, id_comp]
  rw [he, tupleProductRead]
  rfl

/-- Exact literal centred global-equator evaluation, not an affine tangent surrogate. -/
theorem roundTorusMovingHemisphereDiscTuple_centeredExtChartAt (a z : C) :
    extChartAt (B₁).model (κ a) (κ z) - extChartAt (B₁).model (κ a) (κ a) =
      eL a (extChartAt LowerModel a z - extChartAt LowerModel a a) := by
  calc
    _ = eL a (extChartAt LowerModel a z) - eL a (extChartAt LowerModel a a) :=
      congrArg₂ (· - ·) (roundTorusMovingHemisphereDiscTuple_extChartAt a z)
        (roundTorusMovingHemisphereDiscTuple_extChartAt a a)
    _ = _ := ((eL a).map_sub _ _).symm

end JainFirst.NativeInterface.V2
