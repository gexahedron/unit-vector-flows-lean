module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscPhaseGeometry
public import JainFirst.Floer.RoundDiscProductEquatorLiftedEvaluation
import all Mathlib.Analysis.Complex.Circle
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscPhaseGeometry
import all JainFirst.Floer.RoundDiscProductEquatorLiftedChart
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.Native.BlockF2Branes

/-! Invertible differential of the simultaneous literal first-mark phase
in the original lower brane extended chart. -/

public noncomputable section

open Complex Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 85000

open JainFirst.Native.Slice.Block

local notation "R" => (Fin 3 → ℝ)
local notation "C" => (Fin 3 → Circle)
local notation "Iᶜ" => LowerModel
local notation "V" => (Fin 3 → EuclideanSpace ℝ (Fin 1))

/-- Literal centered extended brane coordinate is locally invertible on
the actual three real marked parameters. -/
theorem exists_roundTorusMovingHemisphereDiscMarkedPhase_extChart_derivative (a : C) :
    ∃ B₀ : R ≃L[ℝ] V, HasFDerivAt (fun r : R ↦
      extChartAt Iᶜ a (roundTorusMovingHemisphereDiscMarkedPhase a r) - extChartAt Iᶜ a a)
      B₀.toContinuousLinearMap 0 := by
  choose D hD using fun i : Fin 3 ↦ exists_roundDiscEquatorCircleCurve_extChart_derivative (a i)
  let e : R ≃L[ℝ] V := ContinuousLinearEquiv.piCongrRight D
  refine ⟨e, hasFDerivAt_pi'' ?_⟩
  intro i
  have h (r : R) : (extChartAt Iᶜ a (roundTorusMovingHemisphereDiscMarkedPhase a r) - extChartAt Iᶜ a a) i =
      extChartAt (𝓡 1) (a i) (roundDiscEquatorCircleCurve (a i) (r i)) - extChartAt (𝓡 1) (a i) (a i) := by
    simp only [Pi.sub_apply, TauCeti.extChartAt_pi_apply, roundTorusMovingHemisphereDiscMarkedPhase]
  simp_rw [h]
  have hd := (hD i).comp (0 : R) (hasFDerivAt_apply (𝕜 := ℝ) i (0 : R))
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun x ↦ ?_)
  rfl

end JainFirst.NativeInterface.V2
