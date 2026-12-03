module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscLowerGeometry
public import JainFirst.Floer.RoundDiscProductEquatorLiftedChart
import all Mathlib.Analysis.Complex.Circle
import all JainFirst.Floer.RoundDiscProductEquatorLiftedChart
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.Native.BlockF2Branes

/-! Simultaneous genuine circle phase lifts for the three coordinates of
one selected round lower marked hemisphere chart. -/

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
local notation "Iᴿ" => 𝓘(ℝ, R)

/-- The three simultaneous actual Cayley lifts of the first mark. -/
def roundTorusMovingHemisphereDiscMarkedPhase (a : C) (r : R) : C :=
  fun i ↦ roundDiscEquatorCircleCurve (a i) (r i)

theorem contMDiff_roundTorusMovingHemisphereDiscMarkedPhase (a : C) :
    ContMDiff Iᴿ Iᶜ ∞ (roundTorusMovingHemisphereDiscMarkedPhase a) := by
  exact contMDiff_pi_iff.mpr fun i ↦
    (contMDiff_roundDiscEquatorCircleCurve (a i)).comp
      (ContinuousLinearMap.proj i : R →L[ℝ] ℝ).contDiff.contMDiff

@[simp] theorem roundTorusMovingHemisphereDiscMarkedPhase_zero (a : C) :
    roundTorusMovingHemisphereDiscMarkedPhase a 0 = a := by
  unfold roundTorusMovingHemisphereDiscMarkedPhase
  funext i
  exact roundDiscEquatorCircleCurve_zero (a i)

end JainFirst.NativeInterface.V2
