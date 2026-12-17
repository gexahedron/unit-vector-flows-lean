module

public import JainFirst.Floer.RoundDiscProductEquatorFrameRead
import all JainFirst.Floer.RoundDiscProductEquatorFrameRead
import all JainFirst.Floer.RoundDiscProductEquatorPhysical
import all JainFirst.Floer.RoundDiscProductEquatorCartesian
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube

/-! Read the actual equator boundary tangent and inverse frame bounds at every
state of the genuine native chart. -/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 110000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "K" => closedBall (0 : ℂ) 1
local notation "W" => RoundDiscEquatorNativeGraph (q := q)
local notation "e" => roundDiscEquatorModelLinear
local notation "u" => roundDiscEquatorNativeMap
local notation "fr" => roundDiscEquatorNativeFrame
local notation "V" => roundDiscEquatorNativeValue

/-- The selected inverse vertical frame recognizes exactly the ambient
embedded tangent of the real equator coordinate used by the same native map. -/
theorem roundDiscEquatorNativeFrame_boundary (hq : 2 < q) (a : Circle) {x : W}
    (hx : x ∈ roundDiscEquatorNativeRegion hq) (w : Circle)
    (v : TangentSpace (𝓡 2) (u hq a x ((circleInclusion w : K) : ℂ))) :
    fr hq a x ((circleInclusion w : K) : ℂ) v ∈ roundDiscEquatorNativePlanes w ↔
      v ∈ (mfderiv 𝓘(ℝ) (𝓡 2) (fun s : ℝ ↦ (roundDiscEquatorRealPoint a s).val)
        (e (V hq x (circleInclusion w))).re).range := by
  let z : K := circleInclusion w
  have hr := roundDiscEquatorNativeValue_lt hq hx z
  have hf := roundDiscEquatorNativeFrame_read hq a hx z v
  change fr hq a x (z : ℂ) v ∈ roundDiscEquatorNativePlanes 1 ↔ _
  rw [hf]
  exact roundDiscEquatorFrameAt_boundary_range a (V hq x z) hr
    (roundDiscEquatorNativeValue_boundary_real hq x w) v

/-- Uniform two-sided bounds apply to the actual selected frame, not only
some choice of finite-coordinate inverse differential. -/
theorem exists_roundDiscEquatorNativeFrame_bounds (hq : 2 < q) (a : Circle) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ roundDiscEquatorNativeRegion hq, ∀ z : K,
      ∀ v : TangentSpace (𝓡 2) (u hq a x z),
        ‖fr hq a x z v‖ ≤ C * ‖tangentSpaceCastModel (𝓡 2) (u hq a x z) v‖ ∧
          ‖tangentSpaceCastModel (𝓡 2) (u hq a x z) v‖ ≤ C * ‖fr hq a x z v‖ := by
  obtain ⟨C, hC, hB⟩ := exists_roundDiscEquatorFrameAt_bounds a
  refine ⟨C, hC, fun x hx z v ↦ ?_⟩
  rw [roundDiscEquatorNativeFrame_read hq a hx z]
  exact hB (V hq x z) (roundDiscEquatorNativeValue_lt hq hx z) v

end JainFirst.NativeInterface.V2
