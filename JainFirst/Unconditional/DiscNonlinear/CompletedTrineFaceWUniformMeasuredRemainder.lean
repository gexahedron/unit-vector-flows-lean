module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceMeasuredActualRemainder
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWActualScaledFibres
import all JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceMeasuredScaledFiniteEquation

/-! The exact paper completed-norm estimate on the actual local-S part
of the same retained joint W, with actual measured source and target and
literal continuous representatives. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

open Floer Floer.V4 NativeDiscFacePreglue OrdinaryStage NativeInterface.V2
open _root_.JainFirst.Pairwise.TrineAmbient TrineFace JainFirst.Analysis JainFirst.StripGluing

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Point" => (ℝ × ℝ)
local notation "E₃" => TrineArcFibre

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "SCh" => HamiltonianChord (F.data aL) globalTrine globalEquators

variable (W : RetainedJointOriginalDiscW P δ)

/-- The exact local-S measured section has one value-based quadratic
difference constant and one positive fibre radius before all native
faces and insertion parameters, with no source-norm smallness required. -/
theorem exists_actual_trine_uniform_measured_value_remainder
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains)
    :
    ∃ r > (0:ℝ), r = W.radius/2 ∧ ∃ L > (0:ℝ), ∀ (x : SCh) (side : Bool)
      (b : RetainedOriginalTrineFaceFibre F aL x side) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
      let Q := W.trineMeasured x side b node ε hε
      ∀ (u v : FaceConformalW1p side node ε δ Q.native.chart.planes),
        u ∈ Q.region → v ∈ Q.region →
        (∀ z ∈ Floer.closedStrip, Q.readValue u z ∈ ball (0 : E₃) r) →
        (∀ z ∈ Floer.closedStrip, Q.readValue v z ∈ ball (0 : E₃) r) →
        ‖remainder Q.equation Q.derivative u - remainder Q.equation Q.derivative v‖ ≤
          L * ((‖Q.physicalValue u‖ + ‖Q.physicalValue v‖) * ‖u-v‖ +
            ‖Q.physicalValue (u-v)‖ * (‖u‖ + ‖v‖)) := by
  obtain ⟨L,hL,hLip⟩ := W.exists_actual_trine_scaled_fibre_lipschitz hεL hπ hW
  let r := W.radius/2
  have hr : 0 < r := half_pos W.radius_pos
  refine ⟨r,hr,rfl,2*L+1,add_pos_of_nonneg_of_pos (by positivity) zero_lt_one,?_⟩
  intro x side b node ε hε hε1
  dsimp only
  intro u v hu hv huV hvV
  let Q := W.trineMeasured x side b node ε hε
  let f := preglue b node hε
  let T := (W.trineFrames x side b).transport node ε hε
  obtain ⟨K,U,hK,hU,hKU,hDom⟩ := hW.2 x
  obtain ⟨hP,hQRadius,hTube,S,hS,_⟩ := (W.trine x side b node ε hε).property
  have hRadiusS : S.radius = W.radius := (literal_tube_pair_eq Q.native.tube S hP hS
    (F.data aL) (0,0) 0).1.symm.trans hQRadius
  obtain ⟨hRange,hSub⟩ := hDom side b node ε hε
  have hUprod : U ×ˢ ball (0 : E₃) S.radius ⊆ trineSpatialResidualDomain f := by
    rw [hRadiusS]
    exact hSub
  have h := trine_measured_value_remainder_sub_le_of_actual_scaled_bounds hεL hπ b node hε T Q S
    hP hS hTube U hU (hRange.trans hKU) hUprod hL
    (fun z hz a ha b' hb ↦
      hLip x side b node ε hε hε1 z (Ioo_subset_Icc_self hz) a b' ha hb)
    u v hu hv huV hvV
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

end JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_trine_uniform_measured_value_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_trine_uniform_measured_value_remainder
