module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryMeasuredRemainder
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWUniformMeasuredRemainder

/-! The common completed-norm estimate for both original disc-face
families of the already selected W. Only the estimate radius is
subordinate: the original completed section, norm, measure, branes,
chart radius, and derivative are unchanged on every row. -/

@[expose] public noncomputable section

open Metric Set TauCeti
open scoped ENNReal

namespace JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis JainFirst.StripGluing
  OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "E₃" => TrineArcFibre
local notation "SCh" => HamiltonianChord (F.data aL) globalTrine globalEquators

/-- One fibre radius and one constant for the two measured remainders of
the same original W, for all actual ordinary and local-S faces. No
source-ball smallness or replacement of that W is used. -/
theorem exists_actual_uniform_measured_value_remainder
    (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains) :
    ∃ (r C : ℝ), 0 < r ∧ r < W.radius ∧ 0 < C ∧
      (∀ (j : RetainedOrdinaryDiscTag P) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        let Q := W.ordinaryMeasured j.1 j.2 node ε hε
        ∀ (u v : FaceConformalW1p j.2.2.1 node ε δ Q.native.chart.planes),
          u ∈ Q.region → v ∈ Q.region →
          (∀ z ∈ Floer.closedStrip, Q.readValue u z ∈ ball (0 : Fibre) r) →
          (∀ z ∈ Floer.closedStrip, Q.readValue v z ∈ ball (0 : Fibre) r) →
          ‖remainder Q.equation Q.derivative u - remainder Q.equation Q.derivative v‖ ≤
            C * ((‖Q.physicalValue u‖ + ‖Q.physicalValue v‖) * ‖u-v‖ +
              ‖Q.physicalValue (u-v)‖ * (‖u‖ + ‖v‖))) ∧
      (∀ (x : SCh) (side : Bool) (b : RetainedOriginalTrineFaceFibre F aL x side)
        (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        let Q := W.trineMeasured x side b node ε hε
        ∀ (u v : FaceConformalW1p side node ε δ Q.native.chart.planes),
          u ∈ Q.region → v ∈ Q.region →
          (∀ z ∈ Floer.closedStrip, Q.readValue u z ∈ ball (0 : E₃) r) →
          (∀ z ∈ Floer.closedStrip, Q.readValue v z ∈ ball (0 : E₃) r) →
          ‖remainder Q.equation Q.derivative u - remainder Q.equation Q.derivative v‖ ≤
            C * ((‖Q.physicalValue u‖ + ‖Q.physicalValue v‖) * ‖u-v‖ +
              ‖Q.physicalValue (u-v)‖ * (‖u‖ + ‖v‖))) := by
  obtain ⟨rₒ,Cₒ,hrₒ,hrW,hCₒ,hOrd⟩ := W.exists_ordinary_measured_value_remainder_bound hw hW
  obtain ⟨rₜ,hrₜ,_,Cₜ,hCₜ,hTrine⟩ := W.exists_actual_trine_uniform_measured_value_remainder hεL hπ hW
  let r := min rₒ rₜ
  have hro : r ≤ rₒ := min_le_left _ _
  have hrt : r ≤ rₜ := min_le_right _ _
  refine ⟨r,Cₒ+Cₜ,lt_min hrₒ hrₜ,hro.trans_lt hrW,add_pos hCₒ hCₜ,?_,?_⟩
  · intro j node ε hε hε₁
    dsimp only
    intro u v hu hv huV hvV
    exact (hOrd j node ε hε hε₁ u v hu hv
      (fun z hz ↦ ball_subset_ball hro (huV z hz))
      (fun z hz ↦ ball_subset_ball hro (hvV z hz))).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCₜ.le) (by positivity))
  · intro x side b node ε hε hε₁
    dsimp only
    intro u v hu hv huV hvV
    exact (hTrine x side b node ε hε hε₁ u v hu hv
      (fun z hz ↦ ball_subset_ball hrt (huV z hz))
      (fun z hz ↦ ball_subset_ball hrt (hvV z hz))).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCₒ.le) (by positivity))

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_uniform_measured_value_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_actual_uniform_measured_value_remainder

end JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
