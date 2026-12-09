module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredValueNativeCompletion
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredPhysicalBall
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

/-! One value-control constant on exactly the same retained W, for all
ordinary and local-S disc carriers and all attaching nodes/scales. -/

@[expose] public noncomputable section

open Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "OTag" => (Σ s : Finset E, RetainedOrdinaryDiscCarrier P s)
local notation "TTag" => RetainedOriginalTrineDiscCarrier F aL

/-- The genuine measured Sobolev-to-sup estimate in the original W,
uniform before all rows, with no flat norm comparison or replacement
of the datum, weight, planes, or representative. -/
theorem RetainedJointOriginalDiscW.exists_actual_uniform_measured_physicalValue_norm
    (W : RetainedJointOriginalDiscW P δ) (hδ : 0 ≤ δ) :
    ∃ C > (0:ℝ),
      (∀ (j : OTag) (node ε : ℝ) (hε : 0 < ε),
        ‖(W.ordinaryMeasured j.1 j.2 node ε hε).physicalValue‖ ≤ C) ∧
      (∀ (j : TTag) (node ε : ℝ) (hε : 0 < ε),
        ‖(W.trineMeasured j.1 j.2.1 j.2.2 node ε hε).physicalValue‖ ≤ C) := by
  obtain ⟨CO,hO,hOrd⟩ := exists_uniform_conformalRetainedDiscSection_physicalValue_norm (E := Fibre)
  obtain ⟨CT,_,hTr⟩ := exists_uniform_conformalRetainedDiscSection_physicalValue_norm (E := TrineArcFibre)
  refine ⟨max CO CT, hO.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro j node ε hε
    exact (hOrd hδ (W.ordinaryMeasured j.1 j.2 node ε hε)).trans (le_max_left _ _)
  · intro j node ε hε
    exact (hTr hδ (W.trineMeasured j.1 j.2.1 j.2.2 node ε hε)).trans (le_max_right _ _)

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_uniform_measured_physicalValue_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointOriginalDiscW.exists_actual_uniform_measured_physicalValue_norm


/-- The same constant controls the supremum of the specified native
continuous representative, and every value of its actual physical
reader, simultaneously on both original face families. -/
theorem RetainedJointOriginalDiscW.exists_actual_uniform_measured_value_bound
    (W : RetainedJointOriginalDiscW P δ) (hδ : 0 ≤ δ) :
    ∃ C > (0:ℝ),
      (∀ (j : OTag) (node ε : ℝ) (hε : 0 < ε),
        let Q := W.ordinaryMeasured j.1 j.2 node ε hε
        ∀ (d : FaceConformalW1p j.2.2.1 node ε δ Q.native.chart.planes),
          ‖Q.physicalValue d‖ ≤ C*‖d‖ ∧ ∀ z : ℝ × ℝ, ‖Q.readValue d z‖ ≤ C*‖d‖) ∧
      (∀ (j : TTag) (node ε : ℝ) (hε : 0 < ε),
        let Q := W.trineMeasured j.1 j.2.1 j.2.2 node ε hε
        ∀ (d : FaceConformalW1p j.2.1 node ε δ Q.native.chart.planes),
          ‖Q.physicalValue d‖ ≤ C*‖d‖ ∧ ∀ z : ℝ × ℝ, ‖Q.readValue d z‖ ≤ C*‖d‖) := by
  obtain ⟨C,hC,hO,hT⟩ := W.exists_actual_uniform_measured_physicalValue_norm hδ
  refine ⟨C,hC,?_,?_⟩
  · intro j node ε hε
    dsimp only
    let Q := W.ordinaryMeasured j.1 j.2 node ε hε
    intro d
    have h := Q.physicalValue.le_of_opNorm_le (hO j node ε hε) d
    exact ⟨h,fun z ↦ (Q.norm_readValue_le_physicalValue_norm d z).trans h⟩
  · intro j node ε hε
    dsimp only
    let Q := W.trineMeasured j.1 j.2.1 j.2.2 node ε hε
    intro d
    have h := Q.physicalValue.le_of_opNorm_le (hT j node ε hε) d
    exact ⟨h,fun z ↦ (Q.norm_readValue_le_physicalValue_norm d z).trans h⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_uniform_measured_value_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointOriginalDiscW.exists_actual_uniform_measured_value_bound

end JainFirst.Unconditional.DiscNonlinear
