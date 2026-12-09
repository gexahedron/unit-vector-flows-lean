module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWMeasuredValueControl
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWMeasuredRemainder

/-! One common original measured source ball, and the genuine quadratic
remainder estimate there, for both face carriers of the already fixed W.
The fibre sub-ball used for the estimate does not change any native tube. -/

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
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem norm_remainder_diff_le_of_uniform_value
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {B K : ℝ} (hK : 0 ≤ K)
    (V : X →L[ℝ] Z) (hV : ‖V‖ ≤ B) (R : X → Y) (u v : X)
    (hR : ‖R u - R v‖ ≤
      K * ((‖V u‖ + ‖V v‖) * ‖u-v‖ + ‖V (u-v)‖ * (‖u‖ + ‖v‖))) :
    ‖R u - R v‖ ≤ (2*K*B) * (‖u‖ + ‖v‖) * ‖u-v‖ := by
  have hu := V.le_of_opNorm_le hV u
  have hv := V.le_of_opNorm_le hV v
  have huv := V.le_of_opNorm_le hV (u-v)
  calc
    ‖R u - R v‖ ≤ K * ((‖V u‖ + ‖V v‖) * ‖u-v‖ + ‖V (u-v)‖ * (‖u‖ + ‖v‖)) := hR
    _ ≤ K * ((B*‖u‖ + B*‖v‖) * ‖u-v‖ + (B*‖u-v‖) * (‖u‖ + ‖v‖)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right (add_le_add hu hv) (norm_nonneg (u-v)))
          (mul_le_mul_of_nonneg_right huv (add_nonneg (norm_nonneg u) (norm_nonneg v)))) hK
    _ = _ := by ring

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "OTag" => RetainedOrdinaryDiscTag P
local notation "TTag" => RetainedOriginalTrineDiscCarrier F aL

/-- On one common closed ball in the genuine measured source norm,
both native rows lie in their original coordinate regions and obey the
quadratic remainder inequality in their original measured targets. -/
theorem exists_actual_uniform_measured_quadratic_remainder_on_source_ball
    (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains) :
    ∃ (r K B ρ : ℝ), 0 < r ∧ r < W.radius ∧ 0 < K ∧ 0 < B ∧
      0 < ρ ∧ ρ = (r/2)/(B+1) ∧
      (∀ (j : OTag) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        let Q := W.ordinaryMeasured j.1 j.2 node ε hε
        let X := FaceConformalW1p j.2.2.1 node ε δ Q.native.chart.planes
        (∀ d ∈ closedBall (0 : X) ρ,
          d ∈ Q.region ∧ ‖Q.physicalValue d‖ ≤ r/2 ∧
            ∀ z : ℝ × ℝ, Q.readValue d z ∈ ball (0 : Fibre) r) ∧
        (∀ u ∈ closedBall (0 : X) ρ, ∀ v ∈ closedBall (0 : X) ρ,
          ‖remainder Q.equation Q.derivative u - remainder Q.equation Q.derivative v‖ ≤
            (2*K*B) * (‖u‖ + ‖v‖) * ‖u-v‖)) ∧
      (∀ (j : TTag) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        let Q := W.trineMeasured j.1 j.2.1 j.2.2 node ε hε
        let X := FaceConformalW1p j.2.1 node ε δ Q.native.chart.planes
        (∀ d ∈ closedBall (0 : X) ρ,
          d ∈ Q.region ∧ ‖Q.physicalValue d‖ ≤ r/2 ∧
            ∀ z : ℝ × ℝ, Q.readValue d z ∈ ball (0 : TrineArcFibre) r) ∧
        (∀ u ∈ closedBall (0 : X) ρ, ∀ v ∈ closedBall (0 : X) ρ,
          ‖remainder Q.equation Q.derivative u - remainder Q.equation Q.derivative v‖ ≤
            (2*K*B) * (‖u‖ + ‖v‖) * ‖u-v‖)) := by
  obtain ⟨r,K,hr,hrW,hK,hOrd,hTri⟩ := W.exists_actual_uniform_measured_value_remainder hw hεL hπ hW
  obtain ⟨B,hB,hOrdV,hTriV⟩ := W.exists_actual_uniform_measured_physicalValue_norm hw.1.le
  let ρ := (r/2)/(B+1)
  have hρ : 0 < ρ := div_pos (half_pos hr) (add_pos hB zero_lt_one)
  refine ⟨r,K,B,ρ,hr,hrW,hK,hB,hρ,rfl,?_,?_⟩
  · intro j node ε hε hε₁
    dsimp only
    let Q := W.ordinaryMeasured j.1 j.2 node ε hε
    have hRad : r ≤ Q.native.tube.radius := by
      change r ≤ (W.ordinaryMeasured j.1 j.2 node ε hε).native.tube.radius
      rw [W.ordinaryMeasured_original_radius j.1 j.2 node ε hε]
      exact hrW.le
    have hQ : ‖Q.physicalValue‖ ≤ B := hOrdV j node ε hε
    obtain ⟨ρ',_,hρ',hIn⟩ := Q.exists_closed_source_ball_in_physical_ball hr hRad hB.le hQ
    subst ρ'
    refine ⟨hIn,?_⟩
    intro u hu v hv
    obtain ⟨huR,_,huV⟩ := hIn u hu
    obtain ⟨hvR,_,hvV⟩ := hIn v hv
    exact norm_remainder_diff_le_of_uniform_value hK.le Q.physicalValue hQ
      (remainder Q.equation Q.derivative) u v
      (hOrd j node ε hε hε₁ u v huR hvR (fun z _ ↦ huV z) (fun z _ ↦ hvV z))
  · intro j node ε hε hε₁
    dsimp only
    let Q := W.trineMeasured j.1 j.2.1 j.2.2 node ε hε
    have hRad : r ≤ Q.native.tube.radius := by
      change r ≤ (W.trineMeasured j.1 j.2.1 j.2.2 node ε hε).native.tube.radius
      rw [W.trineMeasured_original_radius j.1 j.2.1 j.2.2 node ε hε]
      exact hrW.le
    have hQ : ‖Q.physicalValue‖ ≤ B := hTriV j node ε hε
    obtain ⟨ρ',_,hρ',hIn⟩ := Q.exists_closed_source_ball_in_physical_ball hr hRad hB.le hQ
    subst ρ'
    refine ⟨hIn,?_⟩
    intro u hu v hv
    obtain ⟨huR,_,huV⟩ := hIn u hu
    obtain ⟨hvR,_,hvV⟩ := hIn v hv
    exact norm_remainder_diff_le_of_uniform_value hK.le Q.physicalValue hQ
      (remainder Q.equation Q.derivative) u v
      (hTri j.1 j.2.1 j.2.2 node ε hε hε₁ u v huR hvR (fun z _ ↦ huV z) (fun z _ ↦ hvV z))

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_uniform_measured_quadratic_remainder_on_source_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_actual_uniform_measured_quadratic_remainder_on_source_ball

end JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
