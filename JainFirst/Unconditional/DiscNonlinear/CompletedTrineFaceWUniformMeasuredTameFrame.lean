module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredNativeTubeFrameBound
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceActualTameMetricReindex

/-! Direct original local-S regional tame metric comparison in the
literal frame of the same measured W. The given retained W already
contains model frame norm bounds before each node and scale; passing to
a finite maximum selects no geometry or tube. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

open Floer Floer.V4 NativeDiscFacePreglue OrdinaryStage NativeInterface.V2
open _root_.JainFirst.Pairwise.TrineAmbient TrineFace JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Carrier" => RetainedOriginalTrineDiscCarrier F aL

variable (W : RetainedJointOriginalDiscW P δ)

/-- The actual local-S target frame of every regional measured state
is controlled in both directions by the datum metric. -/
def TrineMeasuredTameFrameBoundAt (c : Carrier) (L : ℝ) : Prop :=
  ∀ (node ε : ℝ) (hε : 0 < ε),
    let Q := W.trineMeasured c.1 c.2.1 c.2.2 node ε hε
    ∀ d : FaceConformalW1p c.2.1 node ε δ Q.native.chart.planes,
      d ∈ Q.region → ∀ z ∈ Floer.closedStrip,
      let p := stripMap (Q.map d) z
      ∀ w : TangentSpace I₃ p,
        let τ := Real.sqrt (trineProductForm.eval₂ p w
          ((F.data aL).complexStructure.tangentEndomorphism (z.2,p) w))
        ‖Q.frame d z w‖ ≤ L*τ ∧ τ ≤ L*‖Q.frame d z w‖

theorem exists_actual_trine_uniform_measured_tame_frame :
    ∃ L > (0:ℝ), ∀ c : Carrier, W.TrineMeasuredTameFrameBoundAt c L := by
  classical
  let D := F.data aL
  let : Finite Carrier := W.trine_carrier_finite
  let : Fintype Carrier := Fintype.ofFinite Carrier
  let B := (∑ c : Carrier, W.trineFrameBound c.1)+1
  have hC : ∀ c : Carrier, 0 ≤ W.trineFrameBound c.1 := fun c ↦ (W.trineFrameBound_pos c.1).le
  have hSum : 0 ≤ ∑ c : Carrier, W.trineFrameBound c.1 :=
    Finset.sum_nonneg (fun c _ ↦ hC c)
  have hB : 0 < B := add_pos_of_nonneg_of_pos hSum zero_lt_one
  obtain ⟨B₀,hB₀,hModel⟩ := exists_trine_original_model_norm_le_tame D
  obtain ⟨B₁,hB₁,hTame⟩ := exists_trine_original_tame_norm_le_model D
  refine ⟨max (B*B₀) (B₁*B),(mul_pos hB hB₀).trans_le (le_max_left _ _),?_⟩
  intro c
  unfold TrineMeasuredTameFrameBoundAt
  intro node ε hε
  dsimp only
  intro d hd z hz w
  let Q := W.trineMeasured c.1 c.2.1 c.2.2 node ε hε
  let p := stripMap (Q.map d) z
  let τ := Real.sqrt (trineProductForm.eval₂ p w (D.complexStructure.tangentEndomorphism (z.2,p) w))
  obtain ⟨hP,_,_,S,hS,hFrame⟩ := (W.trine c.1 c.2.1 c.2.2 node ε hε).property
  obtain ⟨hF,hI⟩ := Q.norm_frame_le_of_exact_native_tube S hP hS (W.trineFrameBound c.1) hFrame hd hz w
  have hFB : W.trineFrameBound c.1 ≤ B :=
    (Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_univ c)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hForward := hF.trans (mul_le_mul_of_nonneg_right hFB (norm_nonneg _))
  have hInverse := hI.trans (mul_le_mul_of_nonneg_right hFB (norm_nonneg _))
  have hM : ‖tangentSpaceCastModel I₃ p w‖ ≤ B₀*τ := hModel z.2 hz p w
  have hT : τ ≤ B₁*‖tangentSpaceCastModel I₃ p w‖ := hTame z.2 hz p w
  change ‖Q.frame d z w‖ ≤ max (B*B₀) (B₁*B)*τ ∧ τ ≤ max (B*B₀) (B₁*B)*‖Q.frame d z w‖
  constructor
  · apply hForward.trans
    calc
      _ ≤ B*(B₀*τ) := mul_le_mul_of_nonneg_left hM hB.le
      _ = (B*B₀)*τ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · apply hT.trans
    calc
      _ ≤ B₁*(B*‖Q.frame d z w‖) := mul_le_mul_of_nonneg_left hInverse hB₁.le
      _ = (B₁*B)*‖Q.frame d z w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_trine_uniform_measured_tame_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_trine_uniform_measured_tame_frame
