module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWUniformNativeOperators
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWAmbientBiLipschitzLiteral
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWUniformMeasuredTameFrame
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWScaledCompactBackground

/-! The actual local-S companion to the ordinary uniform frame packet.
The same W, tube, original frame and physical conformal factor are
retained. Only the radius on which estimates are imposed is reduced. -/

@[expose] public noncomputable section

open Function Manifold Matrix MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

open Floer Floer.V4 NativeDiscFacePreglue OrdinaryStage NativeInterface.V2
open _root_.JainFirst.Pairwise.TrineAmbient TrineFace JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Pt" => (ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Carrier" => RetainedOriginalTrineDiscCarrier F aL
local notation "Input" => ((ℝ × TrineSpatialJetFeatures) × Fibre)
local notation "TagSpace" => (Σ _ : Carrier, Input)
local notation "TagTopo" => constantSigmaFeatureTopology Carrier Input

variable (W : RetainedJointOriginalDiscW P δ)

def TrineTaggedNativeSupportAt (r : ℝ) (K : Carrier → Set Input) : Prop :=
  ∀ (c : Carrier) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
    let f := preglue c.2.2 node hε
    let T := (W.trineFrames c.1 c.2.1 c.2.2).transport node ε hε
    MapsTo (fun u : Pt × Fibre ↦ (scaled_trine_native_feature T c.2.1 node ε u.1,u.2))
      (Floer.closedStrip ×ˢ closedBall (0:Fibre) r) (K c) ∧
    K c ⊆ scaledTrineFaceFeatureDomain f

structure RetainedTrineUniformFramePacket where
  radius : ℝ
  bound : ℝ
  radius_pos : 0 < radius
  radius_lt : radius < W.radius
  bound_pos : 0 < bound
  nativeOperators : ∀ c : Carrier, W.TrineNativeFrameOperatorsAt c radius bound
  nonlinearInverse : ∀ c : Carrier, W.TrinePhysicalFibreDifferenceBound c radius bound
  targetDatumFrame : ∀ c : Carrier, W.TrineMeasuredTameFrameBoundAt c bound
  support : Carrier → Set Input
  support_compact : @IsCompact TagSpace TagTopo ((univ : Set Carrier).sigma support)
  support_readback : W.TrineTaggedNativeSupportAt radius support

/-- Uniform original local-S geometry on one physical fibre
sub-ball and the same registered W, for both source edges. -/
theorem exists_trine_uniform_frame_packet
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains) :
    Nonempty (W.RetainedTrineUniformFramePacket) := by
  obtain ⟨H,hH,hOps⟩ := W.exists_actual_trine_uniform_native_operators hεL hπ hW
  obtain ⟨ρ,hρ,_,I,hI,hInv⟩ := W.exists_actual_trine_uniform_physical_fibre_difference_bound hεL hπ hW
  obtain ⟨M,hM,hFrame⟩ := W.exists_actual_trine_uniform_measured_tame_frame
  obtain ⟨K,hK,hSupport⟩ := W.exists_actual_trine_tagged_scaled_compact_background hεL hπ hW
  let r := min ρ (W.radius/4)
  let C := H+I+M
  have hr : 0 < r := lt_min hρ (by linarith only [W.radius_pos])
  have hrH : r ≤ W.radius/4 := min_le_right _ _
  have hrK : r ≤ W.radius/2 := hrH.trans (by linarith only [W.radius_pos])
  have hrW : r < W.radius := hrK.trans_lt (half_lt_self W.radius_pos)
  have hC : 0 < C := add_pos (add_pos hH hI) hM
  have hCH : H ≤ C := by dsimp only [C]; linarith only [hI,hM]
  have hCI : I ≤ C := by dsimp only [C]; linarith only [hH,hM]
  have hCM : M ≤ C := by dsimp only [C]; linarith only [hH,hI]
  refine ⟨⟨r,C,hr,hrW,hC,?_,?_,?_,K,hK,?_⟩⟩
  · intro c
    unfold TrineNativeFrameOperatorsAt
    intro node ε hε hε₁
    dsimp only
    intro z hz v hv
    obtain ⟨hMap,hDv,hGram,hH',hV,hR,hD,hS⟩ :=
      hOps c node ε hε hε₁ z hz v (hv.trans hrH)
    exact ⟨hMap,hDv,hGram,hH'.trans hCH,hV.trans hCH,hR.trans hCH,hD,hS.trans hCH⟩
  · intro c
    unfold TrinePhysicalFibreDifferenceBound
    intro node ε hε
    dsimp only
    intro z hz v hv w hw
    have hsub : ball (0:Fibre) r ⊆ ball (0:Fibre) ρ :=
      ball_subset_ball (min_le_left ρ (W.radius/4))
    obtain ⟨hFor,hBack⟩ := hInv c node ε hε z hz v (hsub hv) w (hsub hw)
    exact ⟨hFor.trans (mul_le_mul_of_nonneg_right hCI (norm_nonneg _)),
      hBack.trans (mul_le_mul_of_nonneg_right hCI (norm_nonneg _))⟩
  · intro c
    unfold TrineMeasuredTameFrameBoundAt
    intro node ε hε
    dsimp only
    intro d hd z hz v
    obtain ⟨hFor,hBack⟩ := hFrame c node ε hε d hd z hz v
    exact ⟨hFor.trans (mul_le_mul_of_nonneg_right hCM (Real.sqrt_nonneg _)),
      hBack.trans (mul_le_mul_of_nonneg_right hCM (norm_nonneg _))⟩
  · unfold TrineTaggedNativeSupportAt
    intro c node ε hε hε₁
    dsimp only
    obtain ⟨hMap,hDom⟩ := hSupport c node ε hε hε₁
    exact ⟨fun u hu ↦ hMap ⟨hu.1,closedBall_subset_closedBall hrK hu.2⟩,hDom⟩

end JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_trine_uniform_frame_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_trine_uniform_frame_packet
