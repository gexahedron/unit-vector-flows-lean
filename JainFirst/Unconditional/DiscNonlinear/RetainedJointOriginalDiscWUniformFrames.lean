module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryUniformFramePacket
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWUniformPacket
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWFullCoefficientSupport
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceFiniteCoefficientBounds

/-! Uniform geometry and physical coefficient norms of the one original
retained ordinary and local-S family. The single tagged coefficient
window is retained exactly; the common smaller ball is a restriction
of estimates, not a new tube, source norm, or section. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "OTag" => RetainedOrdinaryDiscTag P
local notation "TTag" => RetainedOriginalTrineDiscCarrier F aL
local notation "OF" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "TF" => TrineArcFibre
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex

/-- All geometric estimates and true coefficient bounds on one
positive physical sub-ball in the very same W, with both original
branes and their weighted trace/frame realization. The field
`coefficients` is the one tagged compact subset with its actual
open Gram domains and full-region measured equation readbacks. -/
structure RetainedJointOriginalUniformFrames (W : RetainedJointOriginalDiscW P δ) where
  coefficients : RetainedJointFinitePhysicalCoefficientPacket W
  radius : ℝ
  bound : ℝ
  radius_pos : 0 < radius
  radius_lt_native : radius < W.radius
  radius_lt_coefficient : radius < coefficients.radius
  bound_pos : 0 < bound
  fullCoefficients : coefficients.FullInputSupportCertified radius
  ordinaryOperators : OrdinaryNativeFrameOperatorsAt W radius bound
  trineOperators : ∀ j : TTag, W.TrineNativeFrameOperatorsAt j radius bound
  ordinaryInverse : OrdinaryPhysicalFibreInverseAt W radius bound
  trineInverse : ∀ j : TTag, W.TrinePhysicalFibreDifferenceBound j radius bound
  ordinaryFrame : OrdinaryMeasuredDatumFrameAt W bound
  trineFrame : ∀ j : TTag, W.TrineMeasuredTameFrameBoundAt j bound
  ordinaryValueBound : ∀ j : OTag, ∀ p ∈ (coefficients.ordinary j).compactBackground ×ˢ
      closedBall (0:OF) radius,
    ‖p.1‖ ≤ bound ∧ ‖ordinaryFixedPhysicalPrincipal j p‖ ≤ bound ∧
      ‖ordinaryFixedPhysicalZeroth j p‖ ≤ bound
  trineValueBound : ∀ j : TTag, ∀ p ∈ (coefficients.localS j).compactBackground ×ˢ
      closedBall (0:TF) radius,
    ‖p.1‖ ≤ bound ∧ ‖trineFixedPhysicalPrincipal j p‖ ≤ bound ∧
      ‖trineFixedPhysicalZeroth j p‖ ≤ bound
  ordinaryRealized : ∀ (j : OTag) (node ε : ℝ) (hε : 0 < ε),
    let Q := W.ordinaryMeasured j.1 j.2 node ε hε
    Q.native.chart.SectionRealized (P.data j.1) j.2.1 j.2.1 B₀ (nativeStageBrane j.1)
  trineRealized : ∀ (j : TTag) (node ε : ℝ) (hε : 0 < ε),
    let Q := W.trineMeasured j.1 j.2.1 j.2.2 node ε hε
    Q.native.chart.SectionRealized (F.data aL) j.1 j.1 (trineArcBrane false) (trineArcBrane true)

/-- The paper's joint boundary-compatible uniform frame control for
the one registered W. No weighted right inverse of a PDE is asserted. -/
theorem RetainedJointOriginalDiscW.exists_joint_original_uniform_frames
    (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains) :
    Nonempty (RetainedJointOriginalUniformFrames W) := by
  classical
  obtain ⟨O⟩ := W.exists_ordinary_uniform_frame_packet hw
  obtain ⟨T⟩ := W.exists_trine_uniform_frame_packet hεL hπ hW
  obtain ⟨C⟩ := W.exists_joint_finite_physical_coefficient_packet hw hεL hπ hW
  let r := min (C.radius/2) (min O.radius T.radius)
  have hr : 0 < r := lt_min (half_pos C.radius_pos) (lt_min O.radius_pos T.radius_pos)
  have hrC : r < C.radius := (min_le_left _ _).trans_lt (half_lt_self C.radius_pos)
  have hrOT : r ≤ min O.radius T.radius := min_le_right _ _
  have hrO : r ≤ O.radius := hrOT.trans (min_le_left _ _)
  have hrT : r ≤ T.radius := hrOT.trans (min_le_right _ _)
  have hFin (s : Finset E) : Finite (RetainedOrdinaryDiscCarrier P s) :=
    finite_retainedOrdinaryDiscCarrier P s
  have : Finite OTag := by unfold RetainedOrdinaryDiscTag; infer_instance
  let : Fintype OTag := Fintype.ofFinite OTag
  let : Finite TTag := W.trine_carrier_finite
  let : Fintype TTag := Fintype.ofFinite TTag
  have hOrdRow (j : OTag) := (C.ordinary j).exists_uniform_value_bound hrC
  have hTrRow (j : TTag) := (C.localS j).exists_uniform_value_bound hrC
  choose BO hBO hOrd using hOrdRow
  choose BT hBT hTr using hTrRow
  let SO := ∑ j : OTag, BO j
  let ST := ∑ j : TTag, BT j
  have hSO : 0 ≤ SO := Finset.sum_nonneg (fun j _ ↦ hBO j)
  have hST : 0 ≤ ST := Finset.sum_nonneg (fun j _ ↦ hBT j)
  let B := O.bound + T.bound + SO + ST
  have hB : 0 < B := by dsimp only [B]; linarith only [O.bound_pos,T.bound_pos,hSO,hST]
  have hBO' : O.bound ≤ B := by dsimp only [B]; linarith only [T.bound_pos,hSO,hST]
  have hBT' : T.bound ≤ B := by dsimp only [B]; linarith only [O.bound_pos,hSO,hST]
  have hO (j : OTag) : BO j ≤ B := by
    have hj : BO j ≤ SO := Finset.single_le_sum (fun i _ ↦ hBO i) (Finset.mem_univ j)
    dsimp only [B]
    linarith only [hj,O.bound_pos,T.bound_pos,hST]
  have hT (j : TTag) : BT j ≤ B := by
    have hj : BT j ≤ ST := Finset.single_le_sum (fun i _ ↦ hBT i) (Finset.mem_univ j)
    dsimp only [B]
    linarith only [hj,O.bound_pos,T.bound_pos,hSO]
  refine ⟨⟨C,r,B,hr,hrO.trans_lt O.radius_lt,hrC,hB,C.fullInputSupport_certified hrC,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · unfold OrdinaryNativeFrameOperatorsAt
    intro j node ε hε hε₁
    dsimp only
    intro z hz v hv
    obtain ⟨hM,hV,hR,hH,hD,hG,hJ,hA⟩ := O.nativeOperators j node ε hε hε₁ z hz v (hv.trans hrO)
    exact ⟨hM,hV,hR,hH.trans hBO',hD.trans hBO',hG.trans hBO',hJ,hA.trans hBO'⟩
  · intro j
    unfold RetainedJointOriginalDiscW.TrineNativeFrameOperatorsAt
    intro node ε hε hε₁
    dsimp only
    intro z hz v hv
    obtain ⟨hM,hV,hR,hH,hD,hG,hJ,hA⟩ := T.nativeOperators j node ε hε hε₁ z hz v (hv.trans hrT)
    exact ⟨hM,hV,hR,hH.trans hBT',hD.trans hBT',hG.trans hBT',hJ,hA.trans hBT'⟩
  · unfold OrdinaryPhysicalFibreInverseAt
    intro j node ε hε
    dsimp only
    intro z hz v hv w hw'
    obtain ⟨h₁,h₂⟩ := O.nonlinearInverse j node ε hε z hz v (ball_subset_ball hrO hv) w
      (ball_subset_ball hrO hw')
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hBO' (norm_nonneg _)),
      h₂.trans (mul_le_mul_of_nonneg_right hBO' (norm_nonneg _))⟩
  · intro j
    unfold RetainedJointOriginalDiscW.TrinePhysicalFibreDifferenceBound
    intro node ε hε
    dsimp only
    intro z hz v hv w hw'
    obtain ⟨h₁,h₂⟩ := T.nonlinearInverse j node ε hε z hz v (ball_subset_ball hrT hv) w
      (ball_subset_ball hrT hw')
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hBT' (norm_nonneg _)),
      h₂.trans (mul_le_mul_of_nonneg_right hBT' (norm_nonneg _))⟩
  · unfold OrdinaryMeasuredDatumFrameAt
    intro j node ε hε
    dsimp only
    intro b hb z hz v
    obtain ⟨h₁,h₂⟩ := O.targetDatumFrame j node ε hε b hb z hz v
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hBO' (Real.sqrt_nonneg _)),
      h₂.trans (mul_le_mul_of_nonneg_right hBO' (norm_nonneg _))⟩
  · intro j
    unfold RetainedJointOriginalDiscW.TrineMeasuredTameFrameBoundAt
    intro node ε hε
    dsimp only
    intro b hb z hz v
    obtain ⟨h₁,h₂⟩ := T.targetDatumFrame j node ε hε b hb z hz v
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hBT' (Real.sqrt_nonneg _)),
      h₂.trans (mul_le_mul_of_nonneg_right hBT' (norm_nonneg _))⟩
  · intro j p hp
    obtain ⟨h₁,h₂,h₃⟩ := hOrd j p hp
    exact ⟨h₁.trans (hO j),h₂.trans (hO j),h₃.trans (hO j)⟩
  · intro j p hp
    obtain ⟨h₁,h₂,h₃⟩ := hTr j p hp
    exact ⟨h₁.trans (hT j),h₂.trans (hT j),h₃.trans (hT j)⟩
  · intro j node ε hε
    exact (W.ordinaryMeasured j.1 j.2 node ε hε).native.realized
  · intro j node ε hε
    exact (W.trineMeasured j.1 j.2.1 j.2.2 node ε hε).native.realized

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_joint_original_uniform_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointOriginalDiscW.exists_joint_original_uniform_frames

end JainFirst.Unconditional.DiscNonlinear
