module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryUniformNativeOperators
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryScaledConnection
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryUniformTargetFrame
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryUniformInverse

/-! The ordinary geometry of the one previously selected W. The
same subordinate fibre radius serves the nonlinear tube and its
inverse, the actual closed-strip connection, and compact feature
control. The datum-frame comparison is for its own measured Q. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Tag" => RetainedOrdinaryDiscTag P
local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "ι" => sphereProductInclusion D
local notation "Iₛ" => sphereProductModel D
local notation "Ω" => sphereProductForm D
local notation "Input" => NativeDiscScaledSpatialInput E
local notation "Carrier" => (Σ _ : Tag, Input)

local notation "CarrierTopo" =>
  (@instTopologicalSpaceSigma Tag (fun _ : Tag ↦ Input)
    (fun _ : Tag ↦ inferInstanceAs (TopologicalSpace Input)))

/-- Actual native tube operators and exact embedded derivative formulas
on a single geometric ball, including both physical boundary lines. -/
def OrdinaryNativeFrameOperatorsAt (W : RetainedJointOriginalDiscW P δ) (r C : ℝ) : Prop :=
  ∀ (j : Tag) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
    let A := retainedNativeDiscAxes G φ axes εL j.1
    let m := ordinaryDiscFaceCore j.2.2.2 node hε
    let T := ((W.ordinary j.1).frames j.2).transport node ε hε
    let Q := ((W.ordinary j.1).rows j.2 node ε hε).val
    let χ := mixedStageCompatibleCoreSpatialFeatureMap G A m T
    ∀ z ∈ Floer.closedStrip, ∀ v : Fibre, ‖v‖ ≤ r →
      let x := (χ z,v)
      let f := fun k : Fibre ↦ ι (Q.tube.tube (z,k))
      let g := fun y : Point ↦ ι (Q.tube.tube (y,v))
      let H := mixedStageCompatibleCoreSpatialHorizontal G φ A m x
      let Dv := fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ A m) x
      let R := mixedStageCompatibleCoreSpatialRead G φ A m x
      let a := faceSourceFactor j.2.2.1 node ε z
      f = (fun k ↦ mixedStageCompatibleCoreSpatialAmbient G φ A m (χ z,k)) ∧
      fderiv ℝ f v = Dv ∧ (∀ k, R (fderiv ℝ f v k) = k) ∧
      ‖H‖ ≤ C ∧ ‖Dv‖ ≤ C ∧ ‖R‖ ≤ C ∧
      fderivWithin ℝ g Floer.closedStrip z = H.comp (fderivWithin ℝ χ Floer.closedStrip z) ∧
      ‖a • fderivWithin ℝ g Floer.closedStrip z‖ ≤ C

/-- Quantitative inverse of the actual nonlinear fibre map on its own
image, expressed by both directions of its ambient difference bound. -/
def OrdinaryPhysicalFibreInverseAt (W : RetainedJointOriginalDiscW P δ) (r C : ℝ) : Prop :=
  ∀ (j : Tag) (node ε : ℝ) (hε : 0 < ε),
    let Q := ((W.ordinary j.1).rows j.2 node ε hε).val
    ∀ z ∈ Floer.closedStrip, ∀ v ∈ ball (0 : Fibre) r, ∀ w ∈ ball (0 : Fibre) r,
      ‖ι (Q.tube.tube (z,w)) - ι (Q.tube.tube (z,v))‖ ≤ C * ‖w-v‖ ∧
      ‖w-v‖ ≤ C * ‖ι (Q.tube.tube (z,w)) - ι (Q.tube.tube (z,v))‖

/-- The two pointwise directions between the selected W's literal
target frame and the native datum metric. -/
def OrdinaryMeasuredDatumFrameAt (W : RetainedJointOriginalDiscW P δ) (C : ℝ) : Prop :=
  ∀ (j : Tag) (node ε : ℝ) (hε : 0 < ε),
    let Q := W.ordinaryMeasured j.1 j.2 node ε hε
    ∀ b ∈ Q.region, ∀ z ∈ Floer.closedStrip,
      ∀ v : TangentSpace Iₛ (stripMap (Q.map b) z),
        let x := stripMap (Q.map b) z
        let n := Real.sqrt ((Ω).eval₂ x v
          ((P.data j.1).complexStructure.tangentEndomorphism (z.2,x) v))
        ‖Q.frame b z v‖ ≤ C * n ∧ n ≤ C * ‖Q.frame b z v‖

/-- A compact tagged feature range also records each actual face's
true Gram domain; no identification of unrelated tag fibres is made. -/
def OrdinaryTaggedNativeSupportAt (W : RetainedJointOriginalDiscW P δ)
    (r : ℝ) (K : Set Carrier) : Prop :=
  ∀ (j : Tag) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
    let A := retainedNativeDiscAxes G φ axes εL j.1
    let m := ordinaryDiscFaceCore j.2.2.2 node hε
    let T := ((W.ordinary j.1).frames j.2).transport node ε hε
    (Sigma.mk j) ⁻¹' K ⊆ nativeDiscScaledSpatialPrimary (E := E) ⁻¹'
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ A m ∧
    ∀ z ∈ Floer.closedStrip, ∀ v : Fibre, ‖v‖ ≤ r →
      let q : RoundGraphSpatialJetFeatures E := mixedStageCompatibleCoreSpatialJetAt G A m T z
      let a := faceSourceFactor j.2.2.1 node ε z
      Sigma.mk j (((q.1,(a • q.2.1,a • q.2.2)),a),v) ∈ K

/-- Common physical ordinary frame geometry in the one retained W. -/
structure RetainedOrdinaryUniformFramePacket (W : RetainedJointOriginalDiscW P δ) where
  radius : ℝ
  bound : ℝ
  radius_pos : 0 < radius
  radius_lt : radius < W.radius
  bound_pos : 0 < bound
  nativeOperators : OrdinaryNativeFrameOperatorsAt W radius bound
  nonlinearInverse : OrdinaryPhysicalFibreInverseAt W radius bound
  targetDatumFrame : OrdinaryMeasuredDatumFrameAt W bound
  support : Set Carrier
  support_compact : @IsCompact Carrier CarrierTopo support
  support_readback : OrdinaryTaggedNativeSupportAt W radius support

/-- All four ordinary geometric controls share one fibre radius and a
single constant. The positive radius is subordinate to the original
selected W, which is not reconstructed or renormed. -/
theorem RetainedJointOriginalDiscW.exists_ordinary_uniform_frame_packet
    (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ) :
    Nonempty (RetainedOrdinaryUniformFramePacket W) := by
  obtain ⟨rH,CH,hrH,_,hCH,hOps⟩ := W.exists_ordinary_uniform_native_tube_operators hw
  obtain ⟨rD,CD,hrD,_,hCD,hConn⟩ := W.exists_ordinary_scaled_held_fibre_connection hw
  obtain ⟨rK,K,hrK,_,hComp,hSupport⟩ := W.exists_ordinary_scaled_compact_support hw
  obtain ⟨CF,hCF,hFrame⟩ := W.exists_ordinary_measuredFrame_tame_comparison
  let cap := min rK (min rH rD)
  have hcap : 0 < cap := lt_min hrK (lt_min hrH hrD)
  obtain ⟨r,hr,hrW,hrCap,CI,hCI,hInv⟩ := W.exists_ordinary_fixed_tube_biLipschitz_below hw hcap
  have hHK : r ≤ min rH rD := hrCap.le.trans (min_le_right _ _)
  have hrH' : r ≤ rH := hHK.trans (min_le_left _ _)
  have hrD' : r ≤ rD := hHK.trans (min_le_right _ _)
  have hrK' : r ≤ rK := hrCap.le.trans (min_le_left _ _)
  let C := CH + CD + CI + CF
  have hC : 0 < C := add_pos (add_pos (add_pos hCH hCD) hCI) hCF
  have hLeH : CH ≤ C := by dsimp [C]; linarith only [hCD,hCI,hCF]
  have hLeD : CD ≤ C := by dsimp [C]; linarith only [hCH,hCI,hCF]
  have hLeI : CI ≤ C := by dsimp [C]; linarith only [hCH,hCD,hCF]
  have hLeF : CF ≤ C := by dsimp [C]; linarith only [hCH,hCD,hCI]
  have hFin (s : Finset E) : Finite (RetainedOrdinaryDiscCarrier P s) :=
    finite_retainedOrdinaryDiscCarrier P s
  have : Finite Tag := by unfold RetainedOrdinaryDiscTag; infer_instance
  let K' : Set Carrier := (univ : Set Tag).sigma K
  have hK' : @IsCompact Carrier CarrierTopo K' :=
    @Set.isCompact_sigma Tag (fun _ : Tag ↦ Input)
      (fun _ : Tag ↦ inferInstanceAs (TopologicalSpace Input)) (univ : Set Tag) K
      Set.finite_univ (fun j _ ↦ hComp j)
  refine ⟨⟨r,C,hr,hrW,hC,?_,?_,?_,K',hK',?_⟩⟩
  · unfold OrdinaryNativeFrameOperatorsAt
    intro j node ε hε hε₁
    dsimp only
    intro z hz v hv
    obtain ⟨hMap,hVert,hGram,hH,hV,hR⟩ := hOps j node ε hε hε₁ z hz v (hv.trans hrH')
    obtain ⟨hD,hBd⟩ := hConn j node ε hε hε₁ z hz v (hv.trans hrD')
    exact ⟨hMap,hVert,hGram,hH.trans hLeH,hV.trans hLeH,hR.trans hLeH,hD,hBd.trans hLeD⟩
  · unfold OrdinaryPhysicalFibreInverseAt
    intro j node ε hε
    dsimp only
    intro z hz v hv w hw'
    obtain ⟨hF,hR⟩ := hInv j.1 j.2 node ε hε z hz v hv w hw'
    exact ⟨hF.trans (mul_le_mul_of_nonneg_right hLeI (norm_nonneg _)),
      hR.trans (mul_le_mul_of_nonneg_right hLeI (norm_nonneg _))⟩
  · unfold OrdinaryMeasuredDatumFrameAt
    intro j node ε hε
    dsimp only
    intro b hb z hz v
    obtain ⟨hF,hR⟩ := hFrame j.1 j.2 node ε hε b hb z hz v
    exact ⟨hF.trans (mul_le_mul_of_nonneg_right hLeF (Real.sqrt_nonneg _)),
      hR.trans (mul_le_mul_of_nonneg_right hLeF (norm_nonneg _))⟩
  · unfold OrdinaryTaggedNativeSupportAt
    intro j node ε hε hε₁
    obtain ⟨hDomain,hUsed⟩ := hSupport j node ε hε hε₁
    refine ⟨?_,?_⟩
    · intro q hq
      have hh : (⟨j,q⟩ : Carrier) ∈ (univ : Set Tag).sigma K := hq
      exact hDomain (Set.mem_sigma_iff.1 hh).2
    · intro z hz v hv
      exact Set.mk_mem_sigma (mem_univ j) (hUsed z hz v (hv.trans hrK'))

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_ordinary_uniform_frame_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointOriginalDiscW.exists_ordinary_uniform_frame_packet

end JainFirst.Unconditional.DiscNonlinear
