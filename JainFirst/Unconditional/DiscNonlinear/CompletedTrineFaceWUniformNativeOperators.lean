module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWDomains
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceLiteralAmbientOperators
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceUniformPhysicalTubeOperators
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceSameTransportScaledNativeFeaturesBound

/-! The genuine horizontal, vertical and Gram operators of the selected
W's local-S native tube, with the two exact derivative identities on the
whole physical closed strip and the original source scale. -/

@[expose] public noncomputable section

open Function Manifold Matrix MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

open Floer Floer.V4 NativeDiscFacePreglue OrdinaryStage NativeInterface.V2
open _root_.JainFirst.Pairwise.TrineAmbient TrineFace JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Fibre" => TrineArcFibre
local notation "Pt" => (ℝ × ℝ)
local notation "CS" => Floer.closedStrip

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Carrier" => RetainedOriginalTrineDiscCarrier F aL

variable (W : RetainedJointOriginalDiscW P δ)

/-- Exact local-S native operators and estimates; the bound is imposed
on the given subordinate physical fibre radius, not another chart. -/
def TrineNativeFrameOperatorsAt (c : Carrier) (r C : ℝ) : Prop :=
  ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
    let f := preglue c.2.2 node hε
    let T := (W.trineFrames c.1 c.2.1 c.2.2).transport node ε hε
    let Q := W.trineMeasured c.1 c.2.1 c.2.2 node ε hε
    let χ := trineSpatialResidualFeatureMap f T
    ∀ z ∈ CS, ∀ v : Fibre, ‖v‖ ≤ r →
      let x := (χ z,v)
      let j := fun u : Fibre ↦ trineSpatialInclusion (Q.native.tube.tube (z,u))
      let g := fun q : Pt ↦ trineSpatialInclusion (Q.native.tube.tube (q,v))
      let H := trineSpatialResidualHorizontal f x
      let Dv := fiberDerivative (trineSpatialResidualAmbient f) x
      let R := trineSpatialResidualRead f x
      let a := faceSourceFactor c.2.1 node ε z
      j = (fun u ↦ trineSpatialResidualAmbient f (χ z,u)) ∧
      fderiv ℝ j v = Dv ∧ (∀ u, R (fderiv ℝ j v u) = u) ∧
      ‖H‖ ≤ C ∧ ‖Dv‖ ≤ C ∧ ‖R‖ ≤ C ∧
      fderivWithin ℝ g CS z = H.comp (fderivWithin ℝ χ CS z) ∧
      ‖a • fderivWithin ℝ g CS z‖ ≤ C

theorem exists_actual_trine_uniform_native_operators_at
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains) (c : Carrier) :
    ∃ B ≥ (0:ℝ), W.TrineNativeFrameOperatorsAt c (W.radius/4) B := by
  obtain ⟨K,U,hK,hU,hKU,hDom⟩ := hW.2 c.1
  let b : TrineFace.Fibre F aL c.1 c.2.1 (trineNativeBoundaryMaslov c.2.1) := c.2.2
  let TL := W.trineFrames c.1 c.2.1 c.2.2
  have h1 : (0:ℝ) < 1 := zero_lt_one
  let f₀ := preglue b 0 h1
  obtain ⟨C,hC,hCoe⟩ := exists_trineSpatial_operator_bounds_of_midpoint
    f₀ hK hKU W.radius_pos (hDom c.2.1 c.2.2 0 1 h1).2
  obtain ⟨A,hA,hFeature⟩ := exists_same_transport_trine_scaled_native_features_bound
    hεL hπ b TL.fixedLift TL.fixedLift_smooth
  refine ⟨C+C*A,add_nonneg hC (mul_nonneg hC hA),?_⟩
  unfold TrineNativeFrameOperatorsAt
  intro node ε hε hε₁
  dsimp only
  intro z hz v hv
  let f := preglue b node hε
  let T := TL.transport node ε hε
  let Q := W.trineMeasured c.1 c.2.1 c.2.2 node ε hε
  let χ := trineSpatialResidualFeatureMap f T
  let a := faceSourceFactor c.2.1 node ε z
  let H := trineSpatialResidualHorizontal f (χ z,v)
  let L := fderivWithin ℝ χ CS z
  let g := fun q : Pt ↦ trineSpatialInclusion (Q.native.tube.tube (q,v))
  have hTube : Q.native.tube.compactTube = trineSpatialCompactTube f T :=
    (W.trine c.1 c.2.1 c.2.2 node ε hε).property.2.2.1
  have hm := (preglue_spatial_midpoint_eq_original_chord hεL hπ b node hε).trans
    (preglue_spatial_midpoint_eq_original_chord hεL hπ b 0 h1).symm
  obtain ⟨hRange,hDomain⟩ := hDom c.2.1 c.2.2 node ε hε
  have hχ : χ z ∈ K := hRange (mem_range_self (stripParameter z.1,chordParameter z.2))
  have hv₁ : v ∈ ball (0 : Fibre) (W.radius/2) := by
    apply mem_ball_zero_iff.2
    linarith only [hv,W.radius_pos]
  have hGram : (χ z,v) ∈ trineSpatialResidualDomain f :=
    hDomain ⟨hKU hχ,ball_subset_ball (half_le_self W.radius_pos.le) hv₁⟩
  obtain ⟨hRead,hVertical,hInv,hHorizontal⟩ :=
    trineSpatial_literal_ambient_operators f T Q.native.tube hTube
      (preglue_smooth b node hε) z hz v hGram
  obtain ⟨hH,hV,hR⟩ := hCoe f hm (χ z) hχ v hv₁
  have ha : 0 ≤ a := (faceSourceFactor_pos c.2.1 node hε z).le
  have hL : a * ‖L‖ ≤ A := hFeature node hε hε₁ T (TL.matrix_readback node ε hε) z hz
  have hLe : C ≤ C+C*A := le_add_of_nonneg_right (mul_nonneg hC hA)
  have hScaled : ‖a • fderivWithin ℝ g CS z‖ ≤ C*A := by
    change fderivWithin ℝ g CS z = H.comp L at hHorizontal
    rw [hHorizontal,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
    calc
      _ ≤ a*(‖H‖*‖L‖) :=
        mul_le_mul_of_nonneg_left (H.opNorm_comp_le L) ha
      _ = ‖H‖*(a*‖L‖) := by ring
      _ ≤ C*A := mul_le_mul hH hL (mul_nonneg ha (norm_nonneg _)) hC
  exact ⟨hRead,hVertical,hInv,hH.trans hLe,hV.trans hLe,hR.trans hLe,hHorizontal,
    hScaled.trans (le_add_of_nonneg_left hC)⟩

theorem exists_actual_trine_uniform_native_operators
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains) :
    ∃ B > (0:ℝ), ∀ c : Carrier, W.TrineNativeFrameOperatorsAt c (W.radius/4) B := by
  classical
  let : Finite Carrier := W.trine_carrier_finite
  let : Fintype Carrier := Fintype.ofFinite Carrier
  choose A hA hOps using W.exists_actual_trine_uniform_native_operators_at hεL hπ hW
  let B := (∑ c : Carrier, A c)+1
  have hSum : 0 ≤ (∑ c : Carrier, A c) := Finset.sum_nonneg (fun c _ ↦ hA c)
  refine ⟨B,add_pos_of_nonneg_of_pos hSum zero_lt_one,?_⟩
  intro c
  unfold TrineNativeFrameOperatorsAt
  intro node ε hε hε₁
  dsimp only
  intro z hz v hv
  obtain ⟨he,hv',hi,hH,hV,hR,hD,hS⟩ := hOps c node ε hε hε₁ z hz v hv
  have hLe : A c ≤ B := (Finset.single_le_sum (fun i _ ↦ hA i) (Finset.mem_univ c)).trans
    (le_add_of_nonneg_right zero_le_one)
  exact ⟨he,hv',hi,hH.trans hLe,hV.trans hLe,hR.trans hLe,hD,hS.trans hLe⟩

end JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_trine_uniform_native_operators_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_trine_uniform_native_operators_at

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_trine_uniform_native_operators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_trine_uniform_native_operators
