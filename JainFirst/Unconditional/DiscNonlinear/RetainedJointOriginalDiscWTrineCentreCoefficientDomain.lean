module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWTrinePhysicalCoefficientReadback
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceScaledPhysicalDomainIdentity

/-! The zero displacement of the same retained local-S face lies in
the literal midpoint-fixed physical coefficient domain at every positive
scale. No compact feature enlargement or frame change is used. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (j : RetainedOriginalTrineDiscCarrier F aL) (node : ℝ)

local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => TrineArcFibre
local notation "b" => j.2.2
local notation "side" => j.2.1
local notation "o" => (stripTransportMidpoint,stripTransportMidpoint)

theorem trineActualScaledBackground_zero_mem_fixedPhysicalDomain
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains)
    {ε : ℝ} (hε : 0 < ε) (z : Point) :
    (trineActualScaledBackground W j node ε hε z,(0 : Fibre)) ∈
      trineFixedPhysicalDomain j := by
  let f := TrineFace.preglue b node hε
  let f₀ := TrineFace.preglue b 0 (one_pos : (0:ℝ)<1)
  let T := (W.trineFrames j.1 j.2.1 j.2.2).transport node ε hε
  obtain ⟨K,U,_,_,hKU,hDom⟩ := hW.2 j.1
  obtain ⟨hRange,hSub⟩ := hDom side b node ε hε
  have hNative : (trineSpatialResidualFeatureMap f T z,(0 : Fibre)) ∈
      trineSpatialResidualDomain f := by
    exact hSub ⟨hKU (hRange (mem_range_self (stripParameter z.1,chordParameter z.2))),
      mem_ball_self W.radius_pos⟩
  have hScaled : (trineActualScaledBackground W j node ε hε z,(0 : Fibre)) ∈
      scaledTrineFaceFeatureDomain f := hNative
  have hmid : f₀ o = f o :=
    (preglue_spatial_midpoint_eq_original_chord hεL hπ b 0 one_pos).trans
      (preglue_spatial_midpoint_eq_original_chord hεL hπ b node hε).symm
  change _ ∈ scaledTrineFaceFeatureDomain f₀
  rw [scaledTrineFaceFeatureDomain_eq_of_midpoint f₀ f hmid]
  exact hScaled

/-- info: 'JainFirst.Unconditional.DiscNonlinear.trineActualScaledBackground_zero_mem_fixedPhysicalDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trineActualScaledBackground_zero_mem_fixedPhysicalDomain

end JainFirst.Unconditional.DiscNonlinear
