module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryPhysicalCoefficientWindow

/-! The exact fixed ordinary physical coefficient domain contains the zero section on each original positive-scale row. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti WithLp
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (j : RetainedOrdinaryDiscTag P) (node : ℝ)

local notation "D" => Dart E
local notation "Point" => ℝ × ℝ
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "b" => j.2.2.2
local notation "side" => j.2.2.1
local notation "o" => (stripTransportMidpoint,stripTransportMidpoint)
local notation "Aₓ" => retainedNativeDiscAxes G φ axes εL j.1
local notation "B" => ((W.ordinary j.1).frames j.2)
local notation "m₀" => ordinaryDiscFaceCore b 0 (one_pos : (0:ℝ)<1)

/-- Here only zero fibre values are used. The true Γ inclusion is
read directly at every positive scale, without the small-scale
uniform compact-feature package or a new choice of W. -/
theorem ordinaryActualScaledBackground_zero_mem_fixedPhysicalDomain
    (hw : StageWeight G φ P δ) (hW : W.PhysicalDomains)
    {ε : ℝ} (hε : 0 < ε) (z : Point) :
    (ordinaryActualScaledBackground W j node ε hε z,(0 : Fibre)) ∈
      ordinaryFixedPhysicalDomain j := by
  let m := ordinaryDiscFaceCore b node hε
  let T := (B).transport node ε hε
  obtain ⟨U,_,hU⟩ := hW.1 j.1
  obtain ⟨hRange,hDom⟩ := hU j.2 node ε hε
  have hB : (mixedStageCompatibleCoreSpatialFeatureMap G Aₓ m T z,(0 : Fibre)) ∈
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₓ m := by
    exact hDom ⟨hRange (mem_range_self (stripParameter z.1,chordParameter z.2)),
      mem_ball_self W.radius_pos⟩
  have hH := retainedNativeDiscAxes_hamiltonian hw j.2.1
  have hm : (m₀).straightened Aₓ o = m.straightened Aₓ o :=
    (ordinaryDiscFace_straightened_transport_midpoint b hH 0 one_pos).trans
      (ordinaryDiscFace_straightened_transport_midpoint b hH node hε).symm
  change (mixedStageCompatibleCoreSpatialFeatureMap G Aₓ m T z,(0 : Fibre)) ∈
    mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₓ m₀
  rw [nativeDiscSpatialCoefficientDomain_eq_of_midpoint G φ Aₓ m₀ m hm]
  exact hB

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ordinaryActualScaledBackground_zero_mem_fixedPhysicalDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinaryActualScaledBackground_zero_mem_fixedPhysicalDomain


end JainFirst.Unconditional.DiscNonlinear
