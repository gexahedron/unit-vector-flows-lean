module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWDomains
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceActualScaledFibres

/-! One actual coefficient constant for every local-S row of the same
joint native W, using the exact W-domain companion. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

open Floer Floer.V4 NativeDiscFacePreglue OrdinaryStage NativeInterface.V2
open _root_.JainFirst.Pairwise.TrineAmbient TrineFace JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)
local notation "E₃" => TrineArcFibre
local notation "Z" => TrineSpatialFeatures

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "SCh" => HamiltonianChord (F.data aL) globalTrine globalEquators
local notation "Carrier" => RetainedOriginalTrineDiscCarrier F aL

variable (W : RetainedJointOriginalDiscW P δ)

/-- Uniform finite coefficient bound on the actual local-S part of the
same W. Each fixed P and T is read from W itself. -/
theorem exists_actual_trine_scaled_fibre_lipschitz
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains) :
    ∃ L ≥ (0:ℝ), ∀ (x : SCh) (side : Bool) (b : RetainedOriginalTrineFaceFibre F aL x side)
      (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
      ∀ z ∈ Floer.closedStrip, ∀ u v : E₃, u ∈ ball 0 (W.radius/2) → v ∈ ball 0 (W.radius/2) →
        let f := preglue b node hε
        let β := scaled_trine_native_feature ((W.trineFrames x side b).transport node ε hε) side node ε z
        ‖scaledTrineFacePrincipal f (F.data aL) (β,u) -
           scaledTrineFacePrincipal f (F.data aL) (β,v)‖ ≤ L*‖u-v‖ ∧
        ‖fiberHadamardFactor (scaledTrineFaceZeroth f (F.data aL)) (β,u) -
           fiberHadamardFactor (scaledTrineFaceZeroth f (F.data aL)) (β,v)‖ ≤ L*‖u-v‖ := by
  classical
  let Pred (c : Carrier) (L : ℝ) : Prop :=
    ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
      ∀ z ∈ Floer.closedStrip, ∀ u v : E₃, u ∈ ball 0 (W.radius/2) → v ∈ ball 0 (W.radius/2) →
        let f := preglue c.2.2 node hε
        let β := scaled_trine_native_feature ((W.trineFrames c.1 c.2.1 c.2.2).transport node ε hε)
          c.2.1 node ε z
        ‖scaledTrineFacePrincipal f (F.data aL) (β,u) -
           scaledTrineFacePrincipal f (F.data aL) (β,v)‖ ≤ L*‖u-v‖ ∧
        ‖fiberHadamardFactor (scaledTrineFaceZeroth f (F.data aL)) (β,u) -
           fiberHadamardFactor (scaledTrineFaceZeroth f (F.data aL)) (β,v)‖ ≤ L*‖u-v‖
  have h (c : Carrier) : ∃ L ≥ (0:ℝ), Pred c L := by
    obtain ⟨K,U,hK,hU,hKU,hDom⟩ := hW.2 c.1
    let b : TrineFace.Fibre F aL c.1 c.2.1 (trineNativeBoundaryMaslov c.2.1) := c.2.2
    have hOne : 0 < (1:ℝ) := zero_lt_one
    let f₀ := preglue b 0 hOne
    have h₀ := preglue_spatial_midpoint_eq_original_chord hεL hπ b 0 hOne
    let T := W.trineFrames c.1 c.2.1 c.2.2
    obtain ⟨L,hL,hLip⟩ := exists_same_transport_trine_uniform_scaled_fibre_lipschitz
      hεL hπ b T.fixedLift T.fixedLift_smooth f₀ h₀ hK hU hKU W.radius_pos
      (hDom c.2.1 c.2.2 0 1 hOne).2
    refine ⟨L,hL,?_⟩
    intro node ε hε hε1
    exact hLip node hε hε1 (T.transport node ε hε) (T.matrix_readback node ε hε)
      (hDom c.2.1 c.2.2 node ε hε).1
  let : Finite Carrier := W.trine_carrier_finite
  let : Fintype Carrier := Fintype.ofFinite Carrier
  choose l hl hLip using h
  let L := ∑ c, l c
  have hL : 0 ≤ L := Finset.sum_nonneg (fun c _ ↦ hl c)
  refine ⟨L,hL,?_⟩
  intro x side b node ε hε hε1 z hz u v hu hv
  let c : Carrier := ⟨x,side,b⟩
  have hcl : l c ≤ L := Finset.single_le_sum (fun j _ ↦ hl j) (Finset.mem_univ c)
  have hs := hLip c node ε hε hε1 z hz u v hu hv
  exact ⟨hs.1.trans (mul_le_mul_of_nonneg_right hcl (norm_nonneg _)),
    hs.2.trans (mul_le_mul_of_nonneg_right hcl (norm_nonneg _))⟩

end JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_trine_scaled_fibre_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_trine_scaled_fibre_lipschitz
