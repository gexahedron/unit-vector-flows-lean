module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWDomains
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscFiniteMin
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceUniformFibreCore
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceLiteralTubeFibreDifference

/-! Uniform difference estimates for the true forward and inverse local-S
fibre coordinates in the ambient physical readout of the same selected W.
Only the radius of the estimated sub-ball is reduced, not the chosen tube. -/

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
set_option maxHeartbeats 2350000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Carrier" => RetainedOriginalTrineDiscCarrier F aL

variable (W : RetainedJointOriginalDiscW P δ)

/-- Two points in a physical fibre ball are compared by the original
ambient inclusion of their actual W tube values, in both directions. -/
def TrinePhysicalFibreDifferenceBound (c : Carrier) (ρ C : ℝ) : Prop :=
  ∀ (node ε : ℝ) (hε : 0 < ε),
    let Q := W.trineMeasured c.1 c.2.1 c.2.2 node ε hε
    ∀ z ∈ Floer.closedStrip, ∀ v ∈ ball (0 : Fibre) ρ, ∀ w ∈ ball (0 : Fibre) ρ,
      ‖trineSpatialInclusion (Q.native.tube.tube (z,w)) -
        trineSpatialInclusion (Q.native.tube.tube (z,v))‖ ≤ C*‖w-v‖ ∧
      ‖w-v‖ ≤ C*‖trineSpatialInclusion (Q.native.tube.tube (z,w)) -
        trineSpatialInclusion (Q.native.tube.tube (z,v))‖

theorem exists_actual_trine_uniform_physical_fibre_difference_bound
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains) :
    ∃ ρ > (0:ℝ), ρ ≤ W.radius/2 ∧ ∃ C > (0:ℝ),
      ∀ c : Carrier, W.TrinePhysicalFibreDifferenceBound c ρ C := by
  classical
  have h (c : Carrier) : ∃ ρ > (0:ℝ), ∃ C > (0:ℝ), W.TrinePhysicalFibreDifferenceBound c ρ C := by
    obtain ⟨K,U,hK,hU,hKU,hDom⟩ := hW.2 c.1
    let b : TrineFace.Fibre F aL c.1 c.2.1 (trineNativeBoundaryMaslov c.2.1) := c.2.2
    let T₀ := W.trineFrames c.1 c.2.1 c.2.2
    have h1 : (0:ℝ) < 1 := zero_lt_one
    let f₀ := preglue b 0 h1
    have hm₀ := preglue_spatial_midpoint_eq_original_chord hεL hπ b 0 h1
    obtain ⟨ρ,hρ,_,C,hC,hDiff⟩ := exists_trineSpatial_literal_tube_fibre_difference_of_midpoint
      f₀ hK hKU W.radius_pos (hDom c.2.1 c.2.2 0 1 h1).2
    refine ⟨ρ,hρ,C,hC,?_⟩
    unfold TrinePhysicalFibreDifferenceBound
    intro node ε hε
    dsimp only
    intro z hz v hv w hw
    let f := preglue b node hε
    let T := T₀.transport node ε hε
    let Q := W.trineMeasured c.1 c.2.1 c.2.2 node ε hε
    have hTube : Q.native.tube.compactTube = trineSpatialCompactTube f T :=
      (W.trine c.1 c.2.1 c.2.2 node ε hε).property.2.2.1
    obtain ⟨hRange,_⟩ := hDom c.2.1 c.2.2 node ε hε
    let q := trineSpatialResidualFeatureMap f T z
    have hq : q ∈ K := hRange (mem_range_self (stripParameter z.1,chordParameter z.2))
    have hm : f (stripTransportMidpoint,stripTransportMidpoint) =
        f₀ (stripTransportMidpoint,stripTransportMidpoint) :=
      (preglue_spatial_midpoint_eq_original_chord hεL hπ b node hε).trans hm₀.symm
    exact hDiff f hm T δ Q.native.tube hTube z hq v hv w hw
  let : Finite Carrier := W.trine_carrier_finite
  let : Fintype Carrier := Fintype.ofFinite Carrier
  choose ρ hρ C hC hDiff using h
  obtain ⟨ρ₀,hρ₀,hMin⟩ := exists_finite_retainedDisc_common_radius zero_lt_one ρ hρ
  let r := min ρ₀ (W.radius/2)
  let L := (∑ c, C c) + 1
  have hL : 0 < L := by
    dsimp only [L]
    linarith only [Finset.sum_nonneg (s := (Finset.univ : Finset Carrier)) (fun c _ ↦ (hC c).le)]
  refine ⟨r,lt_min hρ₀ (half_pos W.radius_pos),min_le_right _ _,L,hL,?_⟩
  intro c
  unfold TrinePhysicalFibreDifferenceBound
  intro node ε hε
  dsimp only
  intro z hz v hv w hw
  have hrc : r ≤ ρ c := (min_le_left _ _).trans (hMin c)
  have hCLe : C c ≤ L := (Finset.single_le_sum (fun j _ ↦ (hC j).le)
    (Finset.mem_univ c)).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨hF,hB⟩ := hDiff c node ε hε z hz v (ball_subset_ball hrc hv) w (ball_subset_ball hrc hw)
  exact ⟨hF.trans (mul_le_mul_of_nonneg_right hCLe (norm_nonneg _)),
    hB.trans (mul_le_mul_of_nonneg_right hCLe (norm_nonneg _))⟩

end JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_trine_uniform_physical_fibre_difference_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_trine_uniform_physical_fibre_difference_bound
