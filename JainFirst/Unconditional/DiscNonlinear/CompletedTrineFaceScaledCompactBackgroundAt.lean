module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWDomains
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceSameTransportScaledNativeFeaturesBound
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceMeasuredScaledFiniteEquation
public import Mathlib.Topology.Compactness.Compact

/-! The actual conformal coefficient backgrounds of the retained local-S
rows stay in a compact finite feature class, with full physical Gram
domain on the same original W fibre ball. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

open Floer Floer.V4 NativeDiscFacePreglue OrdinaryStage NativeInterface.V2
open _root_.JainFirst.Pairwise.TrineAmbient TrineFace JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => TrineArcFibre
local notation "Z" => TrineSpatialFeatures
local notation "SFeature" => (ℝ × TrineSpatialJetFeatures)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Carrier" => RetainedOriginalTrineDiscCarrier F aL

variable (W : RetainedJointOriginalDiscW P δ)

/-- A compact background for one actual original face tag, before every
node and scale of that very same selected T. -/
theorem exists_actual_trine_scaled_compact_background_at
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains)
    (c : Carrier) : ∃ K : Set SFeature, IsCompact K ∧
      ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        let f := preglue c.2.2 node hε
        let T := (W.trineFrames c.1 c.2.1 c.2.2).transport node ε hε
        MapsTo (scaled_trine_native_feature T c.2.1 node ε) Floer.closedStrip K ∧
        K ×ˢ ball (0 : Fibre) W.radius ⊆ scaledTrineFaceFeatureDomain f := by
  obtain ⟨K,U,hK,hU,hKU,hDom⟩ := hW.2 c.1
  let b : TrineFace.Fibre F aL c.1 c.2.1 (trineNativeBoundaryMaslov c.2.1) := c.2.2
  let T := W.trineFrames c.1 c.2.1 c.2.2
  obtain ⟨C,_,hJ⟩ := exists_same_transport_trine_scaled_native_features_bound
    hεL hπ b T.fixedLift T.fixedLift_smooth
  let : ProperSpace Z := FiniteDimensional.proper ℝ Z
  let B : Set Z := closedBall 0 C
  have hB : IsCompact B := isCompact_closedBall _ _
  let K' : Set SFeature := Icc (0:ℝ) 1 ×ˢ (K ×ˢ (B ×ˢ B))
  have hK' : IsCompact K' := isCompact_Icc.prod (hK.prod (hB.prod hB))
  refine ⟨K',hK',?_⟩
  intro node ε hε hε1
  let f := preglue b node hε
  let T₀ := T.transport node ε hε
  obtain ⟨hRange,hDom'⟩ := hDom c.2.1 c.2.2 node ε hε
  refine ⟨?_,?_⟩
  · intro z hz
    let a := faceSourceFactor c.2.1 node ε z
    let D := fderivWithin ℝ (trineSpatialResidualFeatureMap f T₀) Floer.closedStrip z
    have ha : a ∈ Icc (0:ℝ) 1 :=
      ⟨(faceSourceFactor_pos c.2.1 node hε z).le,(faceSourceFactor_bounds c.2.1 node hε z).2⟩
    have hBound : a * ‖D‖ ≤ C := hJ node hε hε1 T₀ (T.matrix_readback node ε hε) z hz
    have hSlot (w : Point) (hw : ‖w‖ = 1) : a • D w ∈ B := by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg ha.1]
      exact (mul_le_mul_of_nonneg_left (D.le_opNorm w) ha.1).trans (by rwa [hw,mul_one])
    have hRaw : trineSpatialResidualFeatureMap f T₀ z ∈ K :=
      hRange (mem_range_self (stripParameter z.1,chordParameter z.2))
    exact ⟨ha,hRaw,hSlot (1,0) (by norm_num [Prod.norm_def]),
      hSlot (0,1) (by norm_num [Prod.norm_def])⟩
  · intro p hp
    change (p.1.2.1,p.2) ∈ trineSpatialResidualDomain f
    exact hDom' ⟨hKU hp.1.2.1,hp.2⟩

end JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_trine_scaled_compact_background_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_trine_scaled_compact_background_at
