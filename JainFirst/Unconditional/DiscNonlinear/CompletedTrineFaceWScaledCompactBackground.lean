module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceScaledCompactBackgroundAt
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceFiniteCoefficientWindow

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
local notation "SFeature" => (ℝ × TrineSpatialJetFeatures)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Carrier" => RetainedOriginalTrineDiscCarrier F aL
local notation "Input" => (SFeature × Fibre)
local notation "TagSpace" => (Σ _ : Carrier, Input)
local notation "TagTopo" => constantSigmaFeatureTopology Carrier Input

variable (W : RetainedJointOriginalDiscW P δ)

/-- One compact tagged feature set for the entire local-S part of W.
The label is the actual original finite face, so genuinely different
physical midpoint domains are not spuriously identified. -/
theorem exists_actual_trine_tagged_scaled_compact_background
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains) :
    ∃ K : Carrier → Set (SFeature × Fibre),
      @IsCompact TagSpace TagTopo ((univ : Set Carrier).sigma K) ∧
      ∀ (c : Carrier) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        let f := preglue c.2.2 node hε
        let T := (W.trineFrames c.1 c.2.1 c.2.2).transport node ε hε
        MapsTo (fun p : Point × Fibre ↦ (scaled_trine_native_feature T c.2.1 node ε p.1,p.2))
          (Floer.closedStrip ×ˢ closedBall (0:Fibre) (W.radius/2)) (K c) ∧
        K c ⊆ scaledTrineFaceFeatureDomain f := by
  classical
  let : Finite Carrier := W.trine_carrier_finite
  let : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre
  let K (c : Carrier) := Classical.choose (W.exists_actual_trine_scaled_compact_background_at hεL hπ hW c)
  let V₀ : Set Fibre := closedBall 0 (W.radius/2)
  let K' (c : Carrier) : Set Input := K c ×ˢ V₀
  have hV : IsCompact V₀ := isCompact_closedBall _ _
  have hK (c : Carrier) : IsCompact (K c) :=
    (Classical.choose_spec (W.exists_actual_trine_scaled_compact_background_at hεL hπ hW c)).1
  refine ⟨K',isCompact_constantSigma_feature_union (fun c ↦ (hK c).prod hV),?_⟩
  intro c node ε hε hε1
  obtain ⟨hm,hD⟩ :=
    (Classical.choose_spec (W.exists_actual_trine_scaled_compact_background_at hεL hπ hW c)).2
      node ε hε hε1
  exact ⟨fun p hp ↦ ⟨hm hp.1,hp.2⟩,fun p hp ↦
    hD ⟨hp.1,closedBall_subset_ball (half_lt_self W.radius_pos) hp.2⟩⟩

end JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_trine_tagged_scaled_compact_background' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_trine_tagged_scaled_compact_background
