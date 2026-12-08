module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscOrdinaryStageRows
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredEquation
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscTrineActualTransport

/-! The one W of the original paper, with one actual radius across the
entire fixed selected ordinary member and the very same local-S datum.
Every measured row is a projection of its existing native chart. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient NativeInterface.V2 NativeDiscFacePreglue
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) (δ : ℝ)

local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "SCh" => HamiltonianChord (F.data aL) globalTrine globalEquators
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The literal original local-S face carrier of the disc pregluing data. -/
abbrev RetainedOriginalTrineDiscCarrier {ε₀ : ℝ} (Ψ : TrineKleinHilbertHeightFamily ε₀)
    (b : HilbertParameters) :=
  Σ (x : HamiltonianChord (Ψ.data b) globalTrine globalEquators) (side : Bool),
    RetainedOriginalTrineFaceFibre Ψ b x side

/-- One fixed actual choice for every original native face. Both parts keep
their specified physical lifts, complete original carriers, and full
boundary/centre/ends of the same native equations through their rows. -/
structure RetainedJointOriginalDiscW where
  radius : ℝ
  radius_pos : 0 < radius
  ordinary : ∀ s : Finset E, RetainedOrdinaryStageFaceRows P s δ
  ordinary_radius : ∀ s, (ordinary s).radius = radius
  trine_carrier_finite : Finite (RetainedOriginalTrineDiscCarrier F aL)
  trineFrameBound : SCh → ℝ
  trineFrameBound_pos : ∀ x : SCh, 0 < trineFrameBound x
  trineFrames : ∀ (x : SCh) (side : Bool)
    (b : RetainedOriginalTrineFaceFibre F aL x side), RetainedTrineDiscActualTransport b
  trine : ∀ (x : SCh) (side : Bool)
    (b : RetainedOriginalTrineFaceFibre F aL x side) (node ε : ℝ) (hε : 0 < ε),
    {Q : RetainedNativeDiscSection (F.data aL) x (trineArcBrane false) (trineArcBrane true)
      (TrineFace.preglue b node hε) δ //
      Q.chart.planes = trineSpatialPlanes (TrineFace.preglue b node hε)
        ((trineFrames x side b).transport node ε hε)
        (TrineFace.preglue_edges
          (show TrineFace.Fibre F aL x side (trineNativeBoundaryMaslov side) from b) node hε) ∧
      Q.tube.radius = radius ∧
      Q.tube.compactTube = trineSpatialCompactTube (TrineFace.preglue b node hε)
        ((trineFrames x side b).transport node ε hε) ∧
      ∃ S : SpatialStripTube I₃ (M := TrineProduct) δ
        (trineSpatialPlanes (TrineFace.preglue b node hε)
          ((trineFrames x side b).transport node ε hε)
          (TrineFace.preglue_edges
            (show TrineFace.Fibre F aL x side (trineNativeBoundaryMaslov side) from b) node hε)),
      HEq Q.tube S ∧ ∀ v ∈ S.region, ∀ q ∈ Floer.closedStrip,
        ∀ u : TangentSpace I₃ (stripMap (S.map v) q),
          ‖S.frame v q u‖ ≤ trineFrameBound x * ‖tangentSpaceCastModel I₃ (stripMap (S.map v) q) u‖ ∧
          ‖tangentSpaceCastModel I₃ (stripMap (S.map v) q) u‖ ≤ trineFrameBound x * ‖S.frame v q u‖}

namespace RetainedJointOriginalDiscW

variable {P δ} (W : RetainedJointOriginalDiscW P δ)

/-- The measured ordinary row is the actual same W at coordinate (s,f). -/
def ordinaryMeasured (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)
    (node ε : ℝ) (hε : 0 < ε) :
    ConformalRetainedDiscSection (P.data s) c.1 B₀ (nativeStageBrane s)
      (ordinaryPreglue c.2.2 node hε) δ c.2.1 node ε :=
  ((W.ordinary s).rows c node ε hε).val.withConformalMeasure c.2.1 node hε

/-- The measured trine row is the literal native Q at the retained local-S,
not a reconstructed section in a different metric or frame. -/
def trineMeasured (x : SCh) (side : Bool)
    (b : RetainedOriginalTrineFaceFibre F aL x side)
    (node ε : ℝ) (hε : 0 < ε) :
    ConformalRetainedDiscSection (F.data aL) x (trineArcBrane false) (trineArcBrane true)
      (TrineFace.preglue b node hε) δ side node ε :=
  (W.trine x side b node ε hε).val.withConformalMeasure side node hε

theorem ordinaryMeasured_original_radius (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)
    (node ε : ℝ) (hε : 0 < ε) :
    (W.ordinaryMeasured s c node ε hε).native.tube.radius = W.radius :=
  ((W.ordinary s).rows c node ε hε).property.1.trans (W.ordinary_radius s)

theorem trineMeasured_original_radius (x : SCh) (side : Bool)
    (b : RetainedOriginalTrineFaceFibre F aL x side)
    (node ε : ℝ) (hε : 0 < ε) :
    (W.trineMeasured x side b node ε hε).native.tube.radius = W.radius :=
  (W.trine x side b node ε hε).property.2.1

end RetainedJointOriginalDiscW

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.trineMeasured_original_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointOriginalDiscW.trineMeasured_original_radius

end JainFirst.Unconditional.DiscNonlinear
