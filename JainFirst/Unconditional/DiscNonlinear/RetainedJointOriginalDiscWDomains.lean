module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscOrdinaryStageDomain
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceSharedNativeRadius

/-! Retain the coefficient-domain witnesses needed by subsequent estimates
for the very same W; these facts concern geometry, not uniform
boundedness of the full rescaled derivatives or a right inverse. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "D" => Dart E
local notation "OD" => (ℝ × ((D → Fin 3 → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ)))
local notation "OF" => (D → EuclideanSpace ℝ (Fin 2))
local notation "SCh" => HamiltonianChord (F.data aL) globalTrine globalEquators

/-- All coefficient-domain constraints on the one actual chosen W,
with neighbourhoods fixed before the moving node and positive scale.
This is not a claim that derivative features are already uniformly bounded. -/
def RetainedJointOriginalDiscW.PhysicalDomains (W : RetainedJointOriginalDiscW P δ) : Prop :=
  (∀ s : Finset E, ∃ U : RetainedOrdinaryDiscCarrier P s → Set OD,
    (∀ c, IsOpen (U c)) ∧
    ∀ (c : RetainedOrdinaryDiscCarrier P s) (node ε : ℝ) (hε : 0 < ε),
      let f := ordinaryDiscFaceCore c.2.2 node hε
      let Aₛ := retainedNativeDiscAxes G φ axes εL s
      let T := ((W.ordinary s).frames c).transport node ε hε
      range (mixedStageCompatibleCoreSpatialFeatures G Aₛ f T) ⊆ U c ∧
      U c ×ˢ ball (0 : OF) W.radius ⊆ mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₛ f) ∧
  (∀ x : SCh, ∃ (K U : Set TrineSpatialFeatures),
    IsCompact K ∧ IsOpen U ∧ K ⊆ U ∧
    ∀ (side : Bool) (b : RetainedOriginalTrineFaceFibre F aL x side)
      (node ε : ℝ) (hε : 0 < ε),
      let f := TrineFace.preglue b node hε
      let T := (W.trineFrames x side b).transport node ε hε
      range (trineSpatialFeatures f T) ⊆ K ∧
      U ×ˢ ball (0 : TrineArcFibre) W.radius ⊆ trineSpatialResidualDomain f)

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.PhysicalDomains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointOriginalDiscW.PhysicalDomains

end JainFirst.Unconditional.DiscNonlinear
