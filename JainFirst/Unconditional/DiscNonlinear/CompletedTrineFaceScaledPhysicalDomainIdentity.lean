module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceScaledCoefficients
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceUniformFibreCore

/-! The true finite local-S scaled Gram domain belongs to the original
fixed physical midpoint, not a new choice of strip or transport. -/

@[expose] public noncomputable section

open Function Set TauCeti

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "Sq" => (ChordInterval × ChordInterval)
local notation "o" => (stripTransportMidpoint,stripTransportMidpoint)

theorem scaledTrineFaceFeatureDomain_eq_of_midpoint
    (f g : C(Sq,TrineProduct)) (h : f o = g o) :
    scaledTrineFaceFeatureDomain f = scaledTrineFaceFeatureDomain g := by
  have hA : trineSpatialResidualAmbient f = trineSpatialResidualAmbient g := by
    funext p
    unfold trineSpatialResidualAmbient
    rw [trineSpatialAmbientFeature_eq_of_midpoint f g h]
  unfold scaledTrineFaceFeatureDomain trineSpatialResidualDomain
  rw [hA]

/-- info: 'JainFirst.Pairwise.TrineAmbient.scaledTrineFaceFeatureDomain_eq_of_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scaledTrineFaceFeatureDomain_eq_of_midpoint

end JainFirst.Pairwise.TrineAmbient
