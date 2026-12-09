module

public import JainFirst.Pairwise.TrineSpatialResidualDomain
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceUniformFibreCore
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscCompactFibreBiLipschitz
import all JainFirst.Pairwise.TrineSpatialResidualDomain

/-! Uniform differences for the exact finite local-S ambient fibre,
with the fixed midpoint of the original marked representative held
unchanged. This is the input to the literal native W tube. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Fibre" => TrineArcFibre
local notation "Z" => TrineSpatialFeatures
local notation "m" => (stripTransportMidpoint,stripTransportMidpoint)

theorem exists_trineSpatial_ambient_fibre_difference_of_midpoint
    (f₀ : C(Square,TrineProduct))
    {K U : Set Z} {r : ℝ} (hK : IsCompact K) (hKU : K ⊆ U)
    (hr : 0 < r) (hDom : U ×ˢ ball (0 : Fibre) r ⊆ trineSpatialResidualDomain f₀) :
    ∃ ρ > (0:ℝ), ∃ C > (0:ℝ), ∀ (f : C(Square,TrineProduct)), f m = f₀ m →
      ∀ q ∈ K, ∀ v ∈ ball (0 : Fibre) ρ, ∀ w ∈ ball (0 : Fibre) ρ,
        ‖trineSpatialResidualAmbient f (q,w) - trineSpatialResidualAmbient f (q,v)‖ ≤ C*‖w-v‖ ∧
        ‖w-v‖ ≤ C*‖trineSpatialResidualAmbient f (q,w) - trineSpatialResidualAmbient f (q,v)‖ := by
  have hI (q : Z) (hq : q ∈ K) :
      Injective (fiberDerivative (trineSpatialResidualAmbient f₀) (q,(0 : Fibre))) :=
    (hDom ⟨hKU hq,mem_ball_self hr⟩).1
  obtain ⟨ρ,hρ,C,hC,hF⟩ :=
    JainFirst.Unconditional.DiscNonlinear.exists_compact_fiber_ambient_biLipschitz
      (trineSpatialResidualAmbient f₀) hK (contDiff_trineSpatialResidualAmbient f₀) hI
  refine ⟨ρ,hρ,C,hC,?_⟩
  intro f hf q hq v hv w hw
  have hA : trineSpatialResidualAmbient f = trineSpatialResidualAmbient f₀ := by
    funext p
    unfold trineSpatialResidualAmbient
    rw [trineSpatialAmbientFeature_eq_of_midpoint f f₀ hf]
  rw [hA]
  exact hF q hq v hv w hw

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatial_ambient_fibre_difference_of_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatial_ambient_fibre_difference_of_midpoint
