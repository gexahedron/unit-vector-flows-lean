module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceAmbientFibreDifference
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceLiteralAmbientTube

/-! The original local-S fibre difference estimates on the actual
supplied tube, retaining its genuine physical inclusion and marked
midpoint. The estimated sub-ball is shrunk, not the chosen tube. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Z" => TrineSpatialFeatures
local notation "m" => (stripTransportMidpoint,stripTransportMidpoint)

theorem exists_trineSpatial_literal_tube_fibre_difference_of_midpoint
    (f₀ : C(Square,TrineProduct)) {K U : Set Z} {r : ℝ}
    (hK : IsCompact K) (hKU : K ⊆ U) (hr : 0 < r)
    (hDom : U ×ˢ ball (0 : Fibre) r ⊆ trineSpatialResidualDomain f₀) :
    ∃ ρ > (0:ℝ), ρ ≤ r/2 ∧ ∃ C > (0:ℝ),
      ∀ (f : C(Square,TrineProduct)), f m = f₀ m →
      ∀ (T : StripProductTransport (trineSpatialIndexedMap f)) (δ : ℝ)
        {planes : Bool → ℝ → Submodule ℝ Fibre}
        (S : SpatialStripTube I₃ (M := TrineProduct) δ planes),
        S.compactTube = trineSpatialCompactTube f T →
        ∀ z : Point, trineSpatialResidualFeatureMap f T z ∈ K →
        ∀ v ∈ ball (0 : Fibre) ρ, ∀ w ∈ ball (0 : Fibre) ρ,
          ‖trineSpatialInclusion (S.tube (z,w)) - trineSpatialInclusion (S.tube (z,v))‖ ≤ C*‖w-v‖ ∧
          ‖w-v‖ ≤ C*‖trineSpatialInclusion (S.tube (z,w)) - trineSpatialInclusion (S.tube (z,v))‖ := by
  obtain ⟨ρ,hρ,C,hC,hDiff⟩ := exists_trineSpatial_ambient_fibre_difference_of_midpoint f₀ hK hKU hr hDom
  refine ⟨min ρ (r/2),lt_min hρ (half_pos hr),min_le_right _ _,C,hC,?_⟩
  intro f hf T δ planes S hTube z hz v hv w hw
  have hAt (u : Fibre) : trineSpatialResidualAmbient f (trineSpatialResidualFeatureMap f T z,u) =
      trineSpatialInclusion (S.tube (z,u)) := trineSpatial_literal_ambient_tube f T S hTube z u
  have hv' : v ∈ ball (0 : Fibre) ρ := ball_subset_ball (min_le_left _ _) hv
  have hw' : w ∈ ball (0 : Fibre) ρ := ball_subset_ball (min_le_left _ _) hw
  simpa only [hAt v,hAt w] using hDiff f hf _ hz v hv' w hw'

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatial_literal_tube_fibre_difference_of_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatial_literal_tube_fibre_difference_of_midpoint
