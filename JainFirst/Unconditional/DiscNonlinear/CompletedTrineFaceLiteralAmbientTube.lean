module

public import JainFirst.Pairwise.TrineSpatialResidualDomain
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart

/-! The exact finite ambient readout of the supplied native tube
and all its completed states on the original closed strip. This
pure geometry applies to off-shell reference maps. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "E₃" => TrineArcFibre
local notation "Pt" => (ℝ × ℝ)

variable (f : C(ChordInterval × ChordInterval,TrineProduct))
  (T : StripProductTransport (trineSpatialIndexedMap f))
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E₃}
  (S : SpatialStripTube I₃ (M := TrineProduct) δ planes)
  (hTube : S.compactTube = trineSpatialCompactTube f T)

local notation "Λ" => trineSpatialResidualAmbient f
local notation "χ" => trineSpatialResidualFeatureMap f T

include hTube in
theorem trineSpatial_literal_ambient_tube (w : Pt) (v : E₃) :
    Λ (χ w,v) = trineSpatialInclusion (S.tube (w,v)) := by
  change trineSpatialResidualAmbient f
    (trineSpatialFeatures f T (stripParameter w.1,chordParameter w.2),v) = _
  exact (trineSpatialResidualAmbient_eq_compactTube f T (stripParameter w.1,chordParameter w.2) v).trans
    (congrArg trineSpatialInclusion
      ((congrFun hTube.symm ((stripParameter w.1,chordParameter w.2),v)).trans
        (S.compactTube_pullback w v)))

include hTube in
theorem trineSpatial_literal_ambient_state
    (u : StripW1p δ planes 4) (hu : u ∈ S.region) :
    EqOn (fun z ↦ Λ (χ z,S.fullBoundedValue u z))
      (trineSpatialInclusion ∘ stripMap (S.map u)) Floer.closedStrip := by
  intro z hz
  change Λ (χ z,S.fullBoundedValue u z) = trineSpatialInclusion (stripMap (S.map u) z)
  rw [trineSpatial_literal_ambient_tube f T S hTube, S.stripMap_eq_tube_fullBoundedValue hu hz]

include hTube in
theorem trineSpatial_literal_ambient_centre (hMap : S.map 0 = f) :
    EqOn (fun z ↦ Λ (χ z,0)) (trineSpatialInclusion ∘ stripMap f) Floer.closedStrip := by
  intro z hz
  have h := trineSpatial_literal_ambient_state f T S hTube 0 S.zero_mem_region hz
  rw [hMap,map_zero] at h
  exact h

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatial_literal_ambient_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatial_literal_ambient_centre

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatial_literal_ambient_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatial_literal_ambient_state
