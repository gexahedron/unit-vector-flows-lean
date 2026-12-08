module

public import JainFirst.Pairwise.TrineSpatialCompactTubeCentralFrame
public import JainFirst.Floer.V4.PairExistence.CompactRoundProductFiber
public import JainFirst.Floer.V4.PairExistence.StripProductTransportStructure
import all JainFirst.Pairwise.TrineSpatialCompactTubeFormula

/-! Structural identities for the literal trine fibre formula. Its only
dependency on the strip outside the finite features is the fixed
midpoint. The centre derivative is a true isometry in the original
indexed model and physical Euclidean inclusion. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "H" => (Fin 3 → EuclideanSpace ℝ (Fin 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "m" => (stripTransportMidpoint,stripTransportMidpoint)

/-- No auxiliary feature or representative is substituted. The reference
raw tangent conversion sees exactly this one midpoint value. -/
theorem trineSpatialAmbientFeature_eq_of_midpoint
    (f g : C(Square,TrineProduct)) (h : f m = g m) :
    trineSpatialAmbientFeature f = trineSpatialAmbientFeature g := by
  have hu : trineSpatialIndexedMap f m = trineSpatialIndexedMap g m := by
    simpa only [trineSpatialIndexedMap_apply] using congrArg TrineReindex.toPi h
  have hm : trineSpatialFixedRawDirection f = trineSpatialFixedRawDirection g := by
    unfold trineSpatialFixedRawDirection
    rw [hu]
  funext z
  unfold trineSpatialAmbientFeature trineSpatialDirection
  rw [hm]

theorem norm_trineSpatialAmbientFeature_fiber_zero
    (f : C(Square,TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))
    (q : Square) (v : H) :
    ‖fiberDerivative (trineSpatialAmbientFeature f) (trineSpatialFeatures f T q,0) v‖ = ‖v‖ := by
  let k (w : H) := trineSpatialCompactIndexedTube f T (q,w)
  change ‖fiberDerivative (trineSpatialAmbientFeature f) (trineSpatialFeatures f T q,(0:H)) v‖ = ‖v‖
  rw [roundProduct_fiberDerivative_eq (trineSpatialAmbientFeature f) (trineSpatialFeatures f T q) k 0
    ((contDiff_trineSpatialAmbientFeature f).differentiable (by simp) _)
    ((contMDiff_trineSpatialCompactIndexedTube_fibre f T q).mdifferentiableAt (by simp))
    (trineSpatialAmbientFeature_eq_tube f T q)]
  rw [norm_mvfderiv_sphereProductInclusion]
  change ‖(show H from mfderiv 𝓘(ℝ,H) Iπ (fun w : H ↦ trineSpatialCompactIndexedTube f T (q,w)) 0 v)‖ = _
  rw [trineSpatialCompactIndexedTube_mfderiv_zero]
  exact T.norm_tangentFromModel q v

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialAmbientFeature_eq_of_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialAmbientFeature_eq_of_midpoint

/-- info: 'JainFirst.Pairwise.TrineAmbient.norm_trineSpatialAmbientFeature_fiber_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.norm_trineSpatialAmbientFeature_fiber_zero
