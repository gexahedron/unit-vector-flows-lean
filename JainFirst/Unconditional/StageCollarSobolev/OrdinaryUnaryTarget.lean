module

public import JainFirst.Unconditional.StageCollarSobolev.OrdinaryDisplacedReadback
public import JainFirst.Unconditional.StageCollarSobolev.OrdinaryTubeBoundaryNorm
public import JainFirst.Unconditional.StageCollarSobolev.SpatialDisplacedUnaryLift
public import JainFirst.Unconditional.StageCollarSobolev.UnaryTargetOfStrip
import all JainFirst.Floer.UnaryStripPerturbations

/-! All target Sobolev clauses of the original restored ordinary-stage
tube at the actual displaced physical solution, before rebasing to the
exact unary configuration representative. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ENNReal ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.UnaryStrip Floer.V4 NativeInterface NativeInterface.V2 _root_.JainFirst.Pairwise
open JainFirst.Pairwise.OrdinaryStagePreglue

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {s : Finset E} (m : MixedStageCompatibleCoreMap G s)
  (T : StripProductTransport (m.straightened axes))
  {δ : ℝ} {D : StripData (sphereProductForm (Dart E))}

local notation "Ix" => sphereProductModel (Dart E)
local notation "Plans" => mixedStageCompatibleCoreSpatialPlanes G φ axes m T

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem ordinaryDisplacedUnarySobolevRealization
    (C : CoefficientSection G φ axes m T D δ)
    {b : StripW1p δ Plans 4} (hb : b ∈ C.tube.region)
    (hs : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) Ix ∞ (stripMap (C.tube.map b)) closedStrip)
    (d : PolygonDomain 1) {gap : ℝ} (hGap : AdmissibleWeight δ gap) :
    SobolevRealization (polygonData D d) (originalUnarySobolevData d δ)
      δ gap 4 (fun i ↦ mixedStageBoundaryBrane G φ s (decide (i = 0)))
      (stripMap (C.tube.map b) ∘ unaryStripCoordinate d)
      (fun z ↦ C.tube.frame b (unaryStripCoordinate d z))
      (fun i z ↦ Plans (decide (i = 0)) (unaryStripCoordinate d z).1) := by
  have hx := ordinary_actual_displaced_smooth G φ axes m T C hb hs
  obtain ⟨B,hB,hN⟩ := C.frame_bound
  exact unarySobolevRealization_of_original_strip_frame (polygonData D d)
    (fun i ↦ congrArg (fun e : StripLikeEnd d i ↦ e.toFun) (polygonData_endChart D d i))
    hGap _ (stripMap (C.tube.map b)) (C.tube.frame b) _
    (ordinary_displaced_original_polygon_boundaryFrame G φ axes m T C hb d)
    hs ⟨B,hB,fun q hq ↦ hN b hb q hq⟩
    (fun ξ hξ ↦ spatialDisplaced_unary_frame_symm_smooth C.tube hb hx d ξ hξ)

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.ordinaryDisplacedUnarySobolevRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.ordinaryDisplacedUnarySobolevRealization
