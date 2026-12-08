module

public import JainFirst.Unconditional.DiscSliceCoordinates.InverseGeometry
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWUniformFrames
public import JainFirst.Unconditional.DiscFaceBoundaryTraces.Main
public import JainFirst.Pairwise.TrineSpatialResidualIdentification
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.Strip

/-!
# Smooth inverse fields for the same retained disc-face tubes

One physical tolerance precedes all ordinary stages, full face data,
nodes and positive scales at most one. The local-S statement has the
same scope. The coordinate field is the genuine inverse of the
already retained tube; its uniform value bound is the supplied W's
physical inverse bound. Smoothness is obtained from the actual finite
formula and its original Gram left inverse, including the boundary.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscSliceCoordinates

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open OrdinaryStage SelectedWeight DiscNonlinear NativeDiscFacePreglue

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 140000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "OF" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "OP" => (Dart E → UnitSphere)
local notation "OI" => sphereProductModel (Dart E)
local notation "TF" => TrineArcFibre
local notation "TP" => TrineProduct
local notation "TI" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- A single tolerance and the original inverse bound recover smooth
coordinates for every nearby smooth map in every original ordinary
disc tube, including the empty stage. This precedes weighted completion. -/
theorem exists_ordinary_smooth_inverse_fields
    (W : RetainedJointOriginalDiscW P δ) (U : RetainedJointOriginalUniformFrames W) :
    ∃ η > (0 : ℝ), ∀ (stage : Finset E) (c : RetainedOrdinaryDiscCarrier P stage)
      (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
      let S := (W.ordinaryMeasured stage c node ε hε).native.tube
      ∀ q : C(Square,OP), ContMDiffOn 𝓘(ℝ,Point) OI ∞ (stripMap q) Floer.closedStrip →
        dist q (S.map 0) < η →
        ∃ ξ : Point → OF, ContDiffOn ℝ ∞ ξ Floer.closedStrip ∧
          ∀ z ∈ Floer.closedStrip, ξ z ∈ ball (0 : OF) (U.radius/2) ∧
            S.tube (z,ξ z) = stripMap q z ∧
            ‖ξ z‖ ≤ U.bound * dist q (S.map 0) := by
  have hLoc : IsUniformlyLocallyConnected (univ : Set OP) :=
    ambient_uniformlyLocallyConnected (I := OI)
  obtain ⟨η,hη,hUse⟩ := exists_uniform_spatial_inverse_radius (I := OI)
    hLoc U.radius_pos U.bound_pos
  refine ⟨η,hη,fun stage c node ε hε hε₁ ↦ ?_⟩
  dsimp only
  let Q := (W.ordinaryMeasured stage c node ε hε).native
  let S := Q.tube
  let A := retainedNativeDiscAxes G φ axes εL stage
  let m := ordinaryDiscFaceCore c.2.2 node hε
  let T := ((W.ordinary stage).frames c).transport node ε hε
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G A m T
  let H := mixedStageCompatibleCoreSpatialAmbient G φ A m
  let ι := sphereProductInclusion (Dart E)
  have hRadius : S.radius = W.radius := W.ordinaryMeasured_original_radius stage c node ε hε
  have hRad : U.radius ≤ S.radius := by rw [hRadius]; exact U.radius_lt_native.le
  have hPair (z : Point) (hz : z ∈ Floer.closedStrip)
      (v : OF) (hv : v ∈ ball (0 : OF) U.radius)
      (w : OF) (hw : w ∈ ball (0 : OF) U.radius) :
      dist (S.tube (z,w)) (S.tube (z,v)) ≤ U.bound * ‖w-v‖ ∧
        ‖w-v‖ ≤ U.bound * dist (S.tube (z,w)) (S.tube (z,v)) := by
    dsimp only [S,Q,RetainedJointOriginalDiscW.ordinaryMeasured,
      RetainedNativeDiscSection.withConformalMeasure]
    simpa only [← dist_eq_norm,StageRegularity.mixedReadout_inclusion_dist] using
      U.ordinaryInverse ⟨stage,c⟩ node ε hε z hz v hv w hw
  have hCover (z : Point) (hz : z ∈ Floer.closedStrip) (y : OP)
      (hy : dist y (S.tube (z,0)) < η) :
      ∃ v ∈ ball (0 : OF) (U.radius/2), S.tube (z,v) = y := by
    have hRadial (v : OF) (hv : v ∈ ball (0 : OF) U.radius) :
        dist (S.tube (z,v)) (S.tube (z,0)) ≤ U.bound * ‖v‖ ∧
          ‖v‖ ≤ U.bound * dist (S.tube (z,v)) (S.tube (z,0)) := by
      simpa only [sub_zero] using hPair z hz 0 (mem_ball_self U.radius_pos) v hv
    obtain ⟨v,hv,he,_,_⟩ := hUse δ Q.chart.planes S z hz hRad hRadial y hy
    exact ⟨v,hv,he⟩
  intro q hq hNear
  obtain ⟨ξ,hContinuous,hξ⟩ := exists_continuous_spatial_inverse_field S
    U.radius_pos hRad U.bound_pos.le hCover
    (fun z hz v hv w hw ↦ (hPair z hz v hv w hw).2) q hNear
  refine ⟨ξ,?_,hξ⟩
  have hSmall (z : Point) (hz : z ∈ Floer.closedStrip) : ‖ξ z‖ ≤ U.radius :=
    (mem_ball_zero_iff.mp (hξ z hz).1).le.trans (half_le_self U.radius_pos.le)
  have hFormula (z : Point) (hz : z ∈ Floer.closedStrip) :
      (fun v : OF ↦ ι (S.tube (z,v))) = (fun v : OF ↦ H (χ z,v)) :=
    (U.ordinaryOperators ⟨stage,c⟩ node ε hε hε₁ z hz (ξ z) (hSmall z hz)).1
  let y : Point → (Dart E → Vec3) := ι ∘ stripMap q
  have hy : ContDiffOn ℝ ∞ y Floer.closedStrip :=
    ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn hq).contDiffOn
  have hRead : EqOn y (fun z ↦ H (χ z,ξ z)) Floer.closedStrip := by
    intro z hz
    change ι (stripMap q z) = H (χ z,ξ z)
    rw [← (hξ z hz).2.1]
    exact congrFun (hFormula z hz) (ξ z)
  intro z hz
  let R := mixedStageCompatibleCoreSpatialRead G φ A m (χ z,ξ z)
  apply contDiffWithinAt_of_parametricImage
    (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ A m) hz
    (contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G A m T z hz)
    (hContinuous z hz) (hy z hz) hRead R
  intro v
  obtain ⟨_,hDv,hReadout,_,_,_,_,_⟩ :=
    U.ordinaryOperators ⟨stage,c⟩ node ε hε hε₁ z hz (ξ z) (hSmall z hz)
  have h := hReadout v
  rw [hDv] at h
  simpa only [R,H,χ,fiberDerivative,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply] using h

/-- The analogous actual inverse field for every original local-S face.
The original tuple tube, full marked face, weight and chosen transport
are retained. The bound is the same U.bound as for ordinary stages. -/
theorem exists_trine_smooth_inverse_fields
    (W : RetainedJointOriginalDiscW P δ) (U : RetainedJointOriginalUniformFrames W) :
    ∃ η > (0 : ℝ), ∀ (j : RetainedOriginalTrineDiscCarrier F aL)
      (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
      let S := (W.trineMeasured j.1 j.2.1 j.2.2 node ε hε).native.tube
      ∀ q : C(Square,TP), ContMDiffOn 𝓘(ℝ,Point) TI ∞ (stripMap q) Floer.closedStrip →
        dist q (S.map 0) < η →
        ∃ ξ : Point → TF, ContDiffOn ℝ ∞ ξ Floer.closedStrip ∧
          ∀ z ∈ Floer.closedStrip, ξ z ∈ ball (0 : TF) (U.radius/2) ∧
            S.tube (z,ξ z) = stripMap q z ∧
            ‖ξ z‖ ≤ U.bound * dist q (S.map 0) := by
  have hLoc : IsUniformlyLocallyConnected (univ : Set TP) :=
    ambient_uniformlyLocallyConnected (I := TI)
  obtain ⟨η,hη,hUse⟩ := exists_uniform_spatial_inverse_radius (I := TI)
    hLoc U.radius_pos U.bound_pos
  refine ⟨η,hη,fun j node ε hε hε₁ ↦ ?_⟩
  dsimp only
  let Q := (W.trineMeasured j.1 j.2.1 j.2.2 node ε hε).native
  let S := Q.tube
  let f := TrineFace.preglue j.2.2 node hε
  let T := (W.trineFrames j.1 j.2.1 j.2.2).transport node ε hε
  let χ := trineSpatialResidualFeatureMap f T
  let H := trineSpatialResidualAmbient f
  let ι := trineSpatialInclusion
  have hRadius : S.radius = W.radius :=
    W.trineMeasured_original_radius j.1 j.2.1 j.2.2 node ε hε
  have hRad : U.radius ≤ S.radius := by rw [hRadius]; exact U.radius_lt_native.le
  have hPair (z : Point) (hz : z ∈ Floer.closedStrip)
      (v : TF) (hv : v ∈ ball (0 : TF) U.radius)
      (w : TF) (hw : w ∈ ball (0 : TF) U.radius) :
      dist (S.tube (z,w)) (S.tube (z,v)) ≤ U.bound * ‖w-v‖ ∧
        ‖w-v‖ ≤ U.bound * dist (S.tube (z,w)) (S.tube (z,v)) := by
    simpa only [← dist_eq_norm,trineSpatialInclusion_dist] using
      U.trineInverse j node ε hε z hz v hv w hw
  have hCover (z : Point) (hz : z ∈ Floer.closedStrip) (y : TP)
      (hy : dist y (S.tube (z,0)) < η) :
      ∃ v ∈ ball (0 : TF) (U.radius/2), S.tube (z,v) = y := by
    have hRadial (v : TF) (hv : v ∈ ball (0 : TF) U.radius) :
        dist (S.tube (z,v)) (S.tube (z,0)) ≤ U.bound * ‖v‖ ∧
          ‖v‖ ≤ U.bound * dist (S.tube (z,v)) (S.tube (z,0)) := by
      simpa only [sub_zero] using hPair z hz 0 (mem_ball_self U.radius_pos) v hv
    obtain ⟨v,hv,he,_,_⟩ := hUse δ Q.chart.planes S z hz hRad hRadial y hy
    exact ⟨v,hv,he⟩
  intro q hq hNear
  obtain ⟨ξ,hContinuous,hξ⟩ := exists_continuous_spatial_inverse_field S
    U.radius_pos hRad U.bound_pos.le hCover
    (fun z hz v hv w hw ↦ (hPair z hz v hv w hw).2) q hNear
  refine ⟨ξ,?_,hξ⟩
  have hSmall (z : Point) (hz : z ∈ Floer.closedStrip) : ‖ξ z‖ ≤ U.radius :=
    (mem_ball_zero_iff.mp (hξ z hz).1).le.trans (half_le_self U.radius_pos.le)
  have hFormula (z : Point) (hz : z ∈ Floer.closedStrip) :
      (fun v : TF ↦ ι (S.tube (z,v))) = (fun v : TF ↦ H (χ z,v)) :=
    (U.trineOperators j node ε hε hε₁ z hz (ξ z) (hSmall z hz)).1
  let y : Point → (Fin 3 → Vec3) := ι ∘ stripMap q
  have hy : ContDiffOn ℝ ∞ y Floer.closedStrip :=
    (contMDiff_trineSpatialInclusion.comp_contMDiffOn hq).contDiffOn
  have hRead : EqOn y (fun z ↦ H (χ z,ξ z)) Floer.closedStrip := by
    intro z hz
    change ι (stripMap q z) = H (χ z,ξ z)
    rw [← (hξ z hz).2.1]
    exact congrFun (hFormula z hz) (ξ z)
  intro z hz
  let R := trineSpatialResidualRead f (χ z,ξ z)
  apply contDiffWithinAt_of_parametricImage (contDiff_trineSpatialResidualAmbient f) hz
    (contDiffOn_trineSpatialResidualFeatureMap f T (TrineFace.preglue_smooth j.2.2 node hε) z hz)
    (hContinuous z hz) (hy z hz) hRead R
  intro v
  obtain ⟨_,hDv,hReadout,_,_,_,_,_⟩ :=
    U.trineOperators j node ε hε hε₁ z hz (ξ z) (hSmall z hz)
  have h := hReadout v
  rw [hDv] at h
  simpa only [R,H,χ,fiberDerivative,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply] using h

end JainFirst.Unconditional.DiscSliceCoordinates
