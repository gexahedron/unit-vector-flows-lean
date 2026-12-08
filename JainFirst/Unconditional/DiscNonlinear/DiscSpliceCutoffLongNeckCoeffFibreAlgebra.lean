module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscScaledOrdinaryCoefficientAlgebra

/-! Differentiating the literal finite scaled zeroth term at fixed
native background: the actual source factor multiplies the vertical
derivative, in the original variables. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Input" => NativeDiscScaledSpatialInput E

theorem nativeDiscScaledSpatial_fderiv_fibre_eq
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel D)
      (D → UnitSphere) 𝓘(ℝ) ℝ ⊤)
    (a : ℝ) (j : Jets) (v : Fibre) :
    fderiv ℝ (fun w : Fibre ↦ nativeDiscScaledSpatialZeroth G φ axes u J
      (show Input from (((j.1,(a • j.2.1,a • j.2.2)),a),w))) v =
      a • fderiv ℝ (fun w : Fibre ↦ mixedStageCompatibleCoreSpatialZerothResidual G φ axes u J
        (j,w)) v := by
  let p : Jets × ℝ := ((j.1,(a • j.2.1,a • j.2.2)),a)
  let F : Fibre → Fibre := fun w ↦ mixedStageCompatibleCoreSpatialZerothResidual G φ axes u J (j,w)
  change fderiv ℝ (fun w : Fibre ↦ nativeDiscScaledSpatialZeroth G φ axes u J (p,w)) v =
    a • fderiv ℝ F v
  have he : (fun w : Fibre ↦ nativeDiscScaledSpatialZeroth G φ axes u J (p,w)) = a • F := by
    funext w
    exact nativeDiscScaledSpatialZeroth_eq G φ axes u J a j w
  rw [he]
  exact congrFun (fderiv_const_smul_field a) v

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.nativeDiscScaledSpatial_fderiv_fibre_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.nativeDiscScaledSpatial_fderiv_fibre_eq

