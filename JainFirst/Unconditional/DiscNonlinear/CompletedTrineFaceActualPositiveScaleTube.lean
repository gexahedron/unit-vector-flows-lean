module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFacePositiveScaleFeatures
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceLiteralAmbientTube
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceUniformFibreCore
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
import all JainFirst.Pairwise.TrineSpatialResidualDomain

/-! Joint physical closed-strip continuity of the actual retained local-S
tube on positive scales. The true ambient same-midpoint finite formula
gives continuity before inserting the variable Sobolev displacement. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeDiscFacePreglue NativeInterface.V2 OrdinaryStage SelectedWeight JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

local notation "αp" => Ioi (0 : ℝ)
local notation "V₀" => TrineArcFibre
local notation "Pt" => (ℝ × ℝ)
local notation "X" => (αp × (Pt × V₀))
local notation "mid" => (stripTransportMidpoint, stripTransportMidpoint)
local notation "A₀" => (Fin 3 → Vec3)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ)
  (x : HamiltonianChord (F.data aL) globalTrine globalEquators) (side : Bool)
  (b : RetainedOriginalTrineFaceFibre F aL x side) (node : ℝ)

/-- Continuity of the literal spatial tube of the actual same Q, including
both closed-strip edges. The same retained native tube is evaluated; no
alternative local chart, center or transport is chosen. -/
theorem continuousOn_actual_trine_positiveScale_tube
    (hεL : 0 < εL) (hπ : εL < Real.pi) (ε₀ : αp) :
    ContinuousOn
      (fun p : X ↦ (W.trineMeasured x side b node p.1.val p.1.property).native.tube.tube p.2)
      (univ ×ˢ (Floer.closedStrip ×ˢ univ)) := by
  let R := W.trineFrames x side b
  let f₀ := TrineFace.preglue b node ε₀.property
  let U : Set X := univ ×ˢ (Floer.closedStrip ×ˢ univ)
  let i (p : X) : ℝ × Pt := (p.1.val,p.2.1)
  have hi : Continuous i := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_fst.comp continuous_snd)
  have hiU : MapsTo i U positiveScaleClosedStrip := fun p hp ↦ ⟨p.1.property,hp.2.1⟩
  let β (p : X) := jointPositiveScaleTrineFeatures R node (i p)
  have hβ : ContinuousOn β U :=
    (contDiffOn_jointPositiveScaleTrineFeatures R node).continuousOn.comp hi.continuousOn hiU
  let ambient (p : X) : A₀ := trineSpatialResidualAmbient f₀ (β p,p.2.2)
  have hC : ContinuousOn ambient U :=
    (contDiff_trineSpatialResidualAmbient f₀).continuous.comp_continuousOn
      (hβ.prodMk (continuous_snd.comp continuous_snd).continuousOn)
  let C (p : X) := (W.trineMeasured x side b node p.1.val p.1.property).native.tube.tube p.2
  have hRead : EqOn ambient (trineSpatialInclusion ∘ C) U := by
    intro p hp
    let f := TrineFace.preglue b node p.1.property
    let T := R.transport node p.1.val p.1.property
    let S := (W.trine x side b node p.1.val p.1.property).val.tube
    have hS : S.compactTube = trineSpatialCompactTube f T :=
      (W.trine x side b node p.1.val p.1.property).property.2.2.1
    have hm : f mid = f₀ mid :=
      (TrineFace.preglue_spatial_midpoint_eq_original_chord hεL hπ b node p.1.property).trans
        (TrineFace.preglue_spatial_midpoint_eq_original_chord hεL hπ b node ε₀.property).symm
    have hA : trineSpatialResidualAmbient f = trineSpatialResidualAmbient f₀ := by
      funext q
      unfold trineSpatialResidualAmbient
      rw [trineSpatialAmbientFeature_eq_of_midpoint f f₀ hm]
    change trineSpatialResidualAmbient f₀
      (jointPositiveScaleTrineFeatures R node (p.1.val,p.2.1),p.2.2) =
        trineSpatialInclusion (S.tube p.2)
    rw [← hA, jointPositiveScaleTrineFeatures_eq_actual R node hεL hπ p.1.val p.1.property p.2.1 hp.2.1]
    exact trineSpatial_literal_ambient_tube f T S hS p.2.1 p.2.2
  have hD : MapsTo ambient U (sphereProductAmbientOpen (Fin 3) : Set A₀) := by
    intro p hp
    rw [hRead hp]
    exact trineSpatialInclusion_mem_ambientOpen (C p)
  refine (contMDiffOn_trineSpatialNormalize.continuousOn.comp hC hD).congr ?_
  intro p hp
  change C p = trineSpatialNormalize (ambient p)
  exact (trineSpatialNormalize_inclusion (C p)).symm.trans
    (congrArg trineSpatialNormalize (hRead hp)).symm

end JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.continuousOn_actual_trine_positiveScale_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.continuousOn_actual_trine_positiveScale_tube
