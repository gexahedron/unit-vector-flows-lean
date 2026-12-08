module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWDomains
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! The actual same-W ordinary marked-tail reader at zero.  Its
differentiated closed-strip germ reads a supplied ambient physical
variation in the *existing* Q frame. Neither of the two old strip/disc
component lifts or their weighted completion is asserted here. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "dι" => (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D))

/-- Only the index of the supplied original tube is rewritten. The
identity itself concerns its actual frame on its actual zero map. -/
private theorem supplied_ordinary_zero_frame_readback
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : D → Vec3)
    {s : Finset E} (m : MixedStageCompatibleCoreMap G s)
    (T : StripProductTransport (m.straightened axes))
    {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube Iₛ (M := D → UnitSphere) δ planes)
    (hPlanes : planes = mixedStageCompatibleCoreSpatialPlanes G φ axes m T)
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T)
    {z : Point} (hz : z ∈ Floer.closedStrip)
    (hDom : (mixedStageCompatibleCoreSpatialFeatureMap G axes m T z,(0 : Fibre)) ∈
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m) (v : Fibre) :
    S.frame 0 z v =
      mixedStageCompatibleCoreSpatialRead G φ axes m
        (mixedStageCompatibleCoreSpatialFeatureMap G axes m T z,0)
        (dι (stripMap (S.map 0) z) v) := by
  subst planes
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G axes m T
  let u := S.value 0 ⟨z,hz⟩
  have h0 : u = 0 := by simp only [u,map_zero,_root_.zero_apply]
  have hU : u ∈ ball (0 : Fibre) S.radius := S.value_ball S.zero_mem_region ⟨z,hz⟩
  have hu : (χ z,u) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m := by
    rw [h0]
    exact hDom
  have hMap : stripMap (S.map 0) z = S.tube (z,u) :=
    S.stripMap_eq_tube S.zero_mem_region hz
  calc
    _ = S.tube_frame z u hU v :=
      DFunLike.congr_fun (S.frame_eq_tubeFrame S.zero_mem_region hz) v
    _ = mixedStageCompatibleCoreSpatialRead G φ axes m (χ z,u) (dι (S.tube (z,u)) v) :=
      (mixedStageCompatibleCoreSpatialRead_eq_tube G φ axes m T S hTube z u hU hu v).symm
    _ = _ := by rw [← hMap,h0]

variable (W : RetainedJointOriginalDiscW P δ) (s : Finset E)
  (c : RetainedOrdinaryDiscCarrier P s) (node ε : ℝ) (hε : 0 < ε)

local notation "Aₛ" => retainedNativeDiscAxes G φ axes εL s
local notation "mₓ" => ordinaryDiscFaceCore c.2.2 node hε
local notation "Tₓ" => ((W.ordinary s).frames c).transport node ε hε
local notation "Qₓ" => W.ordinaryMeasured s c node ε hε
local notation "χₓ" => mixedStageCompatibleCoreSpatialFeatureMap G Aₛ mₓ Tₓ
local notation "X" => FaceConformalW1p c.2.1 node ε δ (Qₓ).native.chart.planes

/-- The ambient tangent readback of Q, using its literal fixed-scale
background and no replacement of the original physical chart. -/
def ordinaryMeasuredMarkedTailAmbientReadback (z : Point) : Ambient →L[ℝ] Fibre :=
  mixedStageCompatibleCoreSpatialRead G φ Aₛ mₓ (χₓ z,0)

/-- On the whole closed physical strip the smooth finite reader acts
as the actual zero-section frame, after the actual inclusion differential. -/
theorem ordinaryMeasured_markedTail_zeroFrame_readback
    (hDomains : W.PhysicalDomains) :
    let L := ordinaryMeasuredMarkedTailAmbientReadback W s c node ε hε
    ContDiffOn ℝ ∞ L Floer.closedStrip ∧
      ∀ z ∈ Floer.closedStrip, ∀ v : Fibre,
        (Qₓ).frame 0 z v = L z (dι (stripMap ((Qₓ).map 0) z) v) := by
  let Q := Qₓ
  let S := Q.native.tube
  let L := ordinaryMeasuredMarkedTailAmbientReadback W s c node ε hε
  obtain ⟨U,_,hData⟩ := hDomains.1 s
  obtain ⟨hRange,hProd⟩ := hData c node ε hε
  have hDom (z : Point) :
      (χₓ z,(0 : Fibre)) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₛ mₓ :=
    hProd ⟨hRange (mem_range_self (stripParameter z.1,chordParameter z.2)),mem_ball_self W.radius_pos⟩
  have hC : ContDiffOn ℝ ∞ (fun z : Point ↦ (χₓ z,(0 : Fibre))) Floer.closedStrip :=
    (contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G Aₛ mₓ Tₓ).prodMk contDiffOn_const
  have hL : ContDiffOn ℝ ∞ L Floer.closedStrip :=
    (contDiffOn_mixedStageCompatibleCoreSpatialRead G φ Aₛ mₓ).comp hC (fun z _ ↦ hDom z)
  have hPlanes : Q.native.chart.planes = mixedStageCompatibleCoreSpatialPlanes G φ Aₛ mₓ Tₓ :=
    ((W.ordinary s).rows c node ε hε).property.2.1
  have hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ Aₛ mₓ Tₓ :=
    ((W.ordinary s).rows c node ε hε).property.2.2.1
  have hMap : S.map 0 = Q.map 0 := by
    change S.map 0 = Q.native.chart.map (Q.sourceEquiv.symm (0 : X))
    rw [Q.sourceEquiv.symm.map_zero]
    exact congrFun Q.native.map_eq 0
  refine ⟨hL,fun z hz v ↦ ?_⟩
  have hFrame : Q.frame 0 z v = S.frame 0 z v := by
    change Q.native.chart.frame (Q.sourceEquiv.symm (0 : X)) z v = S.frame 0 z v
    rw [Q.sourceEquiv.symm.map_zero]
    exact (Q.native.frame_eq 0 z v).symm
  exact hFrame.trans ((supplied_ordinary_zero_frame_readback G φ Aₛ mₓ Tₓ S hPlanes hTube
    hz (hDom z) v).trans (congrArg (fun f ↦ L z (dι (stripMap f z) v)) hMap))

/-- Produce the same-section first-jet germ from the actual ambient
representation of a given tangent field on the held physical strip.
The closed-strip filter includes the true attaching edge. -/
theorem ordinaryMeasured_markedTail_zeroFrame_readback_germ
    (hDomains : W.PhysicalDomains) {p : Point} (hp : p ∈ Floer.closedStrip)
    (ξ : Point → Fibre) (η : Point → Ambient) (dη : Point →L[ℝ] Ambient)
    (hη : HasFDerivWithinAt η dη Floer.closedStrip p)
    (hPhysical : η =ᶠ[𝓝[Floer.closedStrip] p]
      fun z ↦ dι (stripMap ((Qₓ).map 0) z) (ξ z)) :
    let L := ordinaryMeasuredMarkedTailAmbientReadback W s c node ε hε
    ((fun z ↦ (Qₓ).frame 0 z (ξ z)) =ᶠ[𝓝[Floer.closedStrip] p] fun z ↦ L z (η z)) ∧
    HasFDerivWithinAt (fun z ↦ (Qₓ).frame 0 z (ξ z))
      ((L p).comp dη + (fderivWithin ℝ L Floer.closedStrip p).flip (η p))
      Floer.closedStrip p := by
  let L := ordinaryMeasuredMarkedTailAmbientReadback W s c node ε hε
  obtain ⟨hL,hRead⟩ := ordinaryMeasured_markedTail_zeroFrame_readback W s c node ε hε hDomains
  have hEq : (fun z ↦ (Qₓ).frame 0 z (ξ z)) =ᶠ[𝓝[Floer.closedStrip] p] fun z ↦ L z (η z) := by
    filter_upwards [self_mem_nhdsWithin,hPhysical] with z hz hζ
    exact (hRead z hz (ξ z)).trans (congrArg (L z) hζ.symm)
  have hd := ((hL.differentiableOn (by simp)) p hp).hasFDerivWithinAt.clm_apply hη
  exact ⟨hEq,hd.congr_of_eventuallyEq hEq (hEq.eq_of_nhdsWithin hp)⟩

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryMeasured_markedTail_zeroFrame_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryMeasured_markedTail_zeroFrame_readback

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryMeasured_markedTail_zeroFrame_readback_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryMeasured_markedTail_zeroFrame_readback_germ
