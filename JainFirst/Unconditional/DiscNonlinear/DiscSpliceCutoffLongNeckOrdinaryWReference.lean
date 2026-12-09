module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWDomains
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryWFeatureReadback

/-! The limiting ordinary neck feature is already an actual point of
the same retained W tube: evaluate its original attaching edge one
physical unit from node zero. This provides open-domain membership
rather than taking an unspecified limit of Gram inverses. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000

local notation "Point" => ℝ × ℝ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)

local notation "side" => c.2.1
local notation "b" => c.2.2
local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Aₓ" => retainedNativeDiscAxes G φ axes εL s

/-- Exact time-zero framing at the original marked attaching chord. -/
def frozenOrdinaryWFeature : RoundGraphSpatialFeature E :=
  (sideTime side,(fun d ↦ ofLp (c.1.val chordStart d : Vec3)),fun _ ↦ 1)

theorem ordinaryW_attaching_feature_far_eq (hw : StageWeight G φ P δ) {ε : ℝ} (hε : 0 < ε) :
    let p : Point := (1,sideTime side)
    let T := ((W.ordinary s).frames c).transport 0 ε hε
    let m := ordinaryDiscFaceCore b 0 hε
    mixedStageCompatibleCoreSpatialFeatureMap G Aₓ m T p = frozenOrdinaryWFeature s c := by
  let p : Point := (1,sideTime side)
  let B := (W.ordinary s).frames c
  let m := ordinaryDiscFaceCore b 0 hε
  let T := B.transport 0 ε hε
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G Aₓ m T
  have hp : p ∈ Floer.closedStrip := by
    change sideTime side ∈ Icc (0 : ℝ) 1
    cases c.2.1 <;> simp [sideTime]
  have hfar : 1/4 ≤ |p.1 - 0| := by norm_num [p]
  have hHam := retainedNativeDiscAxes_hamiltonian hw c.1
  have hRead := ordinary_native_feature_readback_fixedLift b hHam B.fixedLift 0 ε hε T
    (B.matrix_readback 0 ε hε) hp
  change χ p = (p.2,(fun d ↦ ofLp (ordinaryUnwoundDisc b (ordinaryMarkedInsertion b 0 ε p) d : Vec3)),
    fun d ↦ B.fixedLift d (ordinaryMarkedInsertion b 0 ε p)) at hRead
  rw [ordinaryMarkedInsertion_of_far b 0 ε hfar,ordinaryUnwoundDisc_mark] at hRead
  refine hRead.trans ?_
  refine Prod.ext ?_ ?_
  · rfl
  · refine Prod.ext ?_ ?_
    · rfl
    · funext d
      exact B.fixedLift_at_mark d

theorem ordinaryW_frozen_attaching_feature_mem_native_domain
    (hw : StageWeight G φ P δ) (hDomains : W.PhysicalDomains) {ε : ℝ} (hε : 0 < ε) :
    (frozenOrdinaryWFeature s c,(0 : Fibre)) ∈
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₓ (ordinaryDiscFaceCore b 0 hε) := by
  let p : Point := (1,sideTime side)
  let m := ordinaryDiscFaceCore b 0 hε
  let T := ((W.ordinary s).frames c).transport 0 ε hε
  obtain ⟨U,_,hU⟩ := hDomains.1 s
  obtain ⟨hRange,hDom⟩ := hU c 0 ε hε
  have hF : mixedStageCompatibleCoreSpatialFeatures G Aₓ m T
      (stripParameter p.1,chordParameter p.2) = frozenOrdinaryWFeature s c :=
    ordinaryW_attaching_feature_far_eq W s c hw hε
  have hMem := hRange (mem_range_self (stripParameter p.1,chordParameter p.2))
  rw [hF] at hMem
  exact hDom ⟨hMem,mem_ball_self W.radius_pos⟩

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryW_attaching_feature_far_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryW_attaching_feature_far_eq

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryW_frozen_attaching_feature_mem_native_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryW_frozen_attaching_feature_mem_native_domain
