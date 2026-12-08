module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscOrdinaryCompactFeatureRange

/-! Compact feature control of the original ordinary rows of the already
retained W. The one small fibre ball lies strictly inside W's native
radius. All transports remain W's own transports. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

/-- Keep the actual pair identifier in the finite ordered-stage feature
carrier. Features in disjoint native domains are not exchanged. -/
abbrev RetainedOrdinaryDiscTag (P : OrdinaryStageFamily G φ axes F aL) :=
  Σ s : Finset E, RetainedOrdinaryDiscCarrier P s

/-- The same chosen W supplies a compact background range, all actual
scaled connection jets, and one actual small fibre radius before any
original face, attaching node, or positive scale. -/
theorem RetainedJointOriginalDiscW.exists_ordinary_scaled_compact_support
    (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ) :
    ∃ (r : ℝ) (K : RetainedOrdinaryDiscTag P → Set (NativeDiscScaledSpatialInput E)),
      0 < r ∧ r < W.radius ∧ (∀ c, IsCompact (K c)) ∧
      ∀ (c : RetainedOrdinaryDiscTag P) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        let s := c.1
        let face := c.2
        let axesₛ := retainedNativeDiscAxes G φ axes εL s
        let m := ordinaryDiscFaceCore face.2.2 node hε
        K c ⊆ nativeDiscScaledSpatialPrimary (E := E) ⁻¹'
          mixedStageCompatibleCoreSpatialCoefficientDomain G φ axesₛ m ∧
        ∀ z ∈ Floer.closedStrip, ∀ v : Dart E → EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ r →
          let j : RoundGraphSpatialJetFeatures E :=
            mixedStageCompatibleCoreSpatialJetAt G axesₛ m (((W.ordinary s).frames face).transport node ε hε) z
          let a := faceSourceFactor face.2.1 node ε z
          (((j.1,(a • j.2.1,a • j.2.2)),a),v) ∈ K c := by
  have hf (s : Finset E) : Finite (RetainedOrdinaryDiscCarrier P s) :=
    finite_retainedOrdinaryDiscCarrier P s
  have : Finite (RetainedOrdinaryDiscTag P) := by
    unfold RetainedOrdinaryDiscTag
    infer_instance
  have hData (c : RetainedOrdinaryDiscTag P) :=
    exists_retainedOrdinaryDisc_actual_scaledFeature_compact
      c.2.2.2 ((W.ordinary c.1).frames c.2) hw
  choose r K hr hK hEach using hData
  obtain ⟨R,hR,hRle⟩ := exists_finite_retainedDisc_common_radius one_pos r hr
  let R' := min R (W.radius / 2)
  refine ⟨R',K,lt_min hR (half_pos W.radius_pos),
    (min_le_right _ _).trans_lt (half_lt_self W.radius_pos),hK,?_⟩
  intro c node ε hε hε₁
  obtain ⟨hDomain,hValues⟩ := hEach c node ε hε hε₁
  refine ⟨hDomain,fun z hz v hv ↦ hValues z hz v ?_⟩
  exact hv.trans ((min_le_left _ _).trans (hRle c))

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_ordinary_scaled_compact_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointOriginalDiscW.exists_ordinary_scaled_compact_support

end JainFirst.Unconditional.DiscNonlinear
