module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWDomains
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceSharedNativeRadius
public import JainFirst.Pairwise.NativeHeightTrineFibre
public import JainFirst.Pairwise.NativeHeightTorusFibre

/-! Choose one and the same positive physical radius for the actual joint
disc-face charts after the original member and local-S packet are fixed. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient NativeInterface.V2 NativeDiscFacePreglue
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ rate : ℝ}
  {hεL : 0 < εL} {hπ : εL < Real.pi}

local notation "SCh" => HamiltonianChord (F.data aL) globalTrine globalEquators

/-- For this exact one selected original packet and ordinary member,
choose all original native faces on a common radius **before** varying
the node, the scale or the completed state. The measured representation
is later just the explicit density transport of the same chosen W. -/
theorem exists_retainedJointOriginalDiscW_with_physical_domains
    (hPacket : _root_.JainFirst.Pairwise.NativeBaseStage.OriginalLocalPacket εL hεL hπ rate δ F aL)
    (hw : StageWeight G φ P δ) :
    ∃ W : RetainedJointOriginalDiscW P δ, W.PhysicalDomains := by
  classical
  have : Finite SCh :=
    Finite.of_equiv (Bool × Bool) (TrineAmbient.prescribedHeightChordEquiv (F.data aL) εL (F.height aL) hεL hπ)
  have hFibre (x : SCh) (side : Bool) :
      Finite (RetainedOriginalTrineFaceFibre F aL x side) := by
    cases side
    · exact NativeHeightTrine.finite_evaluationFiber ⟨x.val chordStart, x.property.1⟩
    · exact NativeHeightTorus.finite_evaluationFiber ⟨x.val chordFinish, x.property.2.1⟩
  have hFull : Finite (RetainedOriginalTrineDiscCarrier F aL) := by
    unfold RetainedOriginalTrineDiscCarrier
    infer_instance
  have hOrd (s : Finset E) := exists_retainedOrdinaryStageFaceRows_below_cap (s := s) hw
  choose rOrd hOrdPos hOrdData using hOrd
  have hDom (s : Finset E) := exists_retainedOrdinaryStageFaceDomain_below_cap (s := s) hw
  choose UO rDom hDomPos hUO hOrdDom using hDom
  obtain ⟨a, ha, haOrd⟩ := exists_finite_retainedDisc_common_radius one_pos
    (fun s ↦ min (rOrd s) (rDom s)) (fun s ↦ lt_min (hOrdPos s) (hDomPos s))
  have hTr (x : SCh) := TrineFace.exists_retained_trine_face_family_native_radius_below_cap (x := x) hPacket
  choose K U cap B hK hU hKU hCap hB hTrData using hTr
  obtain ⟨b, hb, hbCap⟩ := exists_finite_retainedDisc_common_radius one_pos cap hCap
  let r := min a b
  have hr : 0 < r := lt_min ha hb
  have hRBoth (s : Finset E) : r ≤ min (rOrd s) (rDom s) := (min_le_left a b).trans (haOrd s)
  have hROrd (s : Finset E) : r ≤ rOrd s := (hRBoth s).trans (min_le_left _ _)
  have hRTr (x : SCh) : r ≤ cap x := (min_le_right a b).trans (hbCap x)
  have hOrd' (s : Finset E) := hOrdData s r hr (hROrd s)
  choose O hO using hOrd'
  let τ (x : SCh) (side : Bool) (f : RetainedOriginalTrineFaceFibre F aL x side) :
      RetainedTrineDiscActualTransport f :=
    Classical.choice (exists_retained_trineDiscActualTransport f hεL hπ)
  let W : RetainedJointOriginalDiscW P δ :=
    ⟨r, hr, O, hO, hFull, B, hB, τ, fun x side f node ε hε ↦ Classical.indefiniteDescription _ (by
      obtain ⟨_, _, Q, hPlane, hRadius, hTube, hFrame⟩ :=
        hTrData x r hr (hRTr x) side (trineNativeBoundaryMaslov side) f node hε
          ((τ x side f).transport node ε hε)
      exact ⟨Q,hPlane,hRadius,hTube,hFrame⟩)⟩
  refine ⟨W, And.intro ?_ ?_⟩
  · intro s
    refine ⟨UO s,hUO s,?_⟩
    intro c node ε hε
    have hCap : (O s).radius ≤ rDom s := (hO s).le.trans
      ((hRBoth s).trans (min_le_right _ _))
    simpa only [W, hO s] using hOrdDom s (O s) hCap c node ε hε
  · intro x
    refine ⟨K x,U x,hK x,hU x,hKU x,?_⟩
    intro side f node ε hε
    have hData' := hTrData x r hr (hRTr x) side (trineNativeBoundaryMaslov side) f node hε
      ((τ x side f).transport node ε hε)
    exact ⟨hData'.1,hData'.2.1⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_retainedJointOriginalDiscW_with_physical_domains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_retainedJointOriginalDiscW_with_physical_domains

end JainFirst.Unconditional.DiscNonlinear
