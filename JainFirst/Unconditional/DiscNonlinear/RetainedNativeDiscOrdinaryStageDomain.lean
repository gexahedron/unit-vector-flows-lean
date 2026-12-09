module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscOrdinaryStageRows
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscUniformMidpointCoeffDomain

/-! Original ordinary coefficient-domain control selected before the
actual W is fixed. It applies to that very W's chosen transports below
the common cap, without replacing any chart inside W. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {s : Finset E} {δ : ℝ}

local notation "D" => Dart E
local notation "Aₓ" => retainedNativeDiscAxes G φ axes εL s
local notation "C" => RetainedOrdinaryDiscCarrier P s
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Features" => (ℝ × ((D → Fin 3 → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ)))

/-- One family of genuine coefficient neighbourhoods before all nodes
and scales, with a common positive cap for the full original stage.
At this prescribed radius, the claim is about the caller's very W. -/
theorem exists_retainedOrdinaryStageFaceDomain_below_cap (hw : StageWeight G φ P δ) :
    ∃ (U : C → Set Features) (cap : ℝ), 0 < cap ∧
      (∀ c, IsOpen (U c)) ∧
      ∀ W : RetainedOrdinaryStageFaceRows P s δ, W.radius ≤ cap →
        ∀ (c : C) (node ε : ℝ) (hε : 0 < ε),
          let m := ordinaryDiscFaceCore c.2.2 node hε
          let T := (W.frames c).transport node ε hε
          range (mixedStageCompatibleCoreSpatialFeatures G Aₓ m T) ⊆ U c ∧
          U c ×ˢ ball (0 : Fibre) W.radius ⊆ mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₓ m := by
  have := finite_retainedOrdinaryDiscCarrier P s
  have hData (c : C) :=
    exists_nativeDiscMidpoint_common_coefficientDomain G φ Aₓ
      (ordinaryDiscFaceCore c.2.2 0 (one_pos : (0 : ℝ) < 1))
  choose U r hU hr hDom using hData
  obtain ⟨cap, hcap, hLe⟩ := exists_finite_retainedDisc_common_radius one_pos r hr
  refine ⟨U,cap,hcap,hU,fun W hW c node ε hε ↦ ?_⟩
  let m := ordinaryDiscFaceCore c.2.2 node hε
  have hH := retainedNativeDiscAxes_hamiltonian hw c.1
  have hBase := ordinaryDiscFace_straightened_transport_midpoint c.2.2 hH 0
    (one_pos : (0 : ℝ) < 1)
  have hNew := ordinaryDiscFace_straightened_transport_midpoint c.2.2 hH node hε
  obtain ⟨hRange,hProd⟩ := hDom c m (hBase.trans hNew.symm) ((W.frames c).transport node ε hε)
  exact ⟨hRange,fun _ hz ↦ hProd ⟨hz.1,ball_subset_ball (hW.trans (hLe c)) hz.2⟩⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_retainedOrdinaryStageFaceDomain_below_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_retainedOrdinaryStageFaceDomain_below_cap

end JainFirst.Unconditional.DiscNonlinear
