module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceBackground
import JainFirst.Pairwise.OrdinaryStagePreglueRawBackground
import JainFirst.Pairwise.MixedStageRelativeCoreTransportCertificate

/-! The original coefficient background before choosing a native tube radius. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.OrdinaryStagePreglue
open OrdinaryStage

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 95000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset E} {x : mixedStageChord G (P.data s) s} {upper : Bool}

local notation "Point" => (ℝ × ℝ)

local notation "D" => Dart E
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Floer.closedStrip
local notation "Jets" => RoundGraphSpatialJetFeatures E

/-- The same exact native background, separated from any choice of
spatial tube or fibre radius. -/
theorem exists_ordinaryDisc_native_background
    {readAxes : D → Vec3}
    (hH : (P.data s).hamiltonian = (mixedStageRoundData readAxes).hamiltonian)
    (a : OrdinaryFaceFibre G φ P s x upper) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (T : StripProductTransport ((ordinaryDiscFaceCore a node hε).straightened readAxes)) :
    ∃ bg : Point →ᵇ Jets,
      closure (range bg) ⊆ Prod.fst ⁻¹' range
        (mixedStageCompatibleCoreSpatialFeatures G readAxes (ordinaryDiscFaceCore a node hε) T) ∧
      ∀ z ∈ S, bg z = mixedStageCompatibleCoreSpatialJetAt G readAxes (ordinaryDiscFaceCore a node hε) T z := by
  let m := ordinaryDiscFaceCore a node hε
  let q := m.straightened readAxes
  have hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate q d) (T.coords d).matrix :=
    T.certifiedTails_of_constantEnds (fun _ : Bool ↦ x.val chordStart)
      (ordinaryDiscFaceCore_straightened_end hH a node hε)
  have hEnd (positive : Bool) : ∃ v : Dart E → UnitSphere,
      (∀ t, q (if positive = true then chordFinish else chordStart, t) = v) ∧
      ∀ d : Dart E, ∃ B > (0 : ℝ),
        ∀ᶠ u in (if positive = true then atTop else atBot), ∀ t ∈ Width,
          DifferentiableWithinAt ℝ (fun z : Point ↦ ofLp (stripMap q z d : Vec3)) S (u, t) ∧
          ‖ofLp (stripMap q (u, t) d : Vec3) - ofLp (v d : Vec3)‖ +
            ‖fderivWithin ℝ (fun z : Point ↦ ofLp (stripMap q z d : Vec3)) S (u, t)‖ ≤
                B * Real.exp (-(1 : ℝ) * |u|) := by
    refine ⟨x.val chordStart, ordinaryDiscFaceCore_straightened_end hH a node hε positive,
      fun d ↦ ⟨1, one_pos, ?_⟩⟩
    filter_upwards [ordinary_disc_face_constant_raw_tails hH a node hε d positive] with u hu t ht
    obtain ⟨hv, hD, hZ⟩ := hu t ht
    change ofLp (stripMap q (u, t) d : Vec3) = ofLp (x.val chordStart d : Vec3) at hv
    change fderivWithin ℝ (fun z : Point ↦ ofLp (stripMap q z d : Vec3)) S (u, t) = 0 at hZ
    refine ⟨hD, ?_⟩
    simp only [hv, hZ, sub_self, norm_zero, zero_add]
    exact mul_nonneg zero_le_one (Real.exp_nonneg _)
  exact exists_jetBackground_of_raw_tails G readAxes m T hCert one_pos hEnd


/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_ordinaryDisc_native_background' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_ordinaryDisc_native_background

end JainFirst.Unconditional.DiscNonlinear
