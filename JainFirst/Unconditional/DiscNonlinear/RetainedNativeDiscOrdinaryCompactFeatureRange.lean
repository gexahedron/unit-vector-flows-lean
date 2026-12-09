module
public import JainFirst.Unconditional.DiscNonlinear.OrdinaryDiscUnwoundScaledFeatures
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscOrdinaryActualTransportChoice
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalBounds
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscCompactScaledFeatureFolder

/-! The original selected ordinary transports produce one actual compact
scaled-feature range before the node and gluing scale. -/

@[expose] public noncomputable section
open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise
open OrdinaryStage DiscResidual SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset E} {x : mixedStageChord G (P.data s) s} {upper : Bool}

local notation "Point" => (ℝ × ℝ)
local notation "Aₛ" => retainedNativeDiscAxes G φ axes εL s
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Input" => NativeDiscScaledSpatialInput E

variable (b : OrdinaryFaceFibre G φ P s x upper) (W : RetainedOrdinaryDiscActualTransport b)

/-- All actual ordinary rows of the same original face and chosen field
use one compact coefficient domain, including all positive ε≤1,
all attachment nodes, and values in one prescribed small fibre ball. -/
theorem exists_retainedOrdinaryDisc_actual_scaledFeature_compact
    {δ : ℝ} (hδ : StageWeight G φ P δ) :
    ∃ (r : ℝ) (K : Set Input), 0 < r ∧ IsCompact K ∧
      ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        K ⊆ nativeDiscScaledSpatialPrimary (E := E) ⁻¹'
          mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₛ (ordinaryDiscFaceCore b node hε) ∧
        ∀ z ∈ Floer.closedStrip, ∀ v : Fibre, ‖v‖ ≤ r →
          let j : Jets := mixedStageCompatibleCoreSpatialJetAt G Aₛ (ordinaryDiscFaceCore b node hε)
            (W.transport node ε hε) z
          let a := faceSourceFactor upper node ε z
          (((j.1,(a • j.2.1,a • j.2.2)),a),v) ∈ K := by
  have hH := retainedNativeDiscAxes_hamiltonian hδ x
  obtain ⟨B, -, hJets⟩ := exists_ordinaryDisc_actual_scaled_feature_derivative b hH
    W.fixedLift W.fixedLift_smooth
  let m₀ := ordinaryDiscFaceCore b 0 (one_pos : (0:ℝ)<1)
  have hMid₀ := ordinaryDiscFace_straightened_transport_midpoint b hH 0 (one_pos : (0:ℝ)<1)
  obtain ⟨r, K, hr, hComp, hDomain, hMem⟩ :=
    exists_nativeDisc_common_scaledFeature_compact_domain G φ Aₛ m₀ B
  refine ⟨r, K, hr, hComp, fun node ε hε hε₁ ↦ ?_⟩
  let m := ordinaryDiscFaceCore b node hε
  let T := W.transport node ε hε
  have hMid := hMid₀.trans (ordinaryDiscFace_straightened_transport_midpoint b hH node hε).symm
  refine ⟨hDomain m hMid, fun z hz v hv ↦ ?_⟩
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G Aₛ m T
  let a := scaleFactor ε (sideCoordinate upper node z)
  let D := fderivWithin ℝ χ Floer.closedStrip z
  have ha : 0 < a := scaleFactor_pos hε _
  have hB : a * ‖D‖ ≤ B := hJets node ε hε hε₁ T (W.matrix_readback node ε hε) z hz
  have hD (e : Point) (he : ‖e‖ = 1) : ‖a • D e‖ ≤ B := by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left
      (by simpa only [he, mul_one] using D.le_opNorm e) ha.le).trans hB
  have hs : ‖((1,0) : Point)‖ = 1 := by norm_num [Prod.norm_def]
  have ht : ‖((0,1) : Point)‖ = 1 := by norm_num [Prod.norm_def]
  have hTa : a ∈ Icc 0 1 := ⟨ha.le, scaleFactor_le_one ε _⟩
  change (((χ z,(a • D (1,0),a • D (0,1))),a),v) ∈ K
  exact hMem m hMid T (stripParameter z.1, chordParameter z.2)
    (a • D (1,0)) (a • D (0,1)) a v (hD _ hs) (hD _ ht) hTa hv

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_retainedOrdinaryDisc_actual_scaledFeature_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_retainedOrdinaryDisc_actual_scaledFeature_compact

end JainFirst.Unconditional.DiscNonlinear
