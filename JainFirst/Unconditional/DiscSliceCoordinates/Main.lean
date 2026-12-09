module

public import JainFirst.Unconditional.DiscSliceCoordinates.Inverse
public import JainFirst.Unconditional.DiscSliceCoordinates.EndCoordinates

/-!
# Nearby native strips in the original weighted disc-face source

This is the original action `collar-coverage--disc-slice-coordinates`.
One physical tolerance precedes all ordinary stages and original local-S
faces, all nodes, and the complete positive scale range at most one.
The original frame bound controls the supremum of coordinate values.
The actual first jets and original end estimates establish membership
in the original completed source. No small weighted source norm is
assumed or asserted, and the original packet, tube, weight, section and
compactified map are retained throughout.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscSliceCoordinates

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeBaseStage OrdinaryStage SelectedWeight DiscNonlinear DiscNonlinear.TrineFace
open NativeDiscFacePreglue

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ rate : ℝ}

local notation "OF" => (Dart E → EuclideanSpace ℝ (Fin 2))

/-- The full original coordinate action, with the supplied frame bound.
The single physical tolerance is chosen before every face and scale.
The returned state belongs to this preglue's actual conformal completion
and coordinate region and recovers the literal compactified native map. -/
theorem exists_joint_original_coordinates
    (W : RetainedJointOriginalDiscW P δ)
    (U : RetainedJointOriginalUniformFrames W) (hw : StageWeight G φ P δ)
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL) :
    ∃ η > (0 : ℝ),
      (∀ (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)
        (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        ∀ w : Strip (P.data s) c.1 c.1,
          dist w.map (ordinaryPreglue c.2.2 node hε) < η →
          let Q := W.ordinaryMeasured s c node ε hε
          ∃ b : FaceConformalW1p c.2.1 node ε δ Q.native.chart.planes,
            b ∈ Q.region ∧ Q.map b = w.map ∧
            ‖Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm b)‖ ≤
              U.bound * dist w.map (ordinaryPreglue c.2.2 node hε)) ∧
      (∀ (j : RetainedOriginalTrineDiscCarrier F aL)
        (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        ∀ w : Strip (F.data aL) j.1 j.1,
          dist w.map (TrineFace.preglue j.2.2 node hε) < η →
          let Q := W.trineMeasured j.1 j.2.1 j.2.2 node ε hε
          ∃ b : FaceConformalW1p j.2.1 node ε δ Q.native.chart.planes,
            b ∈ Q.region ∧ Q.map b = w.map ∧
            ‖Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm b)‖ ≤
              U.bound * dist w.map (TrineFace.preglue j.2.2 node hε)) := by
  obtain ⟨ηO, hηO, hInverseO⟩ := exists_ordinary_smooth_inverse_fields W U
  obtain ⟨ηT, hηT, hInverseT⟩ := exists_trine_smooth_inverse_fields W U
  obtain ⟨rB, hrB, hrBW, hBoundaryO, hBoundaryT⟩ :=
    DiscFaceBoundaryTraces.exists_joint_boundary_coordinates W U
  let η := min ηO (min ηT (rB / (U.bound + 1)))
  have hC : 0 < U.bound + 1 := by linarith [U.bound_pos]
  have hη : 0 < η := lt_min hηO (lt_min hηT (div_pos hrB hC))
  have hηO' : η ≤ ηO := min_le_left _ _
  have hηT' : η ≤ ηT := (min_le_right _ _).trans (min_le_left _ _)
  have hRadius {d : ℝ} (hd : 0 ≤ d) (hNear : d < η) : U.bound * d < rB := by
    have hd' : d < rB / (U.bound + 1) :=
      hNear.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hh := (lt_div_iff₀ hC).mp hd'
    nlinarith
  refine ⟨η, hη, ?_, ?_⟩
  · intro s c node ε hε hε₁ w hNear Q
    have hCentre : Q.native.tube.map 0 = ordinaryPreglue c.2.2 node hε := by
      rw [Q.native.map_eq]
      exact Q.native.centre_eq
    have hNearTube : dist w.map (Q.native.tube.map 0) < ηO := by
      rw [hCentre]
      exact hNear.trans_le hηO'
    obtain ⟨ξ, hSmooth, hξ⟩ := hInverseO s c node ε hε hε₁ w.map w.smooth hNearTube
    let r := U.bound * dist w.map (ordinaryPreglue c.2.2 node hε)
    have hr : 0 ≤ r := mul_nonneg U.bound_pos.le dist_nonneg
    have hrB' : r < rB := hRadius dist_nonneg hNear
    have hNativeRadius : Q.native.tube.radius = W.radius :=
      W.ordinaryMeasured_original_radius s c node ε hε
    have hrQ : r < Q.native.tube.radius := by
      rw [hNativeRadius]
      exact hrB'.trans hrBW
    have hValue (z : Point) (hz : z ∈ Floer.closedStrip) : ‖ξ z‖ ≤ r := by
      calc
        ‖ξ z‖ ≤ U.bound * dist w.map (Q.native.tube.map 0) := (hξ z hz).2.2
        _ = r := by rw [hCentre]
    have hBall (z : Point) (hz : z ∈ Floer.closedStrip) :
        ξ z ∈ ball (0 : OF) Q.native.tube.radius :=
      mem_ball_zero_iff.mpr ((hValue z hz).trans_lt hrQ)
    have hTube (z : Point) (hz : z ∈ Floer.closedStrip) :
        Q.native.tube.tube (z, ξ z) = stripMap w.map z := (hξ z hz).2.1
    have hTrace (side : Bool) (t : ℝ) :
        ξ (t, if side then 1 else 0) ∈ Q.native.chart.planes side t := by
      let z : Point := (t, if side then 1 else 0)
      have hz : z ∈ Floer.closedStrip := by cases side <;> norm_num [z, Floer.closedStrip]
      apply ((hBoundaryO s c node ε hε side t).trace_iff (ξ z)
        (mem_ball_zero_iff.mpr ((hValue z hz).trans_lt hrB'))).mp
      rw [hTube z hz]
      have hh := StageRegularity.mixedStageCompatibleCoreMap_map_mem_boundaryBrane φ
        (MixedStageCompatibleCoreMap.ofStrip G w) side (stripParameter t)
      cases side <;>
        simpa [z, stripMap, projIcc_of_mem, MixedStageCompatibleCoreMap.ofStrip] using hh
    obtain ⟨γ, hγ, C, R, _, _, hDecay⟩ :=
      ordinary_coordinate_firstJet_decay W hw hPacket s c node ε hε w ξ hBall hTube
    obtain ⟨b, hb, hMap, _, hNorm⟩ := exists_conformal_state_of_exp_decay
      Q w.map hγ hr hrQ ξ hSmooth
      (fun t ↦ ⟨by simpa using hTrace false t, by simpa using hTrace true t⟩)
      hValue hDecay hTube
    exact ⟨b, hb, hMap, hNorm⟩
  · intro j node ε hε hε₁ w hNear Q
    have hCentre : Q.native.tube.map 0 = TrineFace.preglue j.2.2 node hε := by
      rw [Q.native.map_eq]
      exact Q.native.centre_eq
    have hNearTube : dist w.map (Q.native.tube.map 0) < ηT := by
      rw [hCentre]
      exact hNear.trans_le hηT'
    obtain ⟨ξ, hSmooth, hξ⟩ := hInverseT j node ε hε hε₁ w.map w.smooth hNearTube
    let r := U.bound * dist w.map (TrineFace.preglue j.2.2 node hε)
    have hr : 0 ≤ r := mul_nonneg U.bound_pos.le dist_nonneg
    have hrB' : r < rB := hRadius dist_nonneg hNear
    have hNativeRadius : Q.native.tube.radius = W.radius :=
      W.trineMeasured_original_radius j.1 j.2.1 j.2.2 node ε hε
    have hrQ : r < Q.native.tube.radius := by
      rw [hNativeRadius]
      exact hrB'.trans hrBW
    have hValue (z : Point) (hz : z ∈ Floer.closedStrip) : ‖ξ z‖ ≤ r := by
      calc
        ‖ξ z‖ ≤ U.bound * dist w.map (Q.native.tube.map 0) := (hξ z hz).2.2
        _ = r := by rw [hCentre]
    have hBall (z : Point) (hz : z ∈ Floer.closedStrip) :
        ξ z ∈ ball (0 : TrineArcFibre) Q.native.tube.radius :=
      mem_ball_zero_iff.mpr ((hValue z hz).trans_lt hrQ)
    have hTube (z : Point) (hz : z ∈ Floer.closedStrip) :
        Q.native.tube.tube (z, ξ z) = stripMap w.map z := (hξ z hz).2.1
    have hTrace (side : Bool) (t : ℝ) :
        ξ (t, if side then 1 else 0) ∈ Q.native.chart.planes side t := by
      let z : Point := (t, if side then 1 else 0)
      have hz : z ∈ Floer.closedStrip := by cases side <;> norm_num [z, Floer.closedStrip]
      apply ((hBoundaryT j.1 j.2.1 j.2.2 node ε hε side t).trace_iff (ξ z)
        (mem_ball_zero_iff.mpr ((hValue z hz).trans_lt hrB'))).mp
      rw [hTube z hz]
      cases side
      · simpa [z, trineArcBrane_support, stripMap, stripLabels, projIcc_of_mem]
          using w.atLower (stripParameter t)
      · simpa [z, trineArcBrane_support, stripMap, stripLabels, projIcc_of_mem]
          using w.atUpper (stripParameter t)
    obtain ⟨γ, hγ, C, R, _, _, hDecay⟩ :=
      trine_coordinate_firstJet_decay W hPacket j node ε hε w ξ hBall hTube
    obtain ⟨b, hb, hMap, _, hNorm⟩ := exists_conformal_state_of_exp_decay
      Q w.map hγ hr hrQ ξ hSmooth
      (fun t ↦ ⟨by simpa using hTrace false t, by simpa using hTrace true t⟩)
      hValue hDecay hTube
    exact ⟨b, hb, hMap, hNorm⟩

end JainFirst.Unconditional.DiscSliceCoordinates
