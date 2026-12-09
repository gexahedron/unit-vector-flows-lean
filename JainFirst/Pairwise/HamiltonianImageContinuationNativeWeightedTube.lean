module

public import JainFirst.Pairwise.TrineSpatialCompactTubeChart
public import JainFirst.Floer.ContinuationCore
public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# A literal native weighted tube for the fixed trine/equator continuation pair

The tube is built around the actual compactified continuation map and its
two curved native boundary supports. There is no assumption that the
continuation datum, its solution, or either of its full chord faces is
length independent.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

variable {D : ContinuationData trineProductForm} {input output : C(ChordInterval, TrineProduct)}
  (u : ContinuationStrip D (fun _ ↦ globalTrine) (fun _ ↦ globalEquators) input output)

/-- The selected continuation map is on the original brane at each actual boundary point. -/
theorem trineSpatialContinuationEdges (side : Bool) (s : ℝ) :
    u.map (trineSpatialEdge side s) ∈ (trineArcBrane side).support := by
  rw [trineArcBrane_support]
  cases side
  · exact u.atLower (stripParameter s)
  · exact u.atUpper (stripParameter s)

/-- Choose exact rotation transport for the unmodified compactified strip. -/
def trineSpatialContinuationTransport : StripProductTransport (trineSpatialIndexedMap u.map) :=
  Classical.choice (exists_trineSpatialTransport u.map u.smooth)

variable (T : StripProductTransport (trineSpatialIndexedMap u.map))
local notation "Planes" => trineSpatialPlanes u.map T (trineSpatialContinuationEdges u)

/-- The actual weighted spatial tube in the original frame, with both boundary
plane identities on the full region and uniform inverse-frame norm bounds.
No regularity, Hamiltonian normal form, or Fredholm index hypothesis is used. -/
theorem exists_trineSpatialContinuationTube (δ : ℝ) (hδ : 0 ≤ δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : SpatialStripTube I₃ (M := TrineProduct) δ Planes,
      S.radius ≤ ε ∧
      S.compactTube = trineSpatialCompactTube u.map T ∧
      S.map 0 = u.map ∧
      (∀ b t, S.map b (chordStart, t) = u.map (chordStart, t) ∧
        S.map b (chordFinish, t) = u.map (chordFinish, t)) ∧
      (∀ b ∈ S.region, ∀ (side : Bool) (s : ℝ)
        (v : TangentSpace I₃ (stripMap (S.map b) (s, if side then 1 else 0))),
        S.frame b (s, if side then 1 else 0) v ∈ Planes side s ↔
          (trineArcBrane side).TangentAt (stripMap (S.map b) (s, if side then 1 else 0)) v) ∧
      ∃ C > (0 : ℝ), ∀ b ∈ S.region, ∀ w ∈ closedStrip,
        ∀ v : TangentSpace I₃ (stripMap (S.map b) w),
          ‖S.frame b w v‖ ≤ C * ‖tangentSpaceCastModel I₃ (stripMap (S.map b) w) v‖ ∧
          ‖tangentSpaceCastModel I₃ (stripMap (S.map b) w) v‖ ≤ C * ‖S.frame b w v‖ := by
  obtain ⟨r₀, C, hr₀, hC, hInj, e₀, heD, hNorm⟩ := exists_trineSpatialCompactTube_radius u.map T
  let r := min r₀ ε
  have hr : 0 < r := lt_min hr₀ hε
  have hsub : ball (0 : Fibre) r ⊆ ball 0 r₀ := ball_subset_ball (min_le_left _ _)
  let e (q : Square) (v : Fibre) (hv : v ∈ ball 0 r) := e₀ q v (hsub hv)
  obtain ⟨value, hvalue, hSide⟩ := exists_growingStrip_vanishingRepresentative δ hδ Planes
  let K := trineSpatialCompactTube u.map T
  let F (z : Point × Fibre) := K ((stripParameter z.1.1, chordParameter z.1.2), z.2)
  let S : SpatialStripTube I₃ (M := TrineProduct) δ Planes :=
    { value := value
      value_smooth := hvalue
      radius := r
      radius_pos := hr
      tube := F
      compactTube := K
      compactTube_continuous := (continuous_trineSpatialCompactTube u.map T).continuousOn
      compactTube_pullback := fun _ _ ↦ rfl
      tube_smooth := (contMDiffOn_trineSpatialCompactTube_pullback u.map T u.smooth).mono
        (fun _ hz ↦ ⟨hz.1, mem_univ _⟩)
      tube_injective := fun z ↦ (hInj (stripParameter z.1, chordParameter z.2)).mono hsub
      tube_frame := fun z v hv ↦ (e (stripParameter z.1, chordParameter z.2) v hv).symm
      tube_frame_symm := fun z v hv a ↦
        DFunLike.congr_fun (heD (stripParameter z.1, chordParameter z.2) v (hsub hv)) a }
  refine ⟨S, min_le_right _ _, rfl, ?_, ?_, ?_, C, hC, ?_⟩
  · apply ContinuousMap.ext
    intro q
    exact (S.map_zero q).trans (trineSpatialCompactTube_zero u.map T q)
  · intro b t
    exact ⟨(S.map_at_start b t).trans (trineSpatialCompactTube_zero u.map T (chordStart, t)),
      (S.map_at_finish b t).trans (trineSpatialCompactTube_zero u.map T (chordFinish, t))⟩
  · intro b hb side s v
    let w : Point := (s, if side then 1 else 0)
    have hw : w ∈ closedStrip := by cases side <;> simp [w, closedStrip]
    let q : Square := (stripParameter w.1, chordParameter w.2)
    have hq : q = trineSpatialEdge side s := by
      refine Prod.ext rfl ?_
      apply Subtype.ext
      cases side
      · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 by norm_num))
      · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Icc 0 1 by norm_num))
    let a := S.value b ⟨w, hw⟩
    have hSupport : ∀ v ∈ (Planes side s : Set Fibre) ∩ ball 0 r,
        K (q, v) ∈ stripLabels globalTrine globalEquators side := by
      intro z hz
      rw [hq]
      exact trineSpatialCompactTube_boundary u.map T (trineSpatialContinuationEdges u) side s z hz.1
    have ha : a ∈ Planes side s := hSide b side s
    have hBall : a ∈ ball (0 : Fibre) r := S.value_ball hb ⟨w, hw⟩
    have hFrame : (S.frame b w : Fibre ≃L[ℝ] Fibre) = (e q a hBall).symm :=
      S.frame_eq_tubeFrame hb hw
    have hVal : stripMap (S.map b) w = K (q, a) := S.stripMap_eq_tube hb hw
    have hFibre := trineArcSpatialFiber_tangentAt side (fun z ↦ K (q, z)) (Planes side s) r
      (contMDiff_trineSpatialCompactTube_fibre u.map T q).contMDiffOn hSupport
      (trineSpatialPlanes_finrank u.map T (trineSpatialContinuationEdges u) side s)
      ha hBall (e q a hBall) (heD q a (hsub hBall)) (show Fibre from v)
    exact (congrArg (fun E : Fibre ≃L[ℝ] Fibre ↦ E (show Fibre from v) ∈ Planes side s)
      hFrame).to_iff.trans (hFibre.trans
        (congrArg (fun x : TrineProduct ↦ (trineArcBrane side).TangentAt x (show Fibre from v)) hVal.symm).to_iff)
  · intro b hb w hw v
    let q : Square := (stripParameter w.1, chordParameter w.2)
    let a := S.value b ⟨w, hw⟩
    have hBall : a ∈ ball (0 : Fibre) r := S.value_ball hb ⟨w, hw⟩
    let L : Fibre ≃L[ℝ] Fibre := S.frame b w
    let E : Fibre ≃L[ℝ] Fibre := e q a hBall
    let v₀ : Fibre := v
    have hFrame : L = E.symm := S.frame_eq_tubeFrame hb hw
    change ‖L v₀‖ ≤ C * ‖v₀‖ ∧ ‖v₀‖ ≤ C * ‖L v₀‖
    rw [hFrame]
    have h := hNorm q a (hsub hBall) (E.symm v₀)
    change ‖E (E.symm v₀)‖ ≤ _ ∧ _ ≤ C * ‖E (E.symm v₀)‖ at h
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact ⟨h.2, h.1⟩

end JainFirst.Pairwise.TrineAmbient
