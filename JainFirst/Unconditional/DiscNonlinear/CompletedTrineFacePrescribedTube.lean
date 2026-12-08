module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceTube
public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! The original trine local-S spatial tube constructed directly on a
specified common physical radius, with the *given* genuine uniform
vertical geometry. This is the literal original compact tube and a
newly realized section does not choose a smaller row-by-row radius. -/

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

variable (f : C(ChordInterval × ChordInterval, TrineProduct))
  (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₃ ∞ (stripMap f) closedStrip)
  (hEdge : ∀ side s, f (trineSpatialEdge side s) ∈ (trineArcBrane side).support)
  (T : StripProductTransport (trineSpatialIndexedMap f))

local notation "Planes" => trineSpatialPlanes f T hEdge

include hf in
/-- The actual weighted spatial tube in the original frame, with both boundary
plane identities on the full region and uniform inverse-frame norm bounds.
No regularity, Hamiltonian normal form, or Fredholm index hypothesis is used. -/
theorem exists_completedTrineFaceTube_at_prescribed_radius
    (δ : ℝ) (hδ : 0 ≤ δ)
    (r C : ℝ) (hr : 0 < r)
    (hInj : ∀ q : Square, InjOn (fun v ↦ trineSpatialCompactTube f T (q,v)) (ball 0 r))
    (e₀ : ∀ (q : Square) v, v ∈ ball (0:Fibre) r →
      Fibre ≃L[ℝ] TangentSpace I₃ (trineSpatialCompactTube f T (q,v)))
    (heD : ∀ q v (hv : v ∈ ball 0 r), (e₀ q v hv).toContinuousLinearMap =
      mfderiv 𝓘(ℝ,Fibre) I₃ (fun a ↦ trineSpatialCompactTube f T (q,a)) v)
    (hNorm : ∀ q v (hv : v ∈ ball 0 r) w,
      ‖tangentSpaceCastModel I₃ (trineSpatialCompactTube f T (q,v)) (e₀ q v hv w)‖ ≤ C * ‖w‖ ∧
      ‖w‖ ≤ C * ‖tangentSpaceCastModel I₃ (trineSpatialCompactTube f T (q,v)) (e₀ q v hv w)‖) :
    ∃ S : SpatialStripTube I₃ (M := TrineProduct) δ Planes,
      S.radius = r ∧
      S.compactTube = trineSpatialCompactTube f T ∧
      S.map 0 = f ∧
      (∀ b t, S.map b (chordStart, t) = f (chordStart, t) ∧
        S.map b (chordFinish, t) = f (chordFinish, t)) ∧
      (∀ b ∈ S.region, ∀ (side : Bool) (s : ℝ)
        (v : TangentSpace I₃ (stripMap (S.map b) (s, if side then 1 else 0))),
        S.frame b (s, if side then 1 else 0) v ∈ Planes side s ↔
          (trineArcBrane side).TangentAt (stripMap (S.map b) (s, if side then 1 else 0)) v) ∧
      ∀ b ∈ S.region, ∀ w ∈ closedStrip,
        ∀ v : TangentSpace I₃ (stripMap (S.map b) w),
          ‖S.frame b w v‖ ≤ C * ‖tangentSpaceCastModel I₃ (stripMap (S.map b) w) v‖ ∧
          ‖tangentSpaceCastModel I₃ (stripMap (S.map b) w) v‖ ≤ C * ‖S.frame b w v‖ := by
  obtain ⟨value, hvalue, hSide⟩ := exists_growingStrip_vanishingRepresentative δ hδ Planes
  let K := trineSpatialCompactTube f T
  let F (z : Point × Fibre) := K ((stripParameter z.1.1, chordParameter z.1.2), z.2)
  let S : SpatialStripTube I₃ (M := TrineProduct) δ Planes :=
    { value := value
      value_smooth := hvalue
      radius := r
      radius_pos := hr
      tube := F
      compactTube := K
      compactTube_continuous := (continuous_trineSpatialCompactTube f T).continuousOn
      compactTube_pullback := fun _ _ ↦ rfl
      tube_smooth := (contMDiffOn_trineSpatialCompactTube_pullback f T hf).mono
        (fun _ hz ↦ ⟨hz.1, mem_univ _⟩)
      tube_injective := fun z ↦ (hInj (stripParameter z.1, chordParameter z.2))
      tube_frame := fun z v hv ↦ (e₀ (stripParameter z.1, chordParameter z.2) v hv).symm
      tube_frame_symm := fun z v hv a ↦
        DFunLike.congr_fun (heD (stripParameter z.1, chordParameter z.2) v (hv)) a }
  refine ⟨S, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · apply ContinuousMap.ext
    intro q
    exact (S.map_zero q).trans (trineSpatialCompactTube_zero f T q)
  · intro b t
    exact ⟨(S.map_at_start b t).trans (trineSpatialCompactTube_zero f T (chordStart, t)),
      (S.map_at_finish b t).trans (trineSpatialCompactTube_zero f T (chordFinish, t))⟩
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
      exact trineSpatialCompactTube_boundary f T hEdge side s z hz.1
    have ha : a ∈ Planes side s := hSide b side s
    have hBall : a ∈ ball (0 : Fibre) r := S.value_ball hb ⟨w, hw⟩
    have hFrame : (S.frame b w : Fibre ≃L[ℝ] Fibre) = (e₀ q a hBall).symm :=
      S.frame_eq_tubeFrame hb hw
    have hVal : stripMap (S.map b) w = K (q, a) := S.stripMap_eq_tube hb hw
    have hFibre := trineArcSpatialFiber_tangentAt side (fun z ↦ K (q, z)) (Planes side s) r
      (contMDiff_trineSpatialCompactTube_fibre f T q).contMDiffOn hSupport
      (trineSpatialPlanes_finrank f T hEdge side s)
      ha hBall (e₀ q a hBall) (heD q a (hBall)) (show Fibre from v)
    exact (congrArg (fun E : Fibre ≃L[ℝ] Fibre ↦ E (show Fibre from v) ∈ Planes side s)
      hFrame).to_iff.trans (hFibre.trans
        (congrArg (fun x : TrineProduct ↦ (trineArcBrane side).TangentAt x (show Fibre from v)) hVal.symm).to_iff)
  · intro b hb w hw v
    let q : Square := (stripParameter w.1, chordParameter w.2)
    let a := S.value b ⟨w, hw⟩
    have hBall : a ∈ ball (0 : Fibre) r := S.value_ball hb ⟨w, hw⟩
    let L : Fibre ≃L[ℝ] Fibre := S.frame b w
    let E : Fibre ≃L[ℝ] Fibre := e₀ q a hBall
    let v₀ : Fibre := v
    have hFrame : L = E.symm := S.frame_eq_tubeFrame hb hw
    change ‖L v₀‖ ≤ C * ‖v₀‖ ∧ ‖v₀‖ ≤ C * ‖L v₀‖
    rw [hFrame]
    have h := hNorm q a (hBall) (E.symm v₀)
    change ‖E (E.symm v₀)‖ ≤ _ ∧ _ ≤ C * ‖E (E.symm v₀)‖ at h
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact ⟨h.2, h.1⟩

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_completedTrineFaceTube_at_prescribed_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_completedTrineFaceTube_at_prescribed_radius
