module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.NativeInterface.V2.Application
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! The existing native spatial tube construction on a prescribed fibre
ball, retaining the exact original inverse frame and two-sided bounds. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2
open _root_.JainFirst.Pairwise

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
variable (axes : Dart E → Vec3)
local notation "A" => mixedStageRoundData axes
variable {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)

local notation "U" => u.straightened axes
local notation "B" side:max => mixedStageBoundaryBrane G φ stage side

variable (T : StripProductTransport (u.straightened axes))
local notation "Planes" => mixedStageCompatibleCoreSpatialPlanes G φ axes u T

/-- Realize the literal ordinary tube on exactly the given positive
radius. The inputs are the original finite-dimensional fibre estimates,
not a presumed global analytic or inverse theorem. -/
theorem exists_nativeDiscSpatialTube_with_exact_radius (δ : ℝ) (hδ : 0 ≤ δ)
    (r C : ℝ) (hr : 0 < r)
    (hInj : ∀ q : Square, InjOn (fun v : Fibre ↦
      mixedStageCompatibleCoreSpatialCompactTube G φ axes u T (q, v)) (ball 0 r))
    (e : ∀ (q : Square) v, v ∈ ball (0 : Fibre) r →
      Fibre ≃L[ℝ] TangentSpace Iₛ
        (mixedStageCompatibleCoreSpatialCompactTube G φ axes u T (q, v)))
    (heD : ∀ q v (hv : v ∈ ball 0 r), (e q v hv).toContinuousLinearMap =
        mfderiv 𝓘(ℝ, Fibre) Iₛ (fun y ↦
          mixedStageCompatibleCoreSpatialCompactTube G φ axes u T (q, y)) v)
    (hNorm : ∀ q v (hv : v ∈ ball 0 r) (w : Fibre),
        ‖tangentSpaceCastModel Iₛ (mixedStageCompatibleCoreSpatialCompactTube G φ axes u T (q, v))
          (e q v hv w)‖ ≤ C * ‖w‖ ∧
        ‖w‖ ≤ C * ‖tangentSpaceCastModel Iₛ
          (mixedStageCompatibleCoreSpatialCompactTube G φ axes u T (q, v)) (e q v hv w)‖) :
    ∃ S : SpatialStripTube Iₛ (M := P) δ Planes,
      S.radius = r ∧
      S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes u T ∧
      S.map 0 = u.map ∧
      (∀ b, ∀ t, S.map b (chordStart, t) = u.map (chordStart, t) ∧
        S.map b (chordFinish, t) = u.map (chordFinish, t)) ∧
      (∀ b ∈ S.region, ∀ (side : Bool) (s : ℝ)
        (v : TangentSpace Iₛ (stripMap (S.map b) (s, if side then 1 else 0))),
        S.frame b (s, if side then 1 else 0) v ∈ Planes side s ↔
          ((B side)).TangentAt
            (stripMap (S.map b) (s, if side then 1 else 0)) v) ∧
      ∀ b ∈ S.region, ∀ w ∈ closedStrip,
        ∀ v : TangentSpace Iₛ (stripMap (S.map b) w),
          ‖S.frame b w v‖ ≤ C * ‖tangentSpaceCastModel Iₛ (stripMap (S.map b) w) v‖ ∧
          ‖tangentSpaceCastModel Iₛ (stripMap (S.map b) w) v‖ ≤ C * ‖S.frame b w v‖ := by
  obtain ⟨value, hvalue, hSide⟩ := exists_growingStrip_vanishingRepresentative δ hδ Planes
  let K := mixedStageCompatibleCoreSpatialCompactTube G φ axes u T
  let F (q : Point × Fibre) := K ((stripParameter q.1.1, chordParameter q.1.2), q.2)
  let S : SpatialStripTube Iₛ (M := P) δ Planes :=
    { value := value
      value_smooth := hvalue
      radius := r
      radius_pos := hr
      tube := F
      compactTube := K
      compactTube_continuous := (continuous_mixedStageCompatibleCoreSpatialCompactTube G φ axes u T).continuousOn
      compactTube_pullback := fun _ _ ↦ rfl
      tube_smooth := (contMDiffOn_mixedStageCompatibleCoreSpatialCompactTube_pullback G φ axes u T).mono
        (fun _ h ↦ ⟨h.1, mem_univ _⟩)
      tube_injective := fun z ↦ hInj (stripParameter z.1, chordParameter z.2)
      tube_frame := fun z v hv ↦ (e (stripParameter z.1, chordParameter z.2) v hv).symm
      tube_frame_symm := fun z v hv a ↦
        DFunLike.congr_fun (heD (stripParameter z.1, chordParameter z.2) v hv) a }
  refine ⟨S, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · apply ContinuousMap.ext
    intro q
    exact (S.map_zero q).trans (mixedStageCompatibleCoreSpatialCompactTube_zero G φ axes u T q)
  · intro b t
    exact ⟨(S.map_at_start b t).trans (mixedStageCompatibleCoreSpatialCompactTube_zero G φ axes u T (chordStart, t)),
      (S.map_at_finish b t).trans (mixedStageCompatibleCoreSpatialCompactTube_zero G φ axes u T (chordFinish, t))⟩
  · intro b hb side s v
    let w : Point := (s, if side then 1 else 0)
    have hw : w ∈ closedStrip := by cases side <;> simp [w, closedStrip]
    let q : Square := (stripParameter w.1, chordParameter w.2)
    have hq : q = (stripParameter s, if side then chordFinish else chordStart) := by
      refine Prod.ext ?_ ?_
      · rfl
      · apply Subtype.ext
        cases side
        · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 by norm_num))
        · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Icc 0 1 by norm_num))
    let a := S.value b ⟨w, hw⟩
    let Z := B side
    have hZ := mixedStageBoundaryBrane_valid G φ stage side
    let : IsManifold Z.model ∞ Z.carrier := hZ.1
    let : Z.model.Boundaryless := mixedStageBoundaryBrane_boundaryless G φ stage side
    have hSupport : ∀ v ∈ (Planes side s : Set Fibre) ∩ ball 0 r, K (q, v) ∈ Z.support := by
      intro z hz
      rw [hq]
      exact mixedStageCompatibleCoreSpatialCompactTube_boundary G φ axes u T side s z hz.1
    have ha : a ∈ Planes side s := hSide b side s
    have hBall : a ∈ ball (0 : Fibre) r := S.value_ball hb ⟨w, hw⟩
    have hFrame : (S.frame b w : Fibre ≃L[ℝ] Fibre) = (e q a hBall).symm :=
      S.frame_eq_tubeFrame hb hw
    have hVal : stripMap (S.map b) w = K (q, a) := S.stripMap_eq_tube hb hw
    have hFibre := spatialFiberBoundary_tangentAt Z hZ.2.1.isSmoothEmbedding
      (fun z ↦ K (q, z)) (Planes side s) r
      (contMDiff_mixedStageCompatibleCoreSpatialCompactTube_fiber G φ axes u T q).contMDiffOn hSupport
      (mixedStageCompatibleCoreSpatialPlanes_finrank G φ axes u T side s) ha hBall (e q a hBall) (heD q a hBall)
      (show Fibre from v)
    exact (congrArg (fun C : Fibre ≃L[ℝ] Fibre ↦ C (show Fibre from v) ∈ Planes side s)
      hFrame).to_iff.trans (hFibre.trans
        (congrArg (fun x : P ↦ Z.TangentAt x (show Fibre from v)) hVal.symm).to_iff)
  · intro b hb w hw v
    let q : Square := (stripParameter w.1, chordParameter w.2)
    let a := S.value b ⟨w, hw⟩
    have hBall : a ∈ ball (0 : Fibre) r := S.value_ball hb ⟨w, hw⟩
    let L : Fibre ≃L[ℝ] Fibre := S.frame b w
    let D₀ : Fibre ≃L[ℝ] Fibre := e q a hBall
    let v₀ : Fibre := v
    have hFrame : L = D₀.symm := S.frame_eq_tubeFrame hb hw
    change ‖L v₀‖ ≤ C * ‖v₀‖ ∧ ‖v₀‖ ≤ C * ‖L v₀‖
    rw [hFrame]
    have h := hNorm q a hBall (D₀.symm v₀)
    change ‖D₀ (D₀.symm v₀)‖ ≤ _ ∧ _ ≤ C * ‖D₀ (D₀.symm v₀)‖ at h
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact ⟨h.2, h.1⟩


/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_nativeDiscSpatialTube_with_exact_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_nativeDiscSpatialTube_with_exact_radius

end JainFirst.Unconditional.DiscNonlinear
