module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.NativeInterface.V2.Application
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The spatial strip tube of a prescribed radius (package N0c, part 2)

Copy of `JainFirst.Pairwise.exists_mixedStageCompatibleCore_spatialStripTube` in which the fibre
radius is not chosen inside the proof (by compactness, per core and transport) but is the radius
of given injectivity and inverse-frame data, indexed by the points of the plane (only these points
are read by the tube). The resulting tube has exactly that radius and all other properties of the
original lemma: the compact tube of the core, the core at zero, fixed chord ends, the two actual
boundary tangent planes and two-sided model norm bounds.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Unconditional.StageGluing.Frames.Sections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000

/-- **A spatial strip tube of prescribed radius.** Given, at every point of the plane, injectivity
of the compact fibre on `ball 0 r` and an inverse fibre frame with constant `C`, the actual spatial
tube of the core has radius exactly `r` and the properties of
`exists_mixedStageCompatibleCore_spatialStripTube`. -/
theorem exists_spatialStripTube_of_radius {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3) {stage : Finset E}
    (u : MixedStageCompatibleCoreMap G stage) (T : StripProductTransport (u.straightened axes))
    (δ : ℝ) (hδ : 0 ≤ δ) {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hInj : ∀ z : ℝ × ℝ, InjOn (fun v : Dart E → EuclideanSpace ℝ (Fin 2) ↦
      mixedStageCompatibleCoreSpatialCompactTube G φ axes u T
        ((stripParameter z.1, chordParameter z.2), v)) (ball 0 r))
    (e : ∀ (z : ℝ × ℝ) (v : Dart E → EuclideanSpace ℝ (Fin 2)),
      v ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r →
      (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] TangentSpace (sphereProductModel (Dart E))
        (mixedStageCompatibleCoreSpatialCompactTube G φ axes u T
          ((stripParameter z.1, chordParameter z.2), v)))
    (heD : ∀ z v (hv : v ∈ ball 0 r), (e z v hv).toContinuousLinearMap =
      mfderiv 𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (sphereProductModel (Dart E))
        (fun y ↦ mixedStageCompatibleCoreSpatialCompactTube G φ axes u T
          ((stripParameter z.1, chordParameter z.2), y)) v)
    (hNorm : ∀ z v (hv : v ∈ ball 0 r) (w : Dart E → EuclideanSpace ℝ (Fin 2)),
      ‖tangentSpaceCastModel (sphereProductModel (Dart E))
          (mixedStageCompatibleCoreSpatialCompactTube G φ axes u T
            ((stripParameter z.1, chordParameter z.2), v)) (e z v hv w)‖ ≤ C * ‖w‖ ∧
      ‖w‖ ≤ C * ‖tangentSpaceCastModel (sphereProductModel (Dart E))
          (mixedStageCompatibleCoreSpatialCompactTube G φ axes u T
            ((stripParameter z.1, chordParameter z.2), v)) (e z v hv w)‖) :
    ∃ S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
        (mixedStageCompatibleCoreSpatialPlanes G φ axes u T),
      S.radius = r ∧
      S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes u T ∧
      S.map 0 = u.map ∧
      (∀ b, ∀ t, S.map b (chordStart, t) = u.map (chordStart, t) ∧
        S.map b (chordFinish, t) = u.map (chordFinish, t)) ∧
      (∀ b ∈ S.region, ∀ (side : Bool) (s : ℝ)
        (v : TangentSpace (sphereProductModel (Dart E)) (stripMap (S.map b) (s, if side then 1 else 0))),
        S.frame b (s, if side then 1 else 0) v ∈
            mixedStageCompatibleCoreSpatialPlanes G φ axes u T side s ↔
          (mixedStageBoundaryBrane G φ stage side).TangentAt
            (stripMap (S.map b) (s, if side then 1 else 0)) v) ∧
      ∃ C > (0 : ℝ), ∀ b ∈ S.region, ∀ w ∈ Floer.closedStrip,
        ∀ v : TangentSpace (sphereProductModel (Dart E)) (stripMap (S.map b) w),
          ‖S.frame b w v‖ ≤
              C * ‖tangentSpaceCastModel (sphereProductModel (Dart E)) (stripMap (S.map b) w) v‖ ∧
          ‖tangentSpaceCastModel (sphereProductModel (Dart E)) (stripMap (S.map b) w) v‖ ≤
              C * ‖S.frame b w v‖ := by
  let Planes := mixedStageCompatibleCoreSpatialPlanes G φ axes u T
  obtain ⟨value, hvalue, hSide⟩ := exists_growingStrip_vanishingRepresentative δ hδ Planes
  let K := mixedStageCompatibleCoreSpatialCompactTube G φ axes u T
  let F (q : (ℝ × ℝ) × (Dart E → EuclideanSpace ℝ (Fin 2))) :=
    K ((stripParameter q.1.1, chordParameter q.1.2), q.2)
  let S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ Planes :=
    { value := value
      value_smooth := hvalue
      radius := r
      radius_pos := hr
      tube := F
      compactTube := K
      compactTube_continuous :=
        (continuous_mixedStageCompatibleCoreSpatialCompactTube G φ axes u T).continuousOn
      compactTube_pullback := fun _ _ ↦ rfl
      tube_smooth := (contMDiffOn_mixedStageCompatibleCoreSpatialCompactTube_pullback G φ axes u T).mono
        (fun _ h ↦ ⟨h.1, mem_univ _⟩)
      tube_injective := hInj
      tube_frame := fun z v hv ↦ (e z v hv).symm
      tube_frame_symm := fun z v hv a ↦ DFunLike.congr_fun (heD z v hv) a }
  refine ⟨S, rfl, rfl, ?_, ?_, ?_, C, hC, ?_⟩
  · apply ContinuousMap.ext
    intro q
    exact (S.map_zero q).trans (mixedStageCompatibleCoreSpatialCompactTube_zero G φ axes u T q)
  · intro b t
    exact ⟨(S.map_at_start b t).trans
        (mixedStageCompatibleCoreSpatialCompactTube_zero G φ axes u T (chordStart, t)),
      (S.map_at_finish b t).trans
        (mixedStageCompatibleCoreSpatialCompactTube_zero G φ axes u T (chordFinish, t))⟩
  · intro b hb side s v
    let w : ℝ × ℝ := (s, if side then 1 else 0)
    have hw : w ∈ Floer.closedStrip := by cases side <;> simp [w, Floer.closedStrip]
    let q : ChordInterval × ChordInterval := (stripParameter w.1, chordParameter w.2)
    have hq : q = (stripParameter s, if side then chordFinish else chordStart) := by
      refine Prod.ext ?_ ?_
      · rfl
      · apply Subtype.ext
        cases side
        · exact congrArg Subtype.val
            (projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 by norm_num))
        · exact congrArg Subtype.val
            (projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Icc 0 1 by norm_num))
    let a := S.value b ⟨w, hw⟩
    let Z := mixedStageBoundaryBrane G φ stage side
    have hZ := mixedStageBoundaryBrane_valid G φ stage side
    let : IsManifold Z.model ∞ Z.carrier := hZ.1
    let : Z.model.Boundaryless := mixedStageBoundaryBrane_boundaryless G φ stage side
    have hSupport : ∀ v ∈ (Planes side s : Set (Dart E → EuclideanSpace ℝ (Fin 2))) ∩ ball 0 r,
        K (q, v) ∈ Z.support := by
      intro z hz
      rw [hq]
      exact mixedStageCompatibleCoreSpatialCompactTube_boundary G φ axes u T side s z hz.1
    have ha : a ∈ Planes side s := hSide b side s
    have hBall : a ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r := S.value_ball hb ⟨w, hw⟩
    have hFrame : (S.frame b w : (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ]
        (Dart E → EuclideanSpace ℝ (Fin 2))) = (e w a hBall).symm :=
      S.frame_eq_tubeFrame hb hw
    have hVal : stripMap (S.map b) w = K (q, a) := S.stripMap_eq_tube hb hw
    have hFibre := spatialFiberBoundary_tangentAt Z hZ.2.1.isSmoothEmbedding
      (fun z ↦ K (q, z)) (Planes side s) r
      (contMDiff_mixedStageCompatibleCoreSpatialCompactTube_fiber G φ axes u T q).contMDiffOn
      hSupport (mixedStageCompatibleCoreSpatialPlanes_finrank G φ axes u T side s) ha hBall
      (e w a hBall) (heD w a hBall) (show Dart E → EuclideanSpace ℝ (Fin 2) from v)
    exact (congrArg (fun C : (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ]
        (Dart E → EuclideanSpace ℝ (Fin 2)) ↦
        C (show Dart E → EuclideanSpace ℝ (Fin 2) from v) ∈ Planes side s)
      hFrame).to_iff.trans (hFibre.trans
        (congrArg (fun x : Dart E → UnitSphere ↦
          Z.TangentAt x (show Dart E → EuclideanSpace ℝ (Fin 2) from v)) hVal.symm).to_iff)
  · intro b hb w hw v
    let a := S.value b ⟨w, hw⟩
    have hBall : a ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r := S.value_ball hb ⟨w, hw⟩
    let L : (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)) :=
      S.frame b w
    let D₀ : (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)) :=
      e w a hBall
    let v₀ : Dart E → EuclideanSpace ℝ (Fin 2) := v
    have hFrame : L = D₀.symm := S.frame_eq_tubeFrame hb hw
    change ‖L v₀‖ ≤ C * ‖v₀‖ ∧ ‖v₀‖ ≤ C * ‖L v₀‖
    rw [hFrame]
    have h := hNorm w a hBall (D₀.symm v₀)
    change ‖D₀ (D₀.symm v₀)‖ ≤ _ ∧ _ ≤ C * ‖D₀ (D₀.symm v₀)‖ at h
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact ⟨h.2, h.1⟩

end JainFirst.Unconditional.StageGluing.Frames.Sections
