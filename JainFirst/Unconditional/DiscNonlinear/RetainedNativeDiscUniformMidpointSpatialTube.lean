module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscUniformMidpointFibre
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscExactRadiusTube
import all JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscUniformMidpointFibre
import all JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscUniformMidpointFeatures
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube

/-! The one exact weighted radius chosen before local attachment node,
scale and actual transport in a fixed-midpoint family. -/

public noncomputable section

open Function Manifold MeasureTheory Matrix Metric Set TauCeti WithLp
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2
open _root_.JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 130000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "o" => (stripTransportMidpoint, stripTransportMidpoint)
local notation "Square" => (ChordInterval × ChordInterval)

variable {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (u.straightened axes))

omit [Fintype V] [DecidableEq E] in
theorem nativeDiscMidpointFibre_actual (q : Square) (v : Fibre) :
    nativeDiscMidpointFibre G φ axes (u.straightened axes o) (q.2, T.rotations q) v =
      mixedStageCompatibleCoreSpatialCompactTube G φ axes u T (q, v) := by
  unfold nativeDiscMidpointFibre mixedStageCompatibleCoreSpatialCompactTube
  rw [T.rotation_base_eq q]; rfl

/-- One true fibre radius and two-sided pointwise frame comparison, chosen
before all original compactified rows with the same prescribed midpoint.
The input cap allows the existing actual coefficient-domain ball to be
retained unchanged. No scale-dependent Sobolev bound is asserted here. -/
theorem exists_nativeDiscFixedMidpoint_uniform_spatialTube (p : Pt) (cap : ℝ) (hcap : 0 < cap) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ r₀ ≤ cap ∧ 0 < C ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ →
      ∀ (u : MixedStageCompatibleCoreMap G stage), u.straightened axes o = p →
      ∀ (T : StripProductTransport (u.straightened axes)) (δ : ℝ), 0 ≤ δ →
      ∃ S : SpatialStripTube Iₛ (M := Pt) δ (mixedStageCompatibleCoreSpatialPlanes G φ axes u T),
        S.radius = r ∧ S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes u T ∧
        S.map 0 = u.map ∧
        (∀ b t, S.map b (chordStart,t) = u.map (chordStart,t) ∧
          S.map b (chordFinish,t) = u.map (chordFinish,t)) ∧
        (∀ b ∈ S.region, ∀ (side : Bool) (s : ℝ)
          (v : TangentSpace Iₛ (stripMap (S.map b) (s, if side then 1 else 0))),
          S.frame b (s, if side then 1 else 0) v ∈
            mixedStageCompatibleCoreSpatialPlanes G φ axes u T side s ↔
          (mixedStageBoundaryBrane G φ stage side).TangentAt
            (stripMap (S.map b) (s, if side then 1 else 0)) v) ∧
        ∀ b ∈ S.region, ∀ w ∈ closedStrip,
          ∀ v : TangentSpace Iₛ (stripMap (S.map b) w),
            ‖S.frame b w v‖ ≤ C * ‖tangentSpaceCastModel Iₛ (stripMap (S.map b) w) v‖ ∧
            ‖tangentSpaceCastModel Iₛ (stripMap (S.map b) w) v‖ ≤ C * ‖S.frame b w v‖ := by
  obtain ⟨r₀, C, hr₀, hC, hInject, e₀, hE₀, hN₀⟩ :=
    exists_nativeDiscMidpointFibre_radius G φ axes p
  let r₁ := min r₀ cap
  have hr₁ : 0 < r₁ := lt_min hr₀ hcap
  refine ⟨r₁, C, hr₁, min_le_right _ _, hC, fun r hr hrLe m hm M δ hδ ↦ ?_⟩
  have hSub : ball (0 : Fibre) r ⊆ ball 0 r₀ :=
    ball_subset_ball (hrLe.trans (min_le_left _ _))
  let K := mixedStageCompatibleCoreSpatialCompactTube G φ axes m M
  have hK (q : Square) : (fun v : Fibre ↦ K (q, v)) =
      nativeDiscMidpointFibre G φ axes p (q.2, M.rotations q) := by
    funext v
    rw [← hm]
    exact (nativeDiscMidpointFibre_actual G φ axes m M q v).symm
  have hInjectK (q : Square) : InjOn (fun v : Fibre ↦ K (q,v)) (ball 0 r) := by
    rw [hK]
    exact (hInject (q.2, M.rotations q)).mono hSub
  let ExactFrames (f : Fibre → Pt) : Prop :=
    ∃ e : ∀ v, v ∈ ball (0 : Fibre) r → Fibre ≃L[ℝ] TangentSpace Iₛ (f v),
      (∀ v (hv : v ∈ ball 0 r), (e v hv).toContinuousLinearMap =
        mfderiv 𝓘(ℝ, Fibre) Iₛ f v) ∧
      ∀ v (hv : v ∈ ball 0 r) (w : Fibre),
        ‖tangentSpaceCastModel Iₛ (f v) (e v hv w)‖ ≤ C * ‖w‖ ∧
        ‖w‖ ≤ C * ‖tangentSpaceCastModel Iₛ (f v) (e v hv w)‖
  have hB (q : Square) : ExactFrames (fun v : Fibre ↦ K (q,v)) := by
    rw [hK]
    refine ⟨fun v hv ↦ e₀ (q.2, M.rotations q) v (hSub hv), ?_, ?_⟩
    · exact fun v hv ↦ hE₀ (q.2, M.rotations q) v (hSub hv)
    · exact fun v hv w ↦ hN₀ (q.2, M.rotations q) v (hSub hv) w
  simp only [ExactFrames] at hB
  choose e he hn using hB
  exact exists_nativeDiscSpatialTube_with_exact_radius G φ axes m M δ hδ r C hr hInjectK e he hn

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_nativeDiscFixedMidpoint_uniform_spatialTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_nativeDiscFixedMidpoint_uniform_spatialTube

end JainFirst.Unconditional.DiscNonlinear
