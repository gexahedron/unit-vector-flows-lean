module

public import JainFirst.Pairwise.MixedStageCompatibleCoreNativeChartTransition
public import JainFirst.Floer.V4.PairExistence.StationaryStripFrameBounds
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialSymplecticFrame
import all JainFirst.Floer.V4.PairExistence.StripProductTransportStructure
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-!
# Exact centre norms of the ordinary-stage preglue tube

The geometric core may be a preglue, and need not solve the Floer equation.
Its canonical spatial centre frame is a product of the actual sphere
rotations.  Consequently its norm comparison is exactly one, independent
of the centre, the chosen transport, the tube radius and neck length.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.OrdinaryStagePreglue

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem spatial_frame_zero
    {E₀ H M₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E₀ H}
    [MetricSpace M₀] [ChartedSpace H M₀] [IsManifold I ∞ M₀]
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E₀}
    (S : SpatialStripTube I (M := M₀) δ planes)
    {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip) :
    (S.frame 0 z : E₀ ≃L[ℝ] E₀) = S.tube_frame z 0 (mem_ball_self S.radius_pos) := by
  classical
  have h := S.frame_eq_tubeFrame (S.core_subset_region S.zero_mem_core) hz
  let e (a : E₀) : E₀ ≃L[ℝ] E₀ :=
    if ha : a ∈ ball 0 S.radius then S.tube_frame z a ha else ContinuousLinearEquiv.refl ℝ E₀
  have he (a : E₀) (ha : a ∈ ball 0 S.radius) : e a = S.tube_frame z a ha := by
    simp only [e, dite_eq_left ha]
  have hzero : S.value 0 (⟨z, hz⟩ : ClosedStripDomain) = 0 := by
    rw [ContinuousLinearMap.map_zero]
    rfl
  rw [h, ← he _ (S.value_ball (S.core_subset_region S.zero_mem_core) ⟨z, hz⟩), hzero,
    he 0 (mem_ball_self S.radius_pos)]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (axes : Dart E → Vec3) {s : Finset E}
  (m : MixedStageCompatibleCoreMap G s)
  (T : StripProductTransport (m.straightened axes))

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

omit [Fintype V] [DecidableEq E] in
/-- The actual centre frame is an isometry in the original native model. -/
theorem centreFrame_norm (q : Square) (v : Fibre) :
    ‖(show Fibre from mixedStageCompatibleCoreSpatialCentreFrame G axes m T q v)‖ = ‖v‖ := by
  let R := fun d : Dart E ↦ sphereHeightRotation (axes d) (q.2 : ℝ)
  let x := m.straightened axes q
  let a : Fibre := T.tangentFromModel q v
  have hNorm : ‖(show Fibre from mfderiv Iₛ Iₛ (TiltedTorus.productRotation R) x a)‖ = ‖a‖ := by
    rw [Pi.norm_def, Pi.norm_def]
    congr 1
    apply Finset.sup_congr rfl
    intro d _
    apply Subtype.ext
    change ‖(mfderiv Iₛ Iₛ (TiltedTorus.productRotation R) x a) d‖ = ‖a d‖
    rw [TiltedTorus.mfderiv_productRotation]
    exact norm_cast_mfderiv_sphereRotation (R d) (x d) (a d)
  exact (congrArg norm (mixedStageCompatibleCoreSpatialCentreFrame_apply G axes m T q v)).trans
    (hNorm.trans (T.norm_tangentFromModel q v))

variable {δ : ℝ}
  (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
    (mixedStageCompatibleCoreSpatialPlanes G φ axes m T))
  (hS : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T)

/-- The full-state frame at coordinate zero is the tube's actual centre frame. -/
theorem frame_zero {z : Point} (hz : z ∈ Floer.closedStrip) :
    (S.frame 0 z : Fibre ≃L[ℝ] Fibre) = S.tube_frame z 0 (mem_ball_self S.radius_pos) :=
  spatial_frame_zero S hz

include hS in
/-- No neck-dependent comparison constant is lost by restoring the
physical residual in the actual native preglue frame. -/
theorem frame_zero_norm {z : Point} (hz : z ∈ Floer.closedStrip)
    (v : Fibre) :
    ‖(S.frame 0 z : Fibre ≃L[ℝ] Fibre) v‖ = ‖v‖ := by
  let e : Fibre ≃L[ℝ] Fibre := S.tube_frame z 0 (mem_ball_self S.radius_pos)
  have hCast (p q : Dart E → UnitSphere) (a : Fibre) :
      (show Fibre from tangentSpaceCast Iₛ p q a) = a := rfl
  have hn (a : Fibre) : ‖e.symm a‖ = ‖a‖ := by
    have h := DFunLike.congr_fun
      (mixedStageCompatibleCoreSpatialTube_frame_symm_zero G φ axes m T S hS z) a
    rw [ContinuousLinearEquiv.trans_apply] at h
    have he : e.symm a = (show Fibre from mixedStageCompatibleCoreSpatialCentreFrame G axes m T
        (stripParameter z.1, chordParameter z.2) a) :=
      h.trans (hCast _ _ _)
    exact (congrArg norm he).trans (centreFrame_norm G axes m T _ a)
  rw [frame_zero G φ axes m T S hz]
  change ‖e v‖ = ‖v‖
  exact (hn (e v)).symm.trans (congrArg norm (e.symm_apply_apply v))

end JainFirst.Pairwise.OrdinaryStagePreglue
