module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTube
public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundary

/-! The exact brane tangent is read by the maintained weighted chart frame
on its dense smooth core; the genuine trace representative enforces the
same plane as the actual curved side. -/

public noncomputable section

open Manifold MeasureTheory Metric Module Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance weightedSideTangentFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- An original weighted tube with exact brane preservation on a given
side also reads the exact tangent space there. No separate trace-plane
membership assumption on the actual smooth-core state is needed. -/
theorem nativeWeightedTube_frame_mem_iff_tangentAt
    (S : SpatialStripTube I (M := M) δ planes) (hδ : 0 ≤ δ)
    {r : ℝ} (hr : r ≤ S.radius) (side : Bool) (B : BraneData I M) [B.model.Boundaryless] [IsManifold B.model ∞ B.carrier]
    (hB : IsSmoothEmbedding B.model I ∞ B.embedding)
    (hDim : ∀ s, finrank ℝ (planes side s) = finrank ℝ B.modelSpace)
    (hImage : ∀ (s : ℝ) (x : E), x ∈ planes side s → x ∈ ball 0 r →
      S.tube ((s,if side then 1 else 0),x) ∈ B.support) :
    ∀ b ∈ S.core, S.fullBoundedValue b ∈ ball 0 r → ∀ (s : ℝ), let z : ℝ × ℝ := (s,if side then 1 else 0)
      ∀ v : TangentSpace I (stripMap (S.map b) z),
        S.frame b z v ∈ planes side s ↔ B.TangentAt (stripMap (S.map b) z) v := by
  obtain ⟨value,hvalue,hTrace⟩ := exists_growingStrip_vanishingRepresentative δ hδ planes
  intro b hb hsmall s z v
  have hz : z ∈ closedStrip := by
    cases side <;> simp [z,closedStrip]
  let a := S.value b ⟨z,hz⟩
  have hb' : b ∈ S.region := S.core_subset_region hb
  have ha := S.value_ball hb' ⟨z,hz⟩
  have ha' : a ∈ ball 0 r := by
    apply mem_ball_zero_iff.mpr
    have he : S.fullBoundedValue b z = a := by
      rw [S.fullBoundedValue_apply]
      exact congrArg (S.value b) (Subtype.ext (closedStripValuePoint_coe hz))
    rw [← he]
    exact ((S.fullBoundedValue b).norm_coe_le_norm z).trans_lt (mem_ball_zero_iff.mp hsmall)
  obtain ⟨ξ, hξ, hjet⟩ := S.core_realized hb
  have hPlane : a ∈ planes side s := by
    change S.value b ⟨z,hz⟩ ∈ planes side s
    rw [S.value_smooth ξ b hξ hjet ⟨z,hz⟩, ← hvalue ξ b hξ hjet ⟨z,hz⟩]
    exact hTrace b side s
  have hSmooth : ContMDiffOn 𝓘(ℝ,E) I ∞ (fun w : E ↦ S.tube (z,w))
      (ball 0 r) :=
    S.tube_smooth.comp (contMDiff_const.prodMk_space contMDiff_id).contMDiffOn
      (fun w hw ↦ ⟨hz,ball_subset_ball hr hw⟩)
  have ht := spatialFiberBoundary_tangentAt B hB (fun w : E ↦ S.tube (z,w))
    (planes side s) r hSmooth (fun x hx ↦ hImage s x hx.1 hx.2)
    (hDim s) hPlane ha' (S.tube_frame z a ha).symm
    (ContinuousLinearMap.ext (S.tube_frame_symm z a ha))
  have hEq : stripMap (S.map b) z = S.tube (z,a) := S.stripMap_eq_tube hb' hz
  have hFrame : (S.frame b z : E ≃L[ℝ] E) = S.tube_frame z a ha :=
    S.frame_eq_tubeFrame hb' hz
  have hh := ht v
  rw [ContinuousLinearEquiv.symm_symm, ← hFrame, ← hEq] at hh
  exact hh

end JainFirst.Pairwise
