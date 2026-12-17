module

public import JainFirst.Floer.V4.PairExistence.StripTubeValueReader
import Mathlib.Topology.Compactness.Compact

/-! Open neighborhoods of the compact time graph in the actual stationary tube. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.StripValueTube

open JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "State" => StripW1p δ P 4

variable (T : StripValueTube I (M := M) δ P)

/-- One open state neighborhood of zero places every represented map in the
given open neighborhood of the whole physical time graph. -/
theorem exists_openRegion_into_timeTarget {W : Set (ℝ × M)} (hW : IsOpen W)
    (hCenter : ∀ t ∈ Icc (0 : ℝ) 1, (t, T.tube (t, 0)) ∈ W) :
    ∃ U : Set State, IsOpen U ∧ 0 ∈ U ∧ U ⊆ T.region ∧
      ∀ b ∈ U, ∀ z ∈ closedStrip, (z.2, stripMap (T.map b) z) ∈ W := by
  let K : Set (ℝ × E) := univ ×ˢ ball (0 : E) T.radius
  let f (q : ℝ × E) := (q.1, T.tube q)
  have hF : ContinuousOn f K := continuousOn_fst.prodMk T.tube_smooth.continuousOn
  have hOpen : IsOpen (K ∩ f ⁻¹' W) :=
    hF.isOpen_inter_preimage (isOpen_univ.prod isOpen_ball) hW
  have hCore : Icc (0 : ℝ) 1 ×ˢ ({0} : Set E) ⊆ K ∩ f ⁻¹' W := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have hZero : x = 0 := hx
    subst x
    exact ⟨⟨mem_univ _, mem_ball_self T.radius_pos⟩, hCenter t ht⟩
  obtain ⟨A, B, _, hB, hA, h0B, hProd⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hOpen hCore
  obtain ⟨ρ, hρ, hρB⟩ := Metric.mem_nhds_iff.1 (hB.mem_nhds (h0B (mem_singleton (0 : E))))
  let U := T.region ∩ T.fullBoundedValue ⁻¹' ball 0 ρ
  have h0 : (0 : State) ∈ U := by
    refine ⟨T.zero_mem_region, ?_⟩
    change T.fullBoundedValue 0 ∈ ball 0 ρ
    rw [map_zero]
    exact mem_ball_self hρ
  refine ⟨U, T.region_isOpen.inter (isOpen_ball.preimage T.fullBoundedValue.continuous), h0,
    inter_subset_left, ?_⟩
  intro b hb z hz
  have hNorm : ‖T.fullBoundedValue b‖ < ρ := mem_ball_zero_iff.1 hb.2
  have hv : T.fullBoundedValue b z ∈ ball (0 : E) ρ := mem_ball_zero_iff.2
    (((T.fullBoundedValue b).norm_coe_le_norm z).trans_lt hNorm)
  have hRead : T.fullBoundedValue b z = T.value b ⟨z, hz⟩ := by
    rw [T.fullBoundedValue_apply,
      show closedStripValuePoint z = ⟨z, hz⟩ from Subtype.ext (closedStripValuePoint_coe hz)]
  rw [T.stripMap_eq_tube hb.1 hz, ← hRead]
  exact (hProd (show (z.2, T.fullBoundedValue b z) ∈ A ×ˢ B from ⟨hA hz, hρB hv⟩)).2

end JainFirst.NativeInterface.V2.StripValueTube
