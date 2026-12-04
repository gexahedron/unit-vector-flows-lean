module

public import JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-! Compactified spatial tubes stay in a prescribed open target
neighborhood for a sufficiently small unweighted value radius. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology ZeroAtInfty BoundedContinuousFunction

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E)

local notation "W" => StripW1p δ planes 4
local notation "μ" => (volume.restrict Floer.openStrip)

variable {I δ planes}

namespace SpatialStripTube

variable (T : SpatialStripTube I (M := M) δ planes)

omit [IsManifold I ∞ M] in
theorem exists_stripMap_mem_open_of_smallValue
    {U : Set M} (hU : IsOpen U) (h0 : ∀ q : Square, T.map 0 q ∈ U) :
    ∃ r > (0 : ℝ), r ≤ T.radius ∧
      ∀ b : W, ‖T.fullBoundedValue b‖ < r →
        ∀ w ∈ closedStrip, stripMap (T.map b) w ∈ U := by
  let V : Set (Square × E) :=
    (univ ×ˢ ball (0 : E) T.radius) ∩ T.compactTube ⁻¹' U
  have hV : IsOpen V :=
    T.compactTube_continuous.isOpen_inter_preimage (isOpen_univ.prod isOpen_ball) hU
  have hzero : (univ : Set Square) ×ˢ ({0} : Set E) ⊆ V := by
    rintro ⟨q,v⟩ ⟨_,hv⟩
    have hv' : v = 0 := Set.mem_singleton_iff.mp hv
    subst v
    refine ⟨⟨mem_univ _, mem_ball_self T.radius_pos⟩, ?_⟩
    change T.compactTube (q, 0) ∈ U
    rw [← T.map_zero q]
    exact h0 q
  obtain ⟨D,P,_,hP,hD,h0P,hprod⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hV hzero
  have h0In : (0 : E) ∈ P := h0P (by simp)
  obtain ⟨s,hs,hball⟩ := Metric.mem_nhds_iff.mp (hP.mem_nhds h0In)
  refine ⟨min s T.radius, lt_min hs T.radius_pos, min_le_right _ _, ?_⟩
  intro b hb w hw
  have hnorm : ‖T.fullBoundedValue b w‖ < min s T.radius :=
    ((T.fullBoundedValue b).norm_coe_le_norm w).trans_lt hb
  have hx : T.value b ⟨w,hw⟩ ∈ ball (0 : E) s := by
    rw [mem_ball_zero_iff]
    rw [T.fullBoundedValue_apply,
      show closedStripValuePoint w = ⟨w,hw⟩ from Subtype.ext (closedStripValuePoint_coe hw)] at hnorm
    exact hnorm.trans_le (min_le_left _ _)
  have hreg : b ∈ T.region := by
    rw [T.region_eq_fullBoundedValue_preimage]
    exact mem_ball_zero_iff.mpr (hb.trans_le (min_le_right _ _))
  rw [T.stripMap_eq_tube hreg hw, ← T.compactTube_pullback]
  exact (hprod ⟨hD (mem_univ _), hball hx⟩).2

end SpatialStripTube

end JainFirst.NativeInterface.V2

/-- info: 'JainFirst.NativeInterface.V2.SpatialStripTube.exists_stripMap_mem_open_of_smallValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.exists_stripMap_mem_open_of_smallValue
