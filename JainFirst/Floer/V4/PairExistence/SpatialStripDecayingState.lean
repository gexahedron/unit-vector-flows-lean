module

public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import JainFirst.Native.StripAnalysis.DecayingMembership
import all JainFirst.Floer.Strip
import all JainFirst.Native.SliceStationaryStrips

/-! Actual regional states from small, decaying geometric coordinates. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (denseRange_stripParameter)

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "W" => StripW1p δ planes 4
local notation "μ" => (volume.restrict openStrip : Measure Point)

variable (S : SpatialStripTube I (M := M) δ planes)

/-- A small decaying coordinate field gives a genuine state in the original
open region, with exactly its raw jet and its pointwise coordinate values. -/
theorem exists_regional_state_of_exp_decay
    {rate C R r : ℝ} (hrate : δ < rate) (hr : 0 ≤ r) (hrS : r < S.radius)
    (ξ : Point → E) (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hplanes : ∀ s, ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s)
    (hsmall : ∀ z ∈ closedStrip, ‖ξ z‖ ≤ r)
    (hdec : ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖(ξ z, fderivWithin ℝ ξ closedStrip z (1, 0),
        fderivWithin ℝ ξ closedStrip z (0, 1))‖ ≤
          C * Real.exp (-(rate * |z.1|))) :
    ∃ b : W, b ∈ S.region ∧ (b.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ ∧
      ∀ z ∈ closedStrip, S.fullBoundedValue b z = ξ z := by
  obtain ⟨b, hb⟩ := exists_stripW1p_of_exp_decay hrate planes 4 (by norm_num) ξ hξ hplanes hdec
  have hnorm : ‖S.fullBoundedValue b‖ ≤ r := by
    apply (BoundedContinuousFunction.norm_le hr).mpr
    intro z
    rw [S.fullBoundedValue_apply, S.value_smooth ξ b hξ hb]
    exact hsmall _ (closedStripValuePoint z).property
  refine ⟨b, ?_, hb, fun _ hz ↦ S.fullBoundedValue_smooth ξ b hξ hb hz⟩
  rw [S.region_eq_fullBoundedValue_preimage]
  exact mem_ball_zero_iff.mpr (hnorm.trans_lt hrS)

/-- Equality of the physical maps on the closed strip determines the
entire compactified map, including both infinite ends. -/
theorem map_eq_of_smooth_representative
    (b : W) (hb : b ∈ S.region) (ξ : Point → E)
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (b.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ)
    (q : C(Square, M))
    (hTube : ∀ z ∈ closedStrip, S.tube (z, ξ z) = stripMap q z) :
    S.map b = q := by
  let e : ℝ × ChordInterval → Square := Prod.map stripParameter id
  have he : DenseRange e := denseRange_stripParameter.prodMap denseRange_id
  apply ContinuousMap.coe_injective
  apply he.equalizer (S.map b).continuous q.continuous
  funext x
  rcases x with ⟨s, t⟩
  have hmap := S.stripMap_eq_tube hb (w := (s, (t : ℝ))) t.property
  rw [S.value_smooth ξ b hξ hjet] at hmap
  have h := hmap.trans (hTube (s, (t : ℝ)) t.property)
  have ht : chordParameter (t : ℝ) = t :=
    Subtype.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one t.property))
  simpa only [stripMap, ht, e, Function.comp_apply, Prod.map_apply, id_eq] using h

end JainFirst.NativeInterface.V2.SpatialStripTube
