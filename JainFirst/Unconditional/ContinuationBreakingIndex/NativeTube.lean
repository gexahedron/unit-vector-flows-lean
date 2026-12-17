module

public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube
import all JainFirst.Floer.Strip
import all JainFirst.Native.SliceStationaryStrips

/-!
# Recentring the original continuation tube at its corrected state

The completed source, growing weight, value reader and boundary planes are
unchanged.  The new physical fibre chart is the literal old chart translated
by the smooth correction.  Its radius is the remaining original fibre margin.
No independently selected native chart or derivative conjugacy is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationBreakingIndex

open Floer NativeInterface.V2
open JainFirst.Native.Slice.Block (denseRange_stripParameter)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "State" => StripW1p δ planes 4

variable (T : SpatialStripTube I (M := M) δ planes)

/-- Smoothness of the literal value of an original smooth state. -/
theorem fullBoundedValue_smooth_of_core {b : State} (hb : b ∈ T.core) :
    ContDiffOn ℝ ∞ (fun z : Point ↦ T.fullBoundedValue b z) closedStrip := by
  obtain ⟨ξ, hξ, hjet⟩ := T.core_realized hb
  exact hξ.congr fun z hz ↦ T.fullBoundedValue_smooth ξ b hξ hjet hz

/-- The compactified values of a regional state retain their original norm bound. -/
theorem norm_compactValues_le {b : State} (hb : b ∈ T.region) (q : Square) :
    ‖T.compactValues b q‖ ≤ ‖T.value b‖ := by
  change ‖T.valueTube.compactValues b q‖ ≤ ‖T.value b‖
  change b ∈ T.valueTube.region at hb
  rw [StripValueTube.compactValues, ite_eq_left hb]
  exact (exists_stripValueCompactification (T.value b)).choose_spec.2.2.2 q

/-- Every finite-source fibre is smooth, including the clamped transverse extension. -/
theorem fibre_contMDiffOn (z : Point) :
    ContMDiffOn 𝓘(ℝ, E) I ∞ (fun x : E ↦ T.tube (z, x)) (ball 0 T.radius) := by
  have hClamp (x : E) :
      T.tube (z, x) = T.tube ((closedStripValuePoint z).val, x) := by
    rw [← T.compactTube_pullback, ← T.compactTube_pullback]
    congr 2
    change (stripParameter z.1, chordParameter z.2) =
      (stripParameter z.1, chordParameter (chordParameter z.2))
    rw [show chordParameter (chordParameter z.2 : ℝ) = chordParameter z.2 from
      projIcc_val zero_le_one (chordParameter z.2)]
  have h := T.tube_smooth.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn.contMDiffOn
    (fun x hx ↦ ⟨(closedStripValuePoint z).property, hx⟩)
  exact h.congr fun x _ ↦ hClamp x

/-- Translating within the remaining original fibre margin stays in that fibre ball. -/
theorem recenter_value_add_mem {b : State} (_hb : b ∈ T.region) (z : Point)
    {x : E} (hx : x ∈ ball 0 (T.radius - ‖T.value b‖)) :
    T.fullBoundedValue b z + x ∈ ball 0 T.radius := by
  rw [mem_ball_zero_iff] at hx ⊢
  have hv : ‖T.fullBoundedValue b z‖ ≤ ‖T.value b‖ := by
    rw [← T.norm_fullBoundedValue]
    exact (T.fullBoundedValue b).norm_coe_le_norm z
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- The same estimate holds on the entire compactified square. -/
theorem recenter_compact_add_mem {b : State} (hb : b ∈ T.region) (q : Square)
    {x : E} (hx : x ∈ ball 0 (T.radius - ‖T.value b‖)) :
    T.compactValues b q + x ∈ ball 0 T.radius := by
  rw [mem_ball_zero_iff] at hx ⊢
  have hv := norm_compactValues_le T hb q
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- A solution-centred physical tube made from the original tube by actual
translation of its fibre coordinate.  Its completed source is exactly the
original source; no new weight or tangent-plane family is selected. -/
def recenteredTube (b : State) (hb : b ∈ T.core) :
    SpatialStripTube I (M := M) δ planes where
  value := T.value
  value_smooth := T.value_smooth
  radius := T.radius - ‖T.value b‖
  radius_pos := by
    have h := T.core_subset_region hb
    change ‖T.value b‖ < T.radius at h
    exact sub_pos.mpr h
  tube q := T.tube (q.1, T.fullBoundedValue b q.1 + q.2)
  compactTube q := T.compactTube (q.1, T.compactValues b q.1 + q.2)
  compactTube_continuous := T.compactTube_continuous.comp
    (continuous_fst.prodMk (((T.compactValues b).continuous.comp continuous_fst).add
      continuous_snd)).continuousOn
    (fun q hq ↦ ⟨mem_univ _, recenter_compact_add_mem T (T.core_subset_region hb) q.1 hq.2⟩)
  compactTube_pullback z x := by
    rw [T.compactValues_pullback b (T.core_subset_region hb), T.compactTube_pullback]
    rfl
  tube_smooth := by
    let U : Set (Point × E) := closedStrip ×ˢ ball 0 (T.radius - ‖T.value b‖)
    have hval : ContDiffOn ℝ ∞ (fun q : Point × E ↦ T.fullBoundedValue b q.1) U :=
      (fullBoundedValue_smooth_of_core T hb).comp contDiffOn_fst (fun _ hq ↦ hq.1)
    have harg : ContDiffOn ℝ ∞
        (fun q : Point × E ↦ (q.1, T.fullBoundedValue b q.1 + q.2)) U :=
      contDiffOn_fst.prodMk (hval.add contDiffOn_snd)
    exact T.tube_smooth.comp harg.contMDiffOn
      (fun q hq ↦ ⟨hq.1, recenter_value_add_mem T (T.core_subset_region hb) q.1 hq.2⟩)
  tube_injective z x hx y hy hxy := by
    have h := T.tube_injective z
      (recenter_value_add_mem T (T.core_subset_region hb) z hx)
      (recenter_value_add_mem T (T.core_subset_region hb) z hy) hxy
    exact add_left_cancel h
  tube_frame z x hx := T.tube_frame z (T.fullBoundedValue b z + x)
    (recenter_value_add_mem T (T.core_subset_region hb) z hx)
  tube_frame_symm z x hx v := by
    have hmem := recenter_value_add_mem T (T.core_subset_region hb) z hx
    have hf : MDifferentiableAt 𝓘(ℝ, E) I (fun a : E ↦ T.tube (z, a))
        (T.fullBoundedValue b z + x) :=
      (((fibre_contMDiffOn T z) _ hmem).contMDiffAt
        (isOpen_ball.mem_nhds hmem)).mdifferentiableAt (by simp)
    have hshift : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E)
        (fun a : E ↦ T.fullBoundedValue b z + a) x (ContinuousLinearMap.id ℝ E) :=
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_add (T.fullBoundedValue b z)).hasMFDerivAt
    have hc := (hf.hasMFDerivAt.comp x hshift).mfderiv
    have he := T.tube_frame_symm z (T.fullBoundedValue b z + x) hmem v
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using he.trans (DFunLike.congr_fun hc v).symm

@[simp] theorem recenteredTube_value (b : State) (hb : b ∈ T.core) :
    (recenteredTube T b hb).value = T.value := rfl

@[simp] theorem recenteredTube_radius (b : State) (hb : b ∈ T.core) :
    (recenteredTube T b hb).radius = T.radius - ‖T.value b‖ := rfl

/-- Every state in the recentered source translates into the original retained
source.  The estimate uses its original value norm. -/
theorem recenteredTube_region_add (b : State) (hb : b ∈ T.core)
    {x : State} (hx : x ∈ (recenteredTube T b hb).region) :
    b + x ∈ T.region := by
  change ‖T.value x‖ < T.radius - ‖T.value b‖ at hx
  change ‖T.value (b + x)‖ < T.radius
  rw [map_add]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Smooth represented states translate in the same original smooth core. -/
theorem recenteredTube_core_add (b : State) (hb : b ∈ T.core)
    {x : State} (hx : x ∈ (recenteredTube T b hb).core) :
    b + x ∈ T.core := by
  refine ⟨recenteredTube_region_add T b hb hx.1, ?_⟩
  obtain ⟨v, hv⟩ := hb.2
  obtain ⟨w, hw⟩ := hx.2
  exact ⟨v + w, by rw [map_add, hv, hw]⟩

/-- On its retained open region the recentered smooth core is exactly the
translation of the original smooth core. -/
theorem recenteredTube_core_iff (b : State) (hb : b ∈ T.core)
    {x : State} (hx : x ∈ (recenteredTube T b hb).region) :
    x ∈ (recenteredTube T b hb).core ↔ b + x ∈ T.core := by
  refine ⟨recenteredTube_core_add T b hb, fun h ↦ ⟨hx, ?_⟩⟩
  obtain ⟨v, hv⟩ := hb.2
  obtain ⟨w, hw⟩ := h.2
  refine ⟨w - v, ?_⟩
  calc
    (representedInclusion δ planes) (w - v) =
        (representedInclusion δ planes) w - (representedInclusion δ planes) v :=
      (representedInclusion δ planes).map_sub w v
    _ = x := by rw [hw, hv]; abel

/-- At every finite strip point the new physical coordinate is exactly the
translated original physical coordinate. -/
theorem recenteredTube_stripMap (b : State) (hb : b ∈ T.core)
    {x : State} (hx : x ∈ (recenteredTube T b hb).region)
    {z : Point} (hz : z ∈ closedStrip) :
    stripMap ((recenteredTube T b hb).map x) z = stripMap (T.map (b + x)) z := by
  rw [SpatialStripTube.stripMap_eq_tube _ hx hz,
    T.stripMap_eq_tube (recenteredTube_region_add T b hb hx) hz]
  change T.tube (z, T.value b (closedStripValuePoint z) + T.value x ⟨z, hz⟩) =
    T.tube (z, T.value (b + x) ⟨z, hz⟩)
  rw [show closedStripValuePoint z = ⟨z, hz⟩ from
    Subtype.ext (closedStripValuePoint_coe hz), map_add]
  rfl

/-- The recentering preserves the literal physical map on the whole compactified
square, including both ends and both boundary edges. -/
theorem recenteredTube_map (b : State) (hb : b ∈ T.core)
    {x : State} (hx : x ∈ (recenteredTube T b hb).region) :
    (recenteredTube T b hb).map x = T.map (b + x) := by
  let e : ℝ × ChordInterval → Square := Prod.map stripParameter id
  have he : DenseRange e := denseRange_stripParameter.prodMap denseRange_id
  have hread : ((recenteredTube T b hb).map x : Square → M) ∘ e =
      (T.map (b + x) : Square → M) ∘ e := by
    funext ⟨s, t⟩
    change (recenteredTube T b hb).map x (stripParameter s, t) =
      T.map (b + x) (stripParameter s, t)
    have h := recenteredTube_stripMap T b hb hx (z := (s, (t : ℝ))) t.property
    change (recenteredTube T b hb).map x (stripParameter s, chordParameter (t : ℝ)) =
      T.map (b + x) (stripParameter s, chordParameter (t : ℝ)) at h
    have ht : chordParameter (t : ℝ) = t :=
      Subtype.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one t.property))
    simpa only [ht] using h
  exact DFunLike.ext' (he.equalizer ((recenteredTube T b hb).map x).continuous
    (T.map (b + x)).continuous hread)

/-- The new centre is the literal physical map of the original correction. -/
theorem recenteredTube_map_zero (b : State) (hb : b ∈ T.core) :
    (recenteredTube T b hb).map 0 = T.map b := by
  ext q
  rw [SpatialStripTube.map_zero]
  change T.compactTube (q, T.compactValues b q + 0) = T.compactTube (q, T.compactValues b q)
  rw [add_zero]

/-- The literal original frame is preserved at every translated state, so this
construction introduces no independently chosen frame conjugacy. -/
theorem recenteredTube_frame (b : State) (hb : b ∈ T.core)
    {x : State} (hx : x ∈ (recenteredTube T b hb).region)
    {z : Point} (hz : z ∈ closedStrip) :
    ((recenteredTube T b hb).frame x z : E ≃L[ℝ] E) = T.frame (b + x) z := by
  classical
  rw [SpatialStripTube.frame_eq_tubeFrame _ hx hz,
    T.frame_eq_tubeFrame (recenteredTube_region_add T b hb hx) hz]
  change T.tube_frame z (T.value b (closedStripValuePoint z) + T.value x ⟨z, hz⟩) _ =
    T.tube_frame z (T.value (b + x) ⟨z, hz⟩) _
  have hpoint : closedStripValuePoint z = ⟨z, hz⟩ :=
    Subtype.ext (closedStripValuePoint_coe hz)
  have hvalue : T.value b (closedStripValuePoint z) + T.value x ⟨z, hz⟩ =
      T.value (b + x) ⟨z, hz⟩ := by
    rw [hpoint, map_add]
    rfl
  let F (a : E) : E ≃L[ℝ] E :=
    if h : a ∈ ball 0 T.radius then T.tube_frame z a h else ContinuousLinearEquiv.refl ℝ E
  have hF (a : E) (ha : a ∈ ball 0 T.radius) : F a = T.tube_frame z a ha := by
    simp only [F, dite_eq_left ha]
  rw [← hF, ← hF, hvalue]

/-- All completed states in the new tube retain the original negative end. -/
theorem recenteredTube_map_at_start (b : State) (hb : b ∈ T.core)
    (x : State) (t : ChordInterval) :
    (recenteredTube T b hb).map x (chordStart, t) = T.map b (chordStart, t) := by
  rw [SpatialStripTube.map_at_start, ← SpatialStripTube.map_zero,
    recenteredTube_map_zero]

/-- All completed states in the new tube retain the original positive end. -/
theorem recenteredTube_map_at_finish (b : State) (hb : b ∈ T.core)
    (x : State) (t : ChordInterval) :
    (recenteredTube T b hb).map x (chordFinish, t) = T.map b (chordFinish, t) := by
  rw [SpatialStripTube.map_at_finish, ← SpatialStripTube.map_zero,
    recenteredTube_map_zero]

end JainFirst.Unconditional.ContinuationBreakingIndex
