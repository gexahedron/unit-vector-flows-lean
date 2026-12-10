module

public import JainFirst.Unconditional.ContinuationInjectivity.Alignment
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesPhysical

/-!
# The original physical component positions

These maps are the original `shiftedPhysicalMap` used by the retained
physical phases.  Exterior comparison implies compact-open convergence
on the full source plane: the transverse coordinate is already clamped
by `stripMap`.  All source shifts have the original continuation signs.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationInjectivity

open JainFirst.Floer JainFirst.NativeInterface.V2
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

/-- Translation in the original component-position convention. -/
def physicalShift {M : Type*} [TopologicalSpace M]
    (a : ℝ) (m : C(Point, M)) : C(Point, M) :=
  ⟨fun z ↦ m (z - (a, 0)), m.continuous.comp (continuous_id.sub continuous_const)⟩

@[simp] theorem physicalShift_apply {M : Type*} [TopologicalSpace M]
    (a : ℝ) (m : C(Point, M)) (z : Point) :
    physicalShift a m z = m (z - (a, 0)) := rfl

@[simp] theorem physicalShift_zero {M : Type*} [TopologicalSpace M]
    (m : C(Point, M)) : physicalShift 0 m = m := by
  ext z
  change m (z - (0 : Point)) = m z
  rw [sub_zero]

/-- Compact-open continuity of translation on the original physical maps. -/
theorem continuous_physicalShift {M : Type*} [TopologicalSpace M] :
    Continuous (fun p : ℝ × C(Point, M) ↦ physicalShift p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp (continuous_fst.snd.prodMk
    (continuous_snd.sub (continuous_fst.fst.prodMk continuous_const)))

@[simp] theorem physicalShift_shiftedPhysicalMap {M : Type} [MetricSpace M]
    (a b : ℝ) (m : C(Square, M)) :
    physicalShift a (shiftedPhysicalMap b m) = shiftedPhysicalMap (a + b) m := by
  ext z
  change stripMap m ((z - (a, 0)) - (b, 0)) = stripMap m (z - (a + b, 0))
  congr 1
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

variable {M : Type} [MetricSpace M]

/-- The negative component converges in the original physical topology
along every cofinal filter, using the full exterior comparison only. -/
theorem tendsto_negative_physicalMaps
    (u : C(Square, M)) (N : ℝ) (g : ∀ R : ℝ, N ≤ R → C(Square, M))
    (hOuter : ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ hR : N ≤ R, ∀ (s : ℝ) (t : ChordInterval), s ≤ -(R / 2) - 1 →
        dist (g R hR (stripParameter s, t)) (u (stripParameter (s + R), t)) < ε)
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (hNeck : ∀ i, N ≤ length i) :
    Tendsto (fun i ↦ shiftedPhysicalMap (length i) (g (length i) (hNeck i))) p
      (𝓝 (shiftedPhysicalMap 0 u)) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
  intro S hS
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  obtain ⟨a, ha⟩ := hS.bddAbove_image
    (show ContinuousOn (fun z : Point ↦ |z.1|) S from continuous_fst.abs.continuousOn)
  filter_upwards [hLength.eventually (hOuter ε hε),
    hLength.eventually (eventually_ge_atTop (2 * (a + 1)))] with i hClose hLen z hz
  have hza := ha (mem_image_of_mem _ hz)
  have h := hClose (hNeck i) (z.1 - length i) (chordParameter z.2)
    (by linarith [(abs_le.1 hza).2])
  rw [sub_add_cancel] at h
  change dist (stripMap u (z - (0, 0)))
    (stripMap (g (length i) (hNeck i)) (z - (length i, 0))) < ε
  simpa only [stripMap, Prod.fst_sub, Prod.snd_sub, sub_zero, dist_comm] using h

/-- Positive component convergence, retaining the original sign `-R`
in the physical recentering map. -/
theorem tendsto_positive_physicalMaps
    (u : C(Square, M)) (N : ℝ) (g : ∀ R : ℝ, N ≤ R → C(Square, M))
    (hOuter : ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ hR : N ≤ R, ∀ (s : ℝ) (t : ChordInterval), R / 2 + 1 ≤ s →
        dist (g R hR (stripParameter s, t)) (u (stripParameter (s - R), t)) < ε)
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (hNeck : ∀ i, N ≤ length i) :
    Tendsto (fun i ↦ shiftedPhysicalMap (-(length i)) (g (length i) (hNeck i))) p
      (𝓝 (shiftedPhysicalMap 0 u)) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
  intro S hS
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  obtain ⟨a, ha⟩ := hS.bddAbove_image
    (show ContinuousOn (fun z : Point ↦ |z.1|) S from continuous_fst.abs.continuousOn)
  filter_upwards [hLength.eventually (hOuter ε hε),
    hLength.eventually (eventually_ge_atTop (2 * (a + 1)))] with i hClose hLen z hz
  have hza := ha (mem_image_of_mem _ hz)
  have h := hClose (hNeck i) (z.1 + length i) (chordParameter z.2)
    (by linarith [(abs_le.1 hza).1])
  rw [add_sub_cancel_right] at h
  change dist (stripMap u (z - (0, 0)))
    (stripMap (g (length i) (hNeck i)) (z - (-(length i), 0))) < ε
  simpa only [stripMap, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_neg_eq_add, dist_comm] using h

/-- Every sufficiently late negative recovery belongs to any prescribed
open physical neighbourhood of its original autonomous component. -/
theorem eventually_negative_physical_neighbourhood
    (u : C(Square, M)) (N : ℝ) (g : ∀ R : ℝ, N ≤ R → C(Square, M))
    (hOuter : ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ hR : N ≤ R, ∀ (s : ℝ) (t : ChordInterval), s ≤ -(R / 2) - 1 →
        dist (g R hR (stripParameter s, t)) (u (stripParameter (s + R), t)) < ε)
    {U : Set C(Point, M)} (hU : IsOpen U) (hu : shiftedPhysicalMap 0 u ∈ U) :
    ∀ᶠ R : ℝ in atTop, ∀ hR : N ≤ R, shiftedPhysicalMap R (g R hR) ∈ U := by
  let Z := Ici N
  let length : Z → ℝ := Subtype.val
  let p : Filter Z := Filter.comap length atTop
  have hConv := tendsto_negative_physicalMaps u N g hOuter length
    (show Tendsto length p atTop from tendsto_comap) (fun z ↦ z.property)
  have hMem : ∀ᶠ z : Z in p, shiftedPhysicalMap z.val (g z.val z.property) ∈ U :=
    hConv.eventually (hU.mem_nhds hu)
  obtain ⟨S, hS, hSub⟩ := Filter.mem_comap.1 hMem
  filter_upwards [hS] with R hR
  intro hThreshold
  exact hSub (show length (⟨R, hThreshold⟩ : Z) ∈ S from hR)

/-- The same neighbourhood conclusion for the original positive
component, with no change to the original source or physical maps. -/
theorem eventually_positive_physical_neighbourhood
    (u : C(Square, M)) (N : ℝ) (g : ∀ R : ℝ, N ≤ R → C(Square, M))
    (hOuter : ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ hR : N ≤ R, ∀ (s : ℝ) (t : ChordInterval), R / 2 + 1 ≤ s →
        dist (g R hR (stripParameter s, t)) (u (stripParameter (s - R), t)) < ε)
    {U : Set C(Point, M)} (hU : IsOpen U) (hu : shiftedPhysicalMap 0 u ∈ U) :
    ∀ᶠ R : ℝ in atTop, ∀ hR : N ≤ R, shiftedPhysicalMap (-R) (g R hR) ∈ U := by
  let Z := Ici N
  let length : Z → ℝ := Subtype.val
  let p : Filter Z := Filter.comap length atTop
  have hConv := tendsto_positive_physicalMaps u N g hOuter length
    (show Tendsto length p atTop from tendsto_comap) (fun z ↦ z.property)
  have hMem : ∀ᶠ z : Z in p, shiftedPhysicalMap (-z.val) (g z.val z.property) ∈ U :=
    hConv.eventually (hU.mem_nhds hu)
  obtain ⟨S, hS, hSub⟩ := Filter.mem_comap.1 hMem
  filter_upwards [hS] with R hR
  intro hThreshold
  exact hSub (show length (⟨R, hThreshold⟩ : Z) ∈ S from hR)

end JainFirst.Unconditional.ContinuationInjectivity
