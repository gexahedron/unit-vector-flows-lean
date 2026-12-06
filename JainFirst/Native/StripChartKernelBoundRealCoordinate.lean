module

public import JainFirst.Native.StripChartIndexTwoRealCoordinate
public import TauCeti.Analysis.Fredholm.LevelSet.Basic
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.V2.Strips
import all Mathlib.Topology.ClusterPt
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# A native real coordinate from a two-dimensional kernel bound

A continuous injective neck curve has no isolated image points. On an
actual realized native strip chart, the normalized translation vector is
a nonzero full-kernel vector. A full kernel bound of two therefore leaves
only full index one or two. Index one would make the actual
quotient point isolated, so the neck curve forces index two.

This uses only an upper bound on the actual native kernel. It does not
identify independently selected section derivatives or their indices.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Analysis.NativeCurveLocalFullness

set_option autoImplicit false

/-- A continuous injective curve on an open real ray cannot pass through
an isolated target point. No separation assumption on the target is needed. -/
theorem not_isolated_of_continuous_injective_ray
    {Q : Type*} [TopologicalSpace Q] {N : ℝ} (q : Ioi N → Q)
    (hContinuous : Continuous q) (hInjective : Injective q) (r : Ioi N) :
    ¬ IsOpen ({q r} : Set Q) := by
  intro hOpen
  have hPreimage : q ⁻¹' ({q r} : Set Q) = {r} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, hInjective.eq_iff]
  have hRay : IsOpen ({r} : Set (Ioi N)) := by
    rw [← hPreimage]
    exact hContinuous.isOpen_preimage _ hOpen
  have hReal : IsOpen ({(r : ℝ)} : Set ℝ) := by
    simpa only [image_singleton] using isOpen_Ioi.isOpenMap_subtype_val _ hRay
  exact not_isOpen_singleton (r : ℝ) hReal

end JainFirst.Analysis.NativeCurveLocalFullness

namespace JainFirst.NativeInterface.V2.StripChart

open JainFirst.Floer JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance kernelBoundCoordinateExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : PairData (form := form)} {L₀ L₁ : Set M}
  {input output : Chord A L₀ L₁} {δ : ℝ} {lower upper : BraneData I M}

/-- Full index one on the supplied realized chart gives an open singleton
at its actual quotient point. The proof uses the literal sliced equation. -/
theorem isolated_of_full_index_one
    (c : StripChart A input output 4 δ) (hReal : c.Realized A input output lower upper)
    (b : {x : c.slice.ker // c.sectionMap x.val = 0})
    (hb : b ∈ c.quotientChart.source)
    (hOne : (fderiv ℝ c.sectionMap b.val.val).index = 1) :
    IsOpen ({c.quotientChart b} : Set (StripModuli input output)) := by
  let : NormedAddCommGroup c.slice.ker := by
    let N := c.slice.ker.normedAddCommGroup
    have htop : (inferInstance : TopologicalSpace c.slice.ker) =
        N.toMetricSpace.toUniformSpace.toTopologicalSpace := by rfl
    exact
      { toNorm := N.toNorm
        toAddCommGroup := c.slice.ker.addCommGroup
        toMetricSpace := N.toMetricSpace.replaceTopology htop
        dist_eq := N.dist_eq }
  let : NormedSpace ℝ c.slice.ker :=
    { __ := c.slice.ker.module
      norm_smul_le a x := norm_smul_le a (x.val : StripW1p δ c.planes 4) }
  let : CompleteSpace (StripW1p δ c.planes 4) := Submodule.topologicalClosure.completeSpace _
  let : CompleteSpace c.slice.ker := c.slice.isClosed_ker.completeSpace_coe
  have hbRegion : b.val.val ∈ c.region := by rwa [hReal.2.2.1] at hb
  obtain ⟨_, _, hFD, hSurj, hIndex⟩ := hReal.2.2.2.2 b.val.val hbRegion b.property
  obtain ⟨_, _, _, _, hFred, hSliceIndex, _⟩ := hIndex
  let L : c.slice.ker →L[ℝ] StripLp (E := E) 4 :=
    (fderiv ℝ c.sectionMap b.val.val).comp c.slice.ker.subtypeL
  have hInclusion : HasFDerivAt
      (c.slice.ker.subtypeL : c.slice.ker → StripW1p δ c.planes 4)
      c.slice.ker.subtypeL b.val := c.slice.ker.subtypeL.hasFDerivAt
  have hFDslice : HasFDerivAt (fun x : c.slice.ker ↦ c.sectionMap x.val) L b.val :=
    hFD.comp b.val hInclusion
  have hZero : L.index = 0 := by
    rw [hSliceIndex, hOne]
    norm_num
  have hAcc : ¬ AccPt b.val (𝓟 {x : c.slice.ker | c.sectionMap x.val = 0}) :=
    not_accPt_levelSet_of_index_eq_zero hFDslice
      (LinearMap.range_eq_top.mpr hSurj) hFred.finite_ker hZero
  have hIsolated : IsOpen ({b} : Set {x : c.slice.ker // c.sectionMap x.val = 0}) := by
    apply (isOpen_singleton_iff_punctured_nhds b).mpr
    apply (nhds_ne_subtype_eq_bot_iff
      (S := {x : c.slice.ker | c.sectionMap x.val = 0}) (x := b)).mpr
    exact not_neBot.mp hAcc
  simpa only [image_singleton] using c.quotientChart.isOpen_image_of_subset_source
    hIsolated (singleton_subset_iff.mpr hb)

/-- A two-dimensional upper bound on the actual full kernel suffices at
a nonisolated native quotient point. The index is derived, not transferred
from an independently chosen chart. -/
theorem full_index_two_of_kernel_le_two_of_not_isolated
    (c : StripChart A input output 4 δ) (hReal : c.Realized A input output lower upper)
    (b : {x : c.slice.ker // c.sectionMap x.val = 0})
    (hb : b ∈ c.quotientChart.source)
    (hBound : Module.finrank ℝ (fderiv ℝ c.sectionMap b.val.val).ker ≤ 2)
    (hNonisolated : ¬ IsOpen ({c.quotientChart b} : Set (StripModuli input output))) :
    (fderiv ℝ c.sectionMap b.val.val).index = 2 := by
  let D : StripW1p δ c.planes 4 →L[ℝ] StripLp (E := E) 4 :=
    fderiv ℝ c.sectionMap b.val.val
  have hbRegion : b.val.val ∈ c.region := by rwa [hReal.2.2.1] at hb
  obtain ⟨_, _, _, hSurj, hSlice⟩ := hReal.2.2.2.2 b.val.val hbRegion b.property
  obtain ⟨hNorm, hKernel, _, hFred, _, _, _⟩ := hSlice
  have hFullSurj : Surjective D := by
    intro y
    obtain ⟨x, hx⟩ := hSurj y
    exact ⟨x.val, hx⟩
  let : FiniteDimensional ℝ D.ker := hFred.finite_ker
  have hKerNe : D.ker ≠ ⊥ := by
    intro hBot
    have hInjective : Injective D := LinearMap.ker_eq_bot.1 hBot
    have hOrbitZero := hInjective (hKernel.trans (map_zero D).symm)
    have hBad : (0 : ℝ) = 1 := by
      simpa only [hOrbitZero, map_zero] using hNorm
    exact zero_ne_one hBad
  have hLower : 1 ≤ Module.finrank ℝ D.ker :=
    (Submodule.one_le_finrank_iff (R := ℝ) (S := D.ker)).2 hKerNe
  have hFullDim := ContinuousLinearMap.index_of_surjective D hFullSurj
  change Module.finrank ℝ D.ker ≤ 2 at hBound
  change D.index = 2
  by_contra hTwo
  have hOne : D.index = 1 := by omega
  exact hNonisolated (c.isolated_of_full_index_one hReal b hb hOne)

/-- The kernel bound and nonisolation give real coordinates for the exact
strip represented by this same realized chart, at the same weight. -/
theorem exists_realCoordinate_at_strip_of_kernel_le_two_of_not_isolated
    (c : StripChart A input output 4 δ) (hReal : c.Realized A input output lower upper)
    (g : Strip input output) (hn : g.Nonstationary)
    (hMap : c.map 0 = g.map) (h0 : (0 : StripW1p δ c.planes 4) ∈ c.region)
    (hZero : c.sectionMap 0 = 0)
    (hBound : Module.finrank ℝ (fderiv ℝ c.sectionMap 0).ker ≤ 2)
    (hNonisolated : ¬ IsOpen ({stripPoint A input output ⟨g, hn⟩} :
      Set (StripModuli input output))) :
    ∃ e : OpenPartialHomeomorph (StripModuli input output) ℝ,
      stripPoint A input output ⟨g, hn⟩ ∈ e.source ∧ e (stripPoint A input output ⟨g, hn⟩) = 0 := by
  have hb : (⟨0, hZero⟩ : {x : c.slice.ker // c.sectionMap x.val = 0}) ∈
      c.quotientChart.source := by
    rw [hReal.2.2.1]
    exact h0
  have hNon : ¬ IsOpen ({c.quotientChart ⟨0, hZero⟩} : Set (StripModuli input output)) := by
    rwa [c.quotient_zero_eq_stripPoint hReal g hn hMap h0 hZero]
  have hIndex := c.full_index_two_of_kernel_le_two_of_not_isolated hReal
    ⟨0, hZero⟩ hb hBound hNon
  exact c.exists_realCoordinate_at_strip_of_full_index_two hReal g hn hMap h0 hZero hIndex

end JainFirst.NativeInterface.V2.StripChart
