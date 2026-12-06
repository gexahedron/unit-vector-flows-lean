module

public import JainFirst.Native.StripAnalysis.SliceIndex
public import Mathlib.Analysis.Normed.Module.Convex

/-! A genuine local chart of an isolated quotient point has zero model.
For a chart modelled on the exact normalized phase-restricted derivative
kernel, the full original Fredholm operator therefore has index one. -/

@[expose] public noncomputable section

open Function Manifold Module Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The model of an open chart at an isolated actual point is the zero
vector space, rather than merely a selected zero-dimensional subset. -/
theorem finrank_eq_zero_of_isolated_open_chart
    {Q X : Type} [TopologicalSpace Q]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (chart : OpenPartialHomeomorph Q X) (q : Q)
    (hq : q ∈ chart.source) (hZero : chart q = 0)
    (hIso : IsOpen ({q} : Set Q)) : finrank ℝ X = 0 := by
  have hOpen : IsOpen ({(0 : X)} : Set X) := by
    simpa only [Set.image_singleton, hZero] using
      chart.isOpen_image_of_subset_source hIso (singleton_subset_iff.mpr hq)
  have hAll : ({(0 : X)} : Set X) = univ :=
    IsClopen.eq_univ ⟨isClosed_singleton, hOpen⟩ (singleton_nonempty _)
  have hZero' (x : X) : x = 0 := by
    have hx : x ∈ ({(0 : X)} : Set X) := by rw [hAll]; trivial
    exact mem_singleton_iff.mp hx
  let : Subsingleton X := ⟨fun x y ↦ (hZero' x).trans (hZero' y).symm⟩
  exact finrank_zero_of_subsingleton

/-- A normalized translation kernel and an actual native quotient chart
on the exact sliced kernel force full Fredholm index one at an isolated
quotient point. No index or dimension hypothesis is assumed. -/
theorem index_eq_one_of_isolated_phase_kernel_chart
    {W Y Q : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Q]
    (D : W →L[ℝ] Y) (slice : W →L[ℝ] ℝ) (orbit : W)
    (hNorm : slice orbit = 1) (hKernel : D orbit = 0)
    (hFred : D.IsFredholm) (hOn : Surjective D)
    (chart : OpenPartialHomeomorph Q (D.comp slice.ker.subtypeL).ker) (q : Q)
    (hq : q ∈ chart.source) (hZero : chart q = 0)
    (hIso : IsOpen ({q} : Set Q)) : D.index = 1 := by
  let L := D.comp slice.ker.subtypeL
  have hDim : finrank ℝ L.ker = 0 :=
    finrank_eq_zero_of_isolated_open_chart chart q hq hZero hIso
  obtain ⟨hReal, hSurj⟩ :=
    stripIndexRealization_of_normalized_kernel D slice orbit hNorm hKernel hFred
  have hIndex : L.index = D.index - 1 := hReal.2.2.2.2.2.1
  have hZero' : L.index = 0 := by
    rw [ContinuousLinearMap.index_of_surjective L (hSurj hOn), hDim, Nat.cast_zero]
  omega

end JainFirst.Native.StripAnalysis

/-- info: 'JainFirst.Native.StripAnalysis.finrank_eq_zero_of_isolated_open_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.finrank_eq_zero_of_isolated_open_chart

/-- info: 'JainFirst.Native.StripAnalysis.index_eq_one_of_isolated_phase_kernel_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.index_eq_one_of_isolated_phase_kernel_chart
