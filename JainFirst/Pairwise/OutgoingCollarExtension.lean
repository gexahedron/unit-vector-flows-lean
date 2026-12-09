module

public import JainFirst.Pairwise.GlobalFlattenedHandle

@[expose] public noncomputable section

open Set Topology Filter TauCeti TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue

/-- Extend the final primitive by zero along the complete outgoing half-cylinder.
The splice lies strictly inside the already zero collar. -/
def outgoingPrimitive (R σ : ℝ) (z : TraceBase) : ℝ :=
  if z.1 < R / 32 then 0 else concreteFlattenedPrimitive R σ (R / 8) 1 z

theorem outgoingPrimitive_zero_near (R σ : ℝ) (z : TraceBase)
    (hz : z.1 < R / 32) : outgoingPrimitive R σ =ᶠ[𝓝 z] fun _ => 0 := by
  have ho : ∀ᶠ w : TraceBase in 𝓝 z, w.1 < R / 32 :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds hz
  filter_upwards [ho] with w hw
  simp [outgoingPrimitive, hw]

theorem outgoingPrimitive_eq_original {R : ℝ} (hR : 0 < R) (σ : ℝ)
    (z : TraceBase) (hz : -R / 16 < z.1) :
    outgoingPrimitive R σ z = concreteFlattenedPrimitive R σ (R / 8) 1 z := by
  unfold outgoingPrimitive
  split_ifs with h
  · have hh : |z.1| < (R / 8) / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact (flattenedPrimitive_zero_near (f := concreteGeneratingFunction R σ)
      (by positivity : 0 < R / 8) hh).eq_of_nhds.symm
  · rfl

theorem outgoingPrimitive_original_near {R : ℝ} (hR : 0 < R) (σ : ℝ)
    (z : TraceBase) (hz : -R / 16 < z.1) :
    outgoingPrimitive R σ =ᶠ[𝓝 z] concreteFlattenedPrimitive R σ (R / 8) 1 := by
  have ho : ∀ᶠ w : TraceBase in 𝓝 z, -R / 16 < w.1 :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hz
  filter_upwards [ho] with w hw
  exact outgoingPrimitive_eq_original hR σ w hw

theorem contDiffAt_outgoingPrimitive {R : ℝ} (hR : 0 < R) (σ : ℝ)
    (z : TraceBase) (hz : z.1 < R / 4) :
    ContDiffAt ℝ ∞ (outgoingPrimitive R σ) z := by
  by_cases h : z.1 < R / 32
  · exact contDiffAt_const.congr_of_eventuallyEq (outgoingPrimitive_zero_near R σ z h)
  · have hlo : -R / 16 < z.1 := by linarith [le_of_not_gt h]
    have hab : |z.1| < R / 4 := abs_lt.mpr ⟨by linarith, hz⟩
    exact (contDiffAt_concreteFlattenedPrimitive hR σ (R / 8) 1 z hab).congr_of_eventuallyEq
      (outgoingPrimitive_original_near hR σ z hlo)

/-- The extended outgoing graph in the actual complex coordinates. -/
def outgoingGraph (R σ : ℝ) (ν : ℂ) : TraceBase → ℂ × ℂ :=
  graphAreaChart (scaled R) σ ν ∘ differentialGraph (outgoingPrimitive R σ)

theorem outgoingGraph_product (R σ : ℝ) (ν : ℂ) (z : TraceBase)
    (hz : z.1 < R / 32) : outgoingGraph R σ ν z =
      (ν * (z.1 : ℂ), ν * (((σ * scaled R z.2 : ℝ) : ℂ) - Complex.I * (z.2 : ℂ))) := by
  have he := (outgoingPrimitive_zero_near R σ z hz).fderiv_eq (𝕜 := ℝ)
  simp [outgoingGraph, differentialGraph, graphAreaChart, he]

theorem outgoingGraph_eq_original {R : ℝ} (hR : 0 < R) (σ : ℝ) (ν : ℂ)
    (z : TraceBase) (hz : -R / 16 < z.1) :
    outgoingGraph R σ ν z = complexFlattenedGraph R σ 1 ν z := by
  have he := (outgoingPrimitive_original_near hR σ z hz).fderiv_eq (𝕜 := ℝ)
  simp only [outgoingGraph, complexFlattenedGraph, canonicalFlattenedGraph,
    concreteFlattenedGraph, Function.comp_apply, differentialGraph, he]

theorem contDiffAt_outgoingGraph {R : ℝ} (hR : 0 < R) (σ : ℝ) (ν : ℂ)
    (z : TraceBase) (hz : z.1 < R / 4) : ContDiffAt ℝ ∞ (outgoingGraph R σ ν) z :=
  (contDiff_graphAreaChart (contDiff_scaled R) σ ν).contDiffAt.comp z
    (contDiffAt_differentialGraph (contDiffAt_outgoingPrimitive hR σ z hz))

end JainFirst.Pairwise.GraphTrace
