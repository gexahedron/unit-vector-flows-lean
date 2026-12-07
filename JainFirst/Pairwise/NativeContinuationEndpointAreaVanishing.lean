module

public import JainFirst.Pairwise.NativeContinuationEndpointAreaBound
public import JainFirst.Pairwise.ContinuationChartCaps
import all JainFirst.Floer.StripDomain

/-!
# Uniform endpoint observables on the original compactified strip

Every continuous scalar observable tends uniformly to its value at a constant
original endpoint. Applying this to the planar graph primitive makes the shear
correction of the actual end caps vanish. The proof uses the original full
compactification and imposes no uniform decay rate or derivative bound.
-/

@[expose] public noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M : Type*} [MetricSpace M]

/-- Uniform scalar readback at the original positive end, on the full
transverse interval (and its clamped extension). -/
theorem eventually_scalar_readback_atInput
    (u : C(ChordInterval × ChordInterval, M)) {x : M}
    (hend : ∀ t, u (chordFinish, t) = x)
    {F : M → ℝ} (hF : ContinuousAt F x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ t : ℝ, |F (stripMap u (s, t)) - F x| < ε := by
  have hn : F ⁻¹' ball (F x) ε ∈ 𝓝 x :=
    hF.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hε))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hn
  have hu := Metric.tendstoUniformly_iff.mp (tendstoUniformly_stripMap_atTop u) δ hδ
  filter_upwards [hu] with s hs
  intro t
  have hnear : stripMap u (s, t) ∈ ball x δ := by
    simpa only [stripMap, hend, mem_ball, dist_comm] using hs (chordParameter t)
  exact (by simpa only [mem_preimage, mem_ball, Real.dist_eq] using hsub hnear)

/-- Uniform scalar readback at the original negative end, with the same
literal compactified map and complete endpoint. -/
theorem eventually_scalar_readback_atOutput
    (u : C(ChordInterval × ChordInterval, M)) {x : M}
    (hend : ∀ t, u (chordStart, t) = x)
    {F : M → ℝ} (hF : ContinuousAt F x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atBot, ∀ t : ℝ, |F (stripMap u (s, t)) - F x| < ε := by
  have hn : F ⁻¹' ball (F x) ε ∈ 𝓝 x :=
    hF.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hε))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hn
  have hu := Metric.tendstoUniformly_iff.mp (tendstoUniformly_stripMap_atBot u) δ hδ
  filter_upwards [hu] with s hs
  intro t
  have hnear : stripMap u (s, t) ∈ ball x δ := by
    simpa only [stripMap, hend, mem_ball, dist_comm] using hs (chordParameter t)
  exact (by simpa only [mem_preimage, mem_ball, Real.dist_eq] using hsub hnear)

end JainFirst.Floer
