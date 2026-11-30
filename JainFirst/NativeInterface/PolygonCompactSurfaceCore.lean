module

public import JainFirst.NativeInterface.PolygonWeightedWindow
public import JainFirst.NativeInterface.PolygonSmoothCore

/-! Smooth compactly supported fields meeting the curved boundary traces produce actual polygon states. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {n : ℕ} {d : Domain n} {S : SobolevData} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (F : Fin (n + 1) → ℂ → Submodule ℝ V)

/-- A smooth field with compact support in the punctured closed surface
represents a state in the original weighted polygon completion when it satisfies
the exact trace planes. -/
theorem exists_polygonW1p_of_compactSurface (hS : S.Valid d) {ξ : ℂ → V}
    (hξ : ContDiffOn ℝ ∞ ξ d.surface) {K : Set ℂ} (hK : IsCompact K)
    (hKds : K ⊆ d.surface) (hSupp : tsupport ξ ⊆ K)
    (hPlanes : ∀ i w, w ∈ d.side i → ξ w ∈ F i w) :
    ∃ b : PolygonW1p S d F p,
      (b.val : ℂ → V × V × V) =ᵐ[S.measure] weightedJet S d ξ := by
  let f := weightedJet S d ξ
  have hDisc := DiscBoundaryExpansion.openDisc_subset_surface d
  have hMeas : MeasurableSet K := hK.isClosed.measurableSet
  have hD := hξ.continuousOn_fderivWithin d.uniqueDiffOn_surface (by simp)
  have hf : ContinuousOn f d.surface :=
    hS.2.2.1.continuousOn.smul (hξ.continuousOn.prodMk
      ((hD.clm_apply hS.1.continuousOn).prodMk (hD.clm_apply hS.2.1.continuousOn)))
  have hM : AEStronglyMeasurable f S.measure :=
    (hf.mono hDisc).aestronglyMeasurable isOpen_ball.measurableSet
  let : IsFiniteMeasure (S.measure.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact polygonMeasure_lt_top_of_compact hS hK hKds⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := f) (hf.mono hKds)
  have hMemK : MemLp f p (S.measure.restrict K) := MemLp.of_bound hM.restrict C (by
    filter_upwards [ae_restrict_mem hMeas] with w hw using hC w hw)
  have hMem : MemLp f p S.measure := ((memLp_indicator_iff_restrict hMeas.nullMeasurableSet).2
    hMemK).ae_eq (by
      filter_upwards [ae_mem_polygonOpenDisc S] with w hw
      by_cases h : w ∈ K
      · exact indicator_of_mem h f
      · have hno : w ∉ tsupport ξ := fun hx ↦ h (hSupp hx)
        have hn : d.surface ∈ 𝓝 w := mem_of_superset (isOpen_ball.mem_nhds hw) hDisc
        change K.indicator f w = weightedJet S d ξ w
        rw [indicator_of_notMem h, weightedJet, fderivWithin_of_mem_nhds hn,
          fderiv_of_notMem_tsupport ℝ hno, image_eq_zero_of_notMem_tsupport hno]
        simp
        rfl)
  let b := hMem.toLp f
  have hb : b ∈ polygonCore S d F p :=
    ⟨ξ, hξ, ⟨K, hK, hKds, hSupp⟩, hPlanes, hMem.coeFn_toLp⟩
  exact ⟨⟨b, Submodule.le_topologicalClosure _ (Submodule.subset_span hb)⟩, hMem.coeFn_toLp⟩

end JainFirst.NativeInterface
