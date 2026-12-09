module

public import JainFirst.NativeInterface.PolygonWeightedWindow
public import JainFirst.NativeInterface.PolygonSmoothCore
public import TauCeti.Analysis.Sobolev.GraphStep.Basic

/-! Actual compactly supported interior test sections lie in the original
polygon completion, with their exact weighted derivative slots. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {n : ℕ} {d : Domain n} {S : SobolevData} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (F : Fin (n + 1) → ℂ → Submodule ℝ V)

/-- A literal smooth displacement supported in the physical interior
represents a state of the original weighted completion for every trace plane family. -/
theorem exists_polygonW1p_of_compactInterior (hS : S.Valid d) {ξ : ℂ → V}
    (hξ : ContDiffOn ℝ ∞ ξ d.surface) {K : Set ℂ} (hK : IsCompact K)
    (hKd : K ⊆ Floer.openDisc) (hSupp : tsupport ξ ⊆ K) :
    ∃ b : PolygonW1p S d F p,
      (b.val : ℂ → V × V × V) =ᵐ[S.measure] weightedJet S d ξ := by
  let f := weightedJet S d ξ
  have hDisc := DiscBoundaryExpansion.openDisc_subset_surface d
  have hKds : K ⊆ d.surface := hKd.trans hDisc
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
  have hPlanes : ∀ i w, w ∈ d.side i → ξ w ∈ F i w := by
    intro i w hw
    have hbd : w ∈ Floer.discBoundary := by
      have he : w ∈ ⋃ i, d.side i := mem_iUnion.2 ⟨i, hw⟩
      rw [DiscBoundaryExpansion.originalSides_partition d] at he
      exact he.2
    have hn : w ∉ tsupport ξ := fun hx ↦ (not_lt_of_ge (mem_sphere_zero_iff_norm.1 hbd).ge)
      (mem_ball_zero_iff.1 (hKd (hSupp hx)))
    rw [image_eq_zero_of_notMem_tsupport hn]
    exact (F i w).zero_mem
  have hb : b ∈ polygonCore S d F p :=
    ⟨ξ, hξ, ⟨K, hK, hKds, hSupp⟩, hPlanes, hMem.coeFn_toLp⟩
  exact ⟨⟨b, Submodule.le_topologicalClosure _ (Submodule.subset_span hb)⟩, hMem.coeFn_toLp⟩

/-- Every interior distributional test for the actual polygon weak
adjoint has a literal completed map-direction lift. -/
theorem exists_polygonW1p_testJet (hS : S.Valid d) (Ω : Opens ℂ)
    (hΩ : (Ω : Set ℂ) ⊆ Floer.openDisc) (φ : 𝓓(Ω, V)) :
    ∃ b : PolygonW1p S d F p,
      (b.val : ℂ → V × V × V) =ᵐ[S.measure] weightedJet S d (φ : ℂ → V) :=
  exists_polygonW1p_of_compactInterior F hS (φ.contDiff.contDiffOn)
    φ.hasCompactSupport (φ.tsupport_subset.trans hΩ) subset_rfl

end JainFirst.NativeInterface
