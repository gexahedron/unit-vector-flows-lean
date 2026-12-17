module

public import JainFirst.HigherJetFixedTransport
public import JainFirst.HigherConvergenceCharts

/-!
# Changing the canonical target chart on a fixed relative window

Joint convergence of values supplies eventual common chart domains and smoothness.
The fixed target-transition estimate then transports local all-order bounds from
one canonical chart to any other containing the same limit value.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.HigherConvergence

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Joint value convergence into a target chart gives one eventual common relative
chart domain, on which every smooth map of the sequence has smooth coordinates. -/
theorem exists_eventual_smooth_chart_window {S : Set ℂ} {x : ℂ} {m p : M}
    (hmp : m ∈ (extChartAt I p).source) {u : ℕ → ℂ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (u n) S)
    (hlim : Tendsto (fun q : ℕ × ℂ => u q.1 q.2) (atTop ×ˢ 𝓝[S] x) (𝓝 m)) :
    ∃ r > 0, ∀ᶠ n in atTop,
      MapsTo (u n) (S ∩ ball x r) (extChartAt I p).source ∧
      ContDiffOn ℝ ∞ (extChartAt I p ∘ u n) (S ∩ ball x r) := by
  let χ := extChartAt I p
  have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ χ χ.source := by
    simpa only [χ, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := p))
  obtain ⟨P, hP, V, hV, hnear⟩ := eventually_prod_iff.1
    (hlim.eventually ((isOpen_extChartAt_source p).mem_nhds hmp))
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhdsWithin_iff.1 hV
  refine ⟨r, hr, hP.mono fun n hn => ?_⟩
  have hm : MapsTo (u n) (S ∩ ball x r) χ.source :=
    fun z hz => hnear hn (hrV ⟨hz.2, hz.1⟩)
  exact ⟨hm, contMDiffOn_iff_contDiffOn.1
    (hχ.comp ((hu n).mono inter_subset_left) hm)⟩

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- Local bounds in one canonical chart imply local bounds in every canonical chart
containing the limit value. A common source radius is retained for every order. -/
theorem exists_local_canonical_jets_change_chart {S : Set ℂ} (hS : UniqueDiffOn ℝ S)
    {x : ℂ} {m p q : M} (hmp : m ∈ (extChartAt I p).source)
    (hmq : m ∈ (extChartAt I q).source) {u : ℕ → ℂ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (u n) S)
    (hlim : Tendsto (fun a : ℕ × ℂ => u a.1 a.2) (atTop ×ˢ 𝓝[S] x) (𝓝 m))
    (hjets : ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ S ∩ closedBall x r,
      ‖iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) S z‖ ≤ B) :
    ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ S ∩ closedBall x r,
      ‖iteratedFDerivWithin ℝ k (extChartAt I q ∘ u n) S z‖ ≤ B := by
  let χ := extChartAt I p
  let η := extChartAt I q
  let U := χ.target ∩ χ.symm ⁻¹' η.source
  have hχs : ContMDiffOn 𝓘(ℝ, E) I ∞ χ.symm χ.target := contMDiffOn_extChartAt_symm p
  have hη : ContMDiffOn I 𝓘(ℝ, E) ∞ η η.source := by
    simpa only [η, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := q))
  have hU : IsOpen U := hχs.continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_target p) (isOpen_extChartAt_source q)
  have hmU : χ m ∈ U := ⟨χ.map_source hmp, by simpa only [mem_preimage, χ.left_inv hmp] using hmq⟩
  have hτ : ContDiffOn ℝ ∞ (η ∘ χ.symm) U := contMDiffOn_iff_contDiffOn.1
    (hη.comp (hχs.mono inter_subset_left) (fun _ hz => hz.2))
  obtain ⟨r, hr, hw⟩ := exists_eventual_smooth_chart_window hmp hu hlim
  have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ χ χ.source := by
    simpa only [χ, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := p))
  have hf : Tendsto (fun a : ℕ × ℂ => χ (u a.1 a.2))
      (atTop ×ˢ 𝓝[S] x) (𝓝 (χ m)) :=
    (hχ.continuousOn.continuousAt ((isOpen_extChartAt_source p).mem_nhds hmp)).tendsto.comp hlim
  have hb := exists_local_jets_comp_target hS hU hmU hτ
    ⟨r, hr, hw.mono fun n hn => hn.2⟩ hf hjets
  apply exists_local_jets_congr hr (hw.mono fun n hn => ?_) hb
  intro z hz
  exact congrArg η (χ.left_inv (hn.1 hz))

end JainFirst.HigherConvergence
