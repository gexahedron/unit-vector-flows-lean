module

public import JainFirst.Floer.V4.PolygonCharts.ChordFlowRawEnd
public import JainFirst.Floer.V4.PolygonCharts.HalfStripTargetFirstJet
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-! Bounded chart jets give bounded jets of the original physical end map. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E H M V W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} (P : StripData form) (hform : form.IsNondegenerate)

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1)
local notation "Hₛ" => 𝓘(ℝ, ℝ × ℝ)

include hform

omit [ProperSpace V] in
/-- The original forward Hamiltonian flow and target embedding are smooth in
the time and local coordinates used on the end. -/
theorem contDiffOn_chordFlowChartTarget
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {r : M → W}
    (hr : ContMDiff I 𝓘(ℝ, W) ∞ r) :
    ContDiffOn ℝ ∞ (fun p : ℝ × V ↦ r (chordFlow P 0 p.1 (ψ.symm p.2)))
      ((univ : Set ℝ) ×ˢ ψ.target) := by
  have ht : ContMDiff 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × V → ℝ) :=
    contDiff_fst.contMDiff
  have hy : ContMDiff 𝓘(ℝ, ℝ × V) 𝓘(ℝ, V) ∞ (Prod.snd : ℝ × V → V) :=
    contDiff_snd.contMDiff
  have hψ : ContMDiffOn 𝓘(ℝ, ℝ × V) I ∞ (ψ.symm ∘ Prod.snd)
      ((univ : Set ℝ) ×ˢ ψ.target) :=
    ψ.symm.contMDiffOn.comp hy.contMDiffOn (fun _ hp ↦ hp.2)
  exact (hr.comp_contMDiffOn ((chordFlow_contMDiff P hform).comp_contMDiffOn
    (((contMDiff_const (c := (0 : ℝ))).prodMk ht).contMDiffOn.prodMk hψ))).contDiffOn

/-- Along either actual end, a bounded first jet in the decaying chart gives
a bounded full first jet of the original physical map. The inverse chart is
used on its genuine source, and the time-dependent flow is restored exactly. -/
theorem exists_chordFlowRawEnd_targetFirstJet_bound
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {x : M}
    (hx : x ∈ ψ.source) (hzero : ψ x = 0) {r : M → W}
    (hr : ContMDiff I 𝓘(ℝ, W) ∞ r) {u : ℝ × ℝ → M} {l : Filter ℝ}
    (hu : ∀ᶠ s in l, ∀ t ∈ Ioo (0 : ℝ) 1, ContMDiffAt Hₛ I ∞ u (s, t))
    (hlim : Tendsto (chordFlowRawEnd P u) (l ×ˢ 𝓟 T) (𝓝 x))
    {C : ℝ} (hC : 0 ≤ C)
    (hjet : ∀ᶠ s in l, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖fderivWithin ℝ (ψ ∘ chordFlowRawEnd P u) S (s, t)‖ ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in l, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖fderiv ℝ (r ∘ u) (s, t)‖ ≤ B := by
  let v := chordFlowRawEnd P u
  let f := ψ ∘ v
  let g (p : ℝ × V) := r (chordFlow P 0 p.1 (ψ.symm p.2))
  have htarget : (0 : V) ∈ ψ.target := hzero ▸ ψ.map_source hx
  have hflim : Tendsto f (l ×ˢ 𝓟 T) (𝓝 0) := by
    rw [← hzero]
    exact (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hx)).continuousAt.tendsto.comp hlim
  have hsource : ∀ᶠ s in l, ∀ t ∈ T, v (s, t) ∈ ψ.source :=
    eventually_prod_principal_iff.1 (hlim.eventually (ψ.open_source.mem_nhds hx))
  have hv (q : ℝ × ℝ) (hq : ContMDiffAt Hₛ I ∞ u q) :
      ContMDiffAt Hₛ I ∞ v q := by
    have ht : ContMDiff Hₛ 𝓘(ℝ, ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
      contDiff_snd.contMDiff
    exact (chordFlow_contMDiff P hform).contMDiffAt.comp q
      ((ht.prodMk (contMDiff_const (c := (0 : ℝ)))).contMDiffAt.prodMk hq)
  have hfjet : ∀ᶠ s in l, ∀ t ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ f (s, t) ∧ ‖fderiv ℝ f (s, t)‖ ≤ C := by
    filter_upwards [hu, hsource, hjet] with s hs hsrc hj t ht
    have hvs := hv (s, t) (hs t ht)
    have hf := (ψ.contMDiffOn.contMDiffAt
      (ψ.open_source.mem_nhds (hsrc t (Ioo_subset_Icc_self ht)))).comp (s, t) hvs
    refine ⟨hf.contDiffAt.differentiableAt (by simp), ?_⟩
    have hS : S ∈ 𝓝 (s, t) := prod_mem_nhds univ_mem (Icc_mem_nhds ht.1 ht.2)
    simpa only [fderivWithin_of_mem_nhds hS] using hj t ht
  obtain ⟨B, hB, hb⟩ := exists_halfStrip_targetFirstJet_bound g ψ.open_target htarget
    ((contDiffOn_chordFlowChartTarget P hform ψ hr).of_le (by simp)) hflim hC hfjet
  refine ⟨B, hB, ?_⟩
  filter_upwards [hu, hsource, hb] with s hs hsrc hbound t ht
  have hnear : ∀ᶠ z in 𝓝 (s, t), v z ∈ ψ.source :=
    (hv (s, t) (hs t ht)).continuousAt.preimage_mem_nhds
      (ψ.open_source.mem_nhds (hsrc t (Ioo_subset_Icc_self ht)))
  have heq : (fun q : ℝ × ℝ ↦ g (q.2, f q)) =ᶠ[𝓝 (s, t)] r ∘ u := by
    filter_upwards [hnear] with q hq
    change r (chordFlow P 0 q.2 (ψ.symm (ψ (v q)))) = r (u q)
    have hinv : ψ.symm (ψ (v q)) = v q := ψ.left_inv hq
    exact (congrArg (fun y : M ↦ r (chordFlow P 0 q.2 y)) hinv).trans
      (congrArg r (chordFlowRawEnd_recover P hform u q))
  rw [← heq.fderiv_eq]
  exact hbound t ht

end JainFirst.Floer.V4
