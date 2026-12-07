module

public import JainFirst.Unconditional.Extraction.StripGauge
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# Native strip convergence: uniform convergence from charts, and its transfer

Blueprint action `collar-coverage--native-strip-convergence`.

* `TwoPointCharts I M`: any two points of `M` lie in the source of one extended chart. It holds
  for finite products of round spheres with their stereographic charts
  (`NativeStripConvergence/SphereCharts.lean`).
* `tendstoUniformlyOn_of_chartwise`: on a compact manifold with `TwoPointCharts`, uniform
  convergence in every chart whose source contains the limit values (the `k = 0` part of the
  native clause `AllChartMapConverges`) gives uniform convergence in the metric of `M` on compact
  sets. The values of `extChartAt` outside its source are unconstrained, so a compactness argument
  is needed: a cluster point `q` of the values and the limit value `p` lie in one chart, where the
  chart is injective and continuous.
* `tendstoUniformlyOn_comp_near`: uniform convergence on a compact set transfers through
  reparametrizations converging uniformly to the identity.
* `tendsto_of_collapses`: a collapsing sequence of maps sends a sequence converging away from the
  collapsed point to the target point.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology
open JainFirst.Unconditional.Extraction
open scoped Manifold Topology

namespace JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false

section Charts

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M) [MetricSpace M] [ChartedSpace H M]

/-- Any two points lie in the source of one extended chart. -/
def TwoPointCharts : Prop :=
  ∀ p q : M, ∃ y : M, p ∈ (extChartAt I y).source ∧ q ∈ (extChartAt I y).source

variable {I M}

/-- **Uniform convergence in `M` from the charts.** On a compact manifold whose atlas has
`TwoPointCharts`, uniform convergence of `extChartAt I y ∘ f m` to `extChartAt I y ∘ g` on every
compact subset of `A` whose `g`-image lies in the chart source gives uniform convergence of `f m`
to `g` on every compact subset of `A`. -/
theorem tendstoUniformlyOn_of_chartwise [CompactSpace M] (hTP : TwoPointCharts I M)
    {X : Type*} [PseudoMetricSpace X] {f : ℕ → X → M} {g : X → M} {A : Set X}
    (hg : ContinuousOn g A)
    (hchart : ∀ K ⊆ A, IsCompact K → ∀ y : M, (∀ w ∈ K, g w ∈ (extChartAt I y).source) →
      TendstoUniformlyOn (fun m w ↦ extChartAt I y (f m w)) (fun w ↦ extChartAt I y (g w))
        atTop K)
    {K : Set X} (hK : IsCompact K) (hKA : K ⊆ A) : TendstoUniformlyOn f g atTop K := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK]
  intro U hU w hw
  have hgK : ContinuousWithinAt g K w := (hg.mono hKA) w hw
  -- The values converge to `g w` along `atTop ×ˢ 𝓝[K] w`.
  have hlim : Tendsto (fun mx : ℕ × X ↦ f mx.1 mx.2) (atTop ×ˢ 𝓝[K] w) (𝓝 (g w)) := by
    apply tendsto_nhds_of_unique_mapClusterPt
    intro q hq
    obtain ⟨y, hp, hqs⟩ := hTP (g w) q
    set φ := extChartAt I y
    -- a compact neighbourhood of `w` in `K` whose image lies in the chart source
    have hpre : g ⁻¹' φ.source ∈ 𝓝[K] w :=
      hgK.preimage_mem_nhdsWithin ((isOpen_extChartAt_source y).mem_nhds hp)
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hpre
    set K' := K ∩ closedBall w (ρ / 2)
    have hK'c : IsCompact K' := hK.inter_right isClosed_closedBall
    have hK'src : ∀ x ∈ K', g x ∈ φ.source := fun x hx ↦
      hball ⟨closedBall_subset_ball (half_lt_self hρ) hx.2, hx.1⟩
    have hK'nhds : K' ∈ 𝓝[K] w :=
      inter_mem_nhdsWithin K (closedBall_mem_nhds w (half_pos hρ))
    have hunif := hchart K' (inter_subset_left.trans hKA) hK'c y hK'src
    -- the chart values converge to `φ (g w)`
    have hφlim : Tendsto (fun mx : ℕ × X ↦ φ (f mx.1 mx.2)) (atTop ×ˢ 𝓝[K] w)
        (𝓝 (φ (g w))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h1 := Metric.tendstoUniformlyOn_iff.1 hunif (ε / 2) (half_pos hε)
      have hφg : Tendsto (fun x ↦ φ (g x)) (𝓝[K] w) (𝓝 (φ (g w))) :=
        ((continuousAt_extChartAt' hp).tendsto).comp hgK
      have h2 : ∀ᶠ x in 𝓝[K] w, dist (φ (g x)) (φ (g w)) < ε / 2 ∧ x ∈ K' :=
        ((Metric.tendsto_nhds.1 hφg) (ε / 2) (half_pos hε)).and hK'nhds
      filter_upwards [h1.prod_mk h2] with mx hmx
      obtain ⟨hm, hx, hxK'⟩ := hmx
      have h3 := hm mx.2 hxK'
      calc dist (φ (f mx.1 mx.2)) (φ (g w))
          ≤ dist (φ (f mx.1 mx.2)) (φ (g mx.2)) + dist (φ (g mx.2)) (φ (g w)) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by rw [dist_comm] at h3; exact add_lt_add h3 hx
        _ = ε := add_halves ε
    -- `φ q` is a cluster point of the chart values, hence equals `φ (g w)`
    have hcl := hq.continuousAt_comp (continuousAt_extChartAt' hqs)
    have hφ : φ q = φ (g w) := eq_of_nhds_neBot (ClusterPt.mono hcl hφlim).neBot
    exact (extChartAt I y).injOn hqs hp hφ
  -- local uniform convergence
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
  have h1 : ∀ᶠ mx in atTop ×ˢ 𝓝[K] w, dist (f mx.1 mx.2) (g w) < ε / 2 :=
    (Metric.tendsto_nhds.1 hlim) (ε / 2) (half_pos hε)
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := eventually_prod_iff.1 h1
  have h2 : ∀ᶠ x in 𝓝[K] w, dist (g x) (g w) < ε / 2 :=
    (Metric.tendsto_nhds.1 hgK) (ε / 2) (half_pos hε)
  refine ⟨{x | pb x ∧ dist (g x) (g w) < ε / 2}, hpb.and h2, ?_⟩
  filter_upwards [hpa] with m hm x hx
  apply hεU
  calc dist (g x) (f m x) ≤ dist (g x) (g w) + dist (g w) (f m x) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hx.2 (by rw [dist_comm]; exact hpab hm hx.1)
    _ = ε := add_halves ε

end Charts

/-- **Transfer through near-identity reparametrizations.** If `H m → H₀` uniformly on a compact
set `C` on which `H₀` is continuous, and `φ m → id` uniformly on `S ⊆ C` with `φ m (S) ⊆ C`
eventually, then `H m ∘ φ m → H₀` uniformly on `S`. -/
theorem tendstoUniformlyOn_comp_near {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {H : ℕ → X → Y} {H₀ : X → Y} {C S : Set X} (hC : IsCompact C)
    (hH : TendstoUniformlyOn H H₀ atTop C) (hH₀ : ContinuousOn H₀ C) (hSC : S ⊆ C)
    {φ : ℕ → X → X} (hφC : ∀ᶠ m in atTop, MapsTo (φ m) S C)
    (hφ : TendstoUniformlyOn φ id atTop S) :
    TendstoUniformlyOn (fun m x ↦ H m (φ m x)) H₀ atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuousOn_iff.1
    (hC.uniformContinuousOn_of_continuous hH₀) (ε / 2) (half_pos hε)
  filter_upwards [hφC, Metric.tendstoUniformlyOn_iff.1 hφ δ hδ,
    Metric.tendstoUniformlyOn_iff.1 hH (ε / 2) (half_pos hε)] with m hmC hmφ hmH x hx
  have hφx := hmC hx
  calc dist (H₀ x) (H m (φ m x)) ≤ dist (H₀ x) (H₀ (φ m x)) + dist (H₀ (φ m x)) (H m (φ m x)) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hδε x (hSC hx) _ hφx (hmφ x hx)) (hmH _ hφx)
    _ = ε := add_halves ε

/-- A collapsing sequence of maps of the sphere sends a sequence converging to a point other than
the collapsed one to the target point. -/
theorem tendsto_of_collapses {g : ℕ → OnePoint ℂ → OnePoint ℂ} {q p : OnePoint ℂ}
    (hc : Collapses g q p) {x : ℕ → OnePoint ℂ} {x₀ : OnePoint ℂ}
    (hx : Tendsto x atTop (𝓝 x₀)) (hne : x₀ ≠ q) :
    Tendsto (fun m ↦ g m (x m)) atTop (𝓝 p) := by
  obtain ⟨V, hV, hVc, hVq⟩ := exists_mem_nhds_isClosed_subset
    (isOpen_compl_singleton.mem_nhds hne)
  intro U hU
  have h : ∀ᶠ m in atTop, g m (x m) ∈ U := by
    filter_upwards [hc V hVc.isCompact hVq U hU, hx.eventually_mem hV] with m hm hxm
    exact hm hxm
  exact h

end JainFirst.Unconditional.NativeStripConvergence
