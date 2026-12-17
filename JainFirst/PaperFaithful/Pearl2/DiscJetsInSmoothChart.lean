module

public import JainFirst.Floer.DiscAnalysis
public import JainFirst.Floer.SpatialJetOperations
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-! The all-order unbubbled disc convergence transfers to the exact
smooth coordinate chart in which a normalized equation is written. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private theorem eventually_mapsTo_of_uniform_on_compact {X M : Type}
    [TopologicalSpace X] [MetricSpace M] {K : Set X} (hK : IsCompact K) {U : Set M} (hU : IsOpen U)
    {u : ℕ → X → M} {v : X → M} (hv : ContinuousOn v K) (hvU : MapsTo v K U)
    (h : TendstoUniformlyOn u v atTop K) : ∀ᶠ n in atTop, MapsTo (u n) K U := by
  obtain ⟨ε, hε, hN⟩ := (hK.image_of_continuousOn hv).exists_thickening_subset_open hU hvU.image_subset
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with n hn x hx
  exact hN (Metric.mem_thickening_iff.2 ⟨v x, mem_image_of_mem v hx, by
    simpa only [dist_comm] using hn x hx⟩)

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A single smooth target chart containing the limiting closed disc
also contains the reparametrized discs eventually and reads all their
within-disc derivatives with compact-uniform convergence. -/
theorem discJets_tendstoUniformlyOn_inSmoothChart
    (ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞) {S : Set ℂ} (hS : IsCompact S)
    (huniq : UniqueDiffOn ℝ S) {u : ℕ → ℂ → M} {v : ℂ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (u n) S) (hv : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v S)
    (hvψ : MapsTo v S ψ.source) (hlim : TendstoUniformlyOn u v atTop S)
    (hjets : ∀ (x : M) (K : Set ℂ), IsCompact K → K ⊆ S ∩ v ⁻¹' (extChartAt I x).source →
      ∀ k : ℕ, TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I x ∘ u n) S)
        (iteratedFDerivWithin ℝ k (extChartAt I x ∘ v) S) atTop K) :
    (∀ᶠ n in atTop, MapsTo (u n) S ψ.source) ∧ ∀ k,
      TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (ψ ∘ u n) S)
        (iteratedFDerivWithin ℝ k (ψ ∘ v) S) atTop S := by
  have huψ := eventually_mapsTo_of_uniform_on_compact hS ψ.open_source hv.continuousOn hvψ hlim
  refine ⟨huψ, fun k ↦ (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hS).1 ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_filter]
  intro x hx
  let p := v x
  let χ := extChartAt I p
  have hχ₀ : p ∈ χ.source := mem_extChartAt_source p
  have hχU : IsOpen χ.source := isOpen_extChartAt_source p
  have hχT : IsOpen χ.target := isOpen_extChartAt_target p
  have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ χ χ.source := by
    simpa only [χ, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := p))
  have hχs : ContMDiffOn 𝓘(ℝ, E) I ∞ χ.symm χ.target := contMDiffOn_extChartAt_symm p
  have hnear : v ⁻¹' χ.source ∈ 𝓝[S] x := (hv.continuousOn x hx) (hχU.mem_nhds hχ₀)
  obtain ⟨r, hr, hrSub⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  let K := S ∩ closedBall x (r / 2)
  let T := S ∩ ball x r
  have hK : IsCompact K := hS.inter_right isClosed_closedBall
  have hKS : K ⊆ S := inter_subset_left
  have hKT : K ⊆ T := fun z hz ↦ ⟨hz.1, closedBall_subset_ball (by linarith only [hr]) hz.2⟩
  have hTS : T ⊆ S := inter_subset_left
  have hvT : MapsTo v T χ.source := fun z hz ↦ hrSub ⟨hz.2, hz.1⟩
  have hvχ := hvT.mono_left hKT
  have huχ := eventually_mapsTo_of_uniform_on_compact hK hχU (hv.continuousOn.mono hKS) hvχ
    (hlim.mono hKS)
  let U := χ.target ∩ χ.symm ⁻¹' ψ.source
  let g := ψ ∘ χ.symm
  have hU : IsOpen U := hχs.continuousOn.isOpen_inter_preimage hχT ψ.open_source
  have hg : ContDiffOn ℝ ∞ g U := contMDiffOn_iff_contDiffOn.1
    (ψ.contMDiffOn.comp (hχs.mono inter_subset_left) fun _ hz ↦ hz.2)
  have hMap (f : ℂ → M) (hfχ : MapsTo f K χ.source) (hfψ : MapsTo f K ψ.source) :
      MapsTo (χ ∘ f) K U := fun z hz ↦
    ⟨χ.map_source (hfχ hz), by simpa only [mem_preimage, comp_apply, χ.left_inv (hfχ hz)] using hfψ hz⟩
  have hSmooth (f : ℂ → M) (hf : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ f S)
      (hfχ : MapsTo f K χ.source) (z : ℂ) (hz : z ∈ K) :
      ContDiffWithinAt ℝ ∞ (χ ∘ f) S z :=
    contMDiffWithinAt_iff_contDiffWithinAt.1
      ((hχ.contMDiffAt (hχU.mem_nhds (hfχ hz))).comp_contMDiffWithinAt z (hf z (hKS hz)))
  have hV₀ : ContDiffOn ℝ ∞ (χ ∘ v) T :=
    contMDiffOn_iff_contDiffOn.1 (hχ.comp (hv.mono hTS) hvT)
  have hclose (f : ℂ → W) (z : ℂ) (hz : z ∈ K) (j : ℕ) :
      iteratedFDerivWithin ℝ j f T z = iteratedFDerivWithin ℝ j f S z := by
    apply iteratedFDerivWithin_congr_set _ j
    filter_upwards [isOpen_ball.mem_nhds (hKT hz).2] with y hy
    simp [T, hy]
  have hJ (j : ℕ) : TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ j (χ ∘ u n) T)
      (iteratedFDerivWithin ℝ j (χ ∘ v) T) atTop K := by
    have hj := hjets p K hK (fun _ hz ↦ ⟨hKS hz, hvχ hz⟩) j
    have hf (f : ℂ → E) (z : ℂ) (hz : z ∈ K) :
        iteratedFDerivWithin ℝ j f T z = iteratedFDerivWithin ℝ j f S z := by
      apply iteratedFDerivWithin_congr_set _ j
      filter_upwards [isOpen_ball.mem_nhds (hKT hz).2] with y hy
      simp [T, hy]
    exact (hj.congr (.of_forall fun n z hz ↦ (hf (χ ∘ u n) z hz).symm)).congr_right
      (fun z hz ↦ (hf (χ ∘ v) z hz).symm)
  have hcomp := tendstoUniformlyOn_iteratedFDerivWithin_comp_fixed (huniq.inter isOpen_ball)
    hK hKT hU hg
    hV₀ (hMap v hvχ (hvψ.mono_left hKS))
    ((huχ.and huψ).mono fun n hn ↦ hMap (u n) hn.1 (hn.2.mono_left hKS))
    (huχ.mono fun n hn z hz ↦ (hSmooth (u n) (hu n) hn z hz).mono hTS) hJ k
  have hRead (f : ℂ → M) (hf : ContinuousOn f S) (hfχ : MapsTo f K χ.source)
      (z : ℂ) (hz : z ∈ K) :
      iteratedFDerivWithin ℝ k (g ∘ χ ∘ f) T z = iteratedFDerivWithin ℝ k (ψ ∘ f) S z := by
    have he : g ∘ χ ∘ f =ᶠ[𝓝[S] z] ψ ∘ f := by
      filter_upwards [(hf z (hKS hz)) (hχU.mem_nhds (hfχ hz))] with w hw
      exact congrArg ψ (χ.left_inv hw)
    exact (hclose (g ∘ χ ∘ f) z hz k).trans
      (he.iteratedFDerivWithin_eq (he.self_of_nhdsWithin (hKS hz)) k)
  have hKJets := (hcomp.congr (huχ.mono fun n hn z hz ↦
    hRead (u n) (hu n).continuousOn hn z hz)).congr_right
      (hRead v hv.continuousOn hvχ)
  have hKnear : K ∈ 𝓝[S] x := inter_mem self_mem_nhdsWithin
    (nhdsWithin_le_nhds (closedBall_mem_nhds x (by positivity)))
  exact (tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.1 hKJets).mono_right (le_principal_iff.2 hKnear)

end JainFirst.Floer
