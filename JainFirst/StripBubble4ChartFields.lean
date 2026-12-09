module

public import JainFirst.HigherJetCoordinateTransport
import all JainFirst.HigherJetCoordinateTransport

/-!
# Joint source and target coefficients in fixed boundary charts

A fixed smooth target chart transports smoothness and convergence of the full
source-dependent coefficient field. The canonical and adapted charts need only
overlap near the value under consideration.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.HigherConvergence

set_option backward.isDefEq.respectTransparency false

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Fixed target-chart transport preserves joint source and target smoothness. -/
theorem contDiffOn_domain_chartPushforward
    (p : M) (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    {J : ℂ → SmoothAlmostComplexStructure I M}
    (hA : ContDiffOn ℝ ∞ (fun q : ℂ × E ↦ (J q.1).inChart p q.2)
      (univ ×ˢ (extChartAt I p).target)) :
    ContDiffOn ℝ ∞
      (fun q : ℂ × V ↦ (J q.1).chartPushforward ψ.toOpenPartialHomeomorph q.2)
      (univ ×ˢ (smoothChartTransition p ψ).source) := by
  let a := smoothChartTransition p ψ
  intro q hq
  have ha := contDiffAt_transition a hq.2
  have hb := contDiffAt_transition a.symm (a.map_source hq.2)
  have hc : ContDiffAt ℝ ∞ (fun q : ℂ × V ↦ (q.1, a q.2)) q :=
    contDiffAt_fst.prodMk (ha.comp q contDiffAt_snd)
  have hAn : ContDiffAt ℝ ∞ (fun q : ℂ × E ↦ (J q.1).inChart p q.2)
      (q.1, a q.2) := hA.contDiffAt
    ((isOpen_univ.prod (isOpen_extChartAt_target p)).mem_nhds
      ⟨mem_univ _, mem_extChart_target_of_mem_transition p ψ hq.2⟩)
  have hd := ((hb.fderiv_right (m := ∞) (by simp)).comp q
    (ha.comp q contDiffAt_snd)).clm_comp
      ((hAn.comp q hc).clm_comp
        ((ha.fderiv_right (m := ∞) (by simp)).comp q contDiffAt_snd))
  apply hd.contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hq
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact pushedForward_eq p ψ (J z.1) hz.2

/-- Fixed target-chart transport preserves convergence of every joint source
and target derivative. There is no source-independence assumption. -/
theorem tendstoContDiffAt_domain_chartPushforward
    (p : M) (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    {J : ℕ → ℂ → SmoothAlmostComplexStructure I M}
    {J₀ : ℂ → SmoothAlmostComplexStructure I M}
    (hA : ∀ n, ContDiffOn ℝ ∞ (fun q : ℂ × E ↦ (J n q.1).inChart p q.2)
      (univ ×ˢ (extChartAt I p).target))
    (hA₀ : ContDiffOn ℝ ∞ (fun q : ℂ × E ↦ (J₀ q.1).inChart p q.2)
      (univ ×ˢ (extChartAt I p).target))
    (hconv : ∀ k : ℕ, ∀ q ∈ univ ×ˢ (extChartAt I p).target,
      TendstoContDiffAt ℝ k (fun n (q : ℂ × E) ↦ (J n q.1).inChart p q.2)
        (fun q : ℂ × E ↦ (J₀ q.1).inChart p q.2) atTop q)
    (k : ℕ) (q : ℂ × V) (hq : q.2 ∈ (smoothChartTransition p ψ).source) :
    TendstoContDiffAt ℝ k
      (fun n (q : ℂ × V) ↦ (J n q.1).chartPushforward ψ.toOpenPartialHomeomorph q.2)
      (fun q : ℂ × V ↦ (J₀ q.1).chartPushforward ψ.toOpenPartialHomeomorph q.2) atTop q := by
  let a := smoothChartTransition p ψ
  let c (q : ℂ × V) := (q.1, a q.2)
  let U : Set (ℂ × V) := univ ×ˢ a.source
  have hU : IsOpen U := isOpen_univ.prod a.open_source
  have hqU : q ∈ U := ⟨mem_univ _, hq⟩
  have hc (z : ℂ × V) (hz : z ∈ U) : ContDiffAt ℝ k c z :=
    contDiffAt_fst.prodMk ((contDiffAt_transition a hz.2).comp z contDiffAt_snd
      |>.of_le (by simp))
  have hcoeff (n : ℕ) (z : ℂ × V) (hz : z ∈ U) :
      ContDiffAt ℝ k (fun q : ℂ × E ↦ (J n q.1).inChart p q.2) (c z) :=
    ((hA n).contDiffAt ((isOpen_univ.prod (isOpen_extChartAt_target p)).mem_nhds
      ⟨mem_univ _, mem_extChart_target_of_mem_transition p ψ hz.2⟩)).of_le
        (show (k : ℕ∞ω) ≤ ∞ by simp)
  have hzero (z : ℂ × V) (hz : z ∈ U) :
      ContDiffAt ℝ k (fun q : ℂ × E ↦ (J₀ q.1).inChart p q.2) (c z) :=
    (hA₀.contDiffAt ((isOpen_univ.prod (isOpen_extChartAt_target p)).mem_nhds
      ⟨mem_univ _, mem_extChart_target_of_mem_transition p ψ hz.2⟩)).of_le (by simp)
  have hcA := (hconv k (c q)
    ⟨mem_univ _, mem_extChart_target_of_mem_transition p ψ hq⟩).comp
      (hc q hqU).tendstoContDiffAt_const
      (tendsto_snd.eventually (hU.mem_nhds hqU) |>.mono fun z hz ↦ hcoeff z.1 z.2 hz)
      (tendsto_snd.eventually (hU.mem_nhds hqU) |>.mono fun z hz ↦ hc z.2 hz)
      (hzero q hqU) (hc q hqU)
  let L (z : ℂ × V) := fderiv ℝ a.symm (a z.2)
  let R (z : ℂ × V) := fderiv ℝ a z.2
  have hL (z : ℂ × V) (hz : z ∈ U) : ContDiffAt ℝ k L z :=
    (((contDiffAt_transition a.symm (a.map_source hz.2)).fderiv_right
      (m := ∞) (by simp)).comp z
        ((contDiffAt_transition a hz.2).comp z contDiffAt_snd)).of_le (by simp)
  have hR (z : ℂ × V) (hz : z ∈ U) : ContDiffAt ℝ k R z :=
    (((contDiffAt_transition a hz.2).fderiv_right (m := ∞) (by simp)).comp z
      contDiffAt_snd).of_le (by simp)
  have heA : ∀ᶠ z : ℕ × (ℂ × V) in atTop ×ˢ 𝓝 q,
      ContDiffAt ℝ k (fun q : ℂ × V ↦ (J z.1 q.1).inChart p (a q.2)) z.2 := by
    filter_upwards [tendsto_snd.eventually (hU.mem_nhds hqU)] with z hz
    exact (hcoeff z.1 z.2 hz).comp z.2 (hc z.2 hz)
  have heR : ∀ᶠ z : ℕ × (ℂ × V) in atTop ×ˢ 𝓝 q, ContDiffAt ℝ k R z.2 :=
    tendsto_snd.eventually (hU.mem_nhds hqU) |>.mono fun z hz ↦ hR z.2 hz
  have heL : ∀ᶠ z : ℕ × (ℂ × V) in atTop ×ˢ 𝓝 q, ContDiffAt ℝ k L z.2 :=
    tendsto_snd.eventually (hU.mem_nhds hqU) |>.mono fun z hz ↦ hL z.2 hz
  have hAR := tendstoContDiffAt_clm_comp hcA (hR q hqU).tendstoContDiffAt_const
    heA heR ((hzero q hqU).comp q (hc q hqU)) (hR q hqU)
  have h := tendstoContDiffAt_clm_comp (hL q hqU).tendstoContDiffAt_const hAR heL
    ((heA.and heR).mono fun _ hz ↦ hz.1.clm_comp hz.2) (hL q hqU)
    (((hzero q hqU).comp q (hc q hqU)).clm_comp (hR q hqU))
  dsimp only [L, R, c, Function.comp_def] at h
  exact h.congr_of_eqOn (hU.mem_nhds hqU)
    (Eventually.of_forall fun n z hz ↦ (pushedForward_eq p ψ (J n z.1) hz.2).symm)
    (fun z hz ↦ (pushedForward_eq p ψ (J₀ z.1) hz.2).symm)

end JainFirst.HigherConvergence
