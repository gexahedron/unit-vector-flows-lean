module

public import JainFirst.Floer.V4.PolygonCharts.ChordFlowRawFirstJet
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-! The forward Hamiltonian flow preserves decay of the longitudinal end derivative. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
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

/-- The genuine forward flow restores the original map. The source's
longitudinal direction does not differentiate its time coordinate. -/
theorem exists_chordFlowRawEnd_longitudinal_bound
    (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞) {x : M}
    (hx : x ∈ ψ.source) (hzero : ψ x = 0) {r : M → W}
    (hr : ContMDiff I 𝓘(ℝ,W) ∞ r) {u : ℝ × ℝ → M} {l : Filter ℝ}
    (hu : ∀ᶠ s in l, ∀ t ∈ Ioo (0 : ℝ) 1, ContMDiffAt Hₛ I ∞ u (s,t))
    (hlim : Tendsto (chordFlowRawEnd P u) (l ×ˢ 𝓟 T) (𝓝 x)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in l, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖fderiv ℝ (r ∘ u) (s,t) (1,0)‖ ≤
        B * ‖fderivWithin ℝ (ψ ∘ chordFlowRawEnd P u) S (s,t) (1,0)‖ := by
  let v := chordFlowRawEnd P u
  let f := ψ ∘ v
  let g (q : ℝ × V) := r (chordFlow P 0 q.1 (ψ.symm q.2))
  have hzeroT : (0 : V) ∈ ψ.target := hzero ▸ ψ.map_source hx
  obtain ⟨ρ,hρ,hρT⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ψ.open_target.mem_nhds hzeroT)
  have hG : ContDiffOn ℝ ∞ g ((univ : Set ℝ) ×ˢ ψ.target) :=
    contDiffOn_chordFlowChartTarget P hform ψ hr
  have hC := hG.continuousOn_fderiv_of_isOpen (isOpen_univ.prod ψ.open_target) (by simp)
  let K := T ×ˢ closedBall (0 : V) ρ
  have hKT : K ⊆ (univ : Set ℝ) ×ˢ ψ.target := fun _ hq ↦ ⟨mem_univ _, hρT hq.2⟩
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall (0 : V) ρ)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hC.mono hKT)
  refine ⟨max B 0,le_max_right _ _,?_⟩
  have hflim : Tendsto f (l ×ˢ 𝓟 T) (𝓝 0) := by
    rw [← hzero]
    exact (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hx)).continuousAt.tendsto.comp hlim
  have hsource : ∀ᶠ s in l, ∀ t ∈ T, v (s,t) ∈ ψ.source :=
    eventually_prod_principal_iff.1 (hlim.eventually (ψ.open_source.mem_nhds hx))
  have hsmall : ∀ᶠ s in l, ∀ t ∈ T, f (s,t) ∈ closedBall 0 ρ :=
    eventually_prod_principal_iff.1 (hflim.eventually (closedBall_mem_nhds _ hρ))
  filter_upwards [hu,hsource,hsmall] with s hs hsrc hball t ht
  let q : ℝ × ℝ := (s,t)
  have hv : ContMDiffAt Hₛ I ∞ v q := by
    have htime : ContMDiff Hₛ 𝓘(ℝ,ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd.contMDiff
    exact (chordFlow_contMDiff P hform).contMDiffAt.comp q
      ((htime.prodMk (contMDiff_const (c := (0 : ℝ)))).contMDiffAt.prodMk (hs t ht))
  have hf := (ψ.contMDiffOn.contMDiffAt
    (ψ.open_source.mem_nhds (hsrc t (Ioo_subset_Icc_self ht)))).comp q hv
  have hD : DifferentiableAt ℝ f q := hf.contDiffAt.differentiableAt (by simp)
  have hy : (t,f q) ∈ K := ⟨Ioo_subset_Icc_self ht,hball t (Ioo_subset_Icc_self ht)⟩
  have hg := (hG.contDiffAt ((isOpen_univ.prod ψ.open_target).mem_nhds (hKT hy))).differentiableAt (by simp)
  have hnear : ∀ᶠ z in 𝓝 q, v z ∈ ψ.source :=
    hv.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds (hsrc t (Ioo_subset_Icc_self ht)))
  have heq : (fun z : ℝ × ℝ ↦ g (z.2,f z)) =ᶠ[𝓝 q] r ∘ u := by
    filter_upwards [hnear] with z hz
    change r (chordFlow P 0 z.2 (ψ.symm (ψ (v z)))) = r (u z)
    exact (congrArg (fun y : M ↦ r (chordFlow P 0 z.2 y)) (ψ.left_inv hz)).trans
      (congrArg r (chordFlowRawEnd_recover P hform u z))
  have hInner := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q) |>.prodMk hD.hasFDerivAt
  have hOuter := (hg.hasFDerivAt.comp q hInner).fderiv
  have hS : S ∈ 𝓝 q := prod_mem_nhds univ_mem (Icc_mem_nhds ht.1 ht.2)
  have hEq := DFunLike.congr_fun hOuter (1,0)
  change fderiv ℝ (fun z : ℝ × ℝ ↦ g (z.2,f z)) q (1,0) =
    (fderiv ℝ g (t,f q)) (0,fderiv ℝ f q (1,0)) at hEq
  rw [← heq.fderiv_eq]
  change ‖fderiv ℝ (fun z : ℝ × ℝ ↦ g (z.2,f z)) q (1,0)‖ ≤
    max B 0 * ‖fderivWithin ℝ f S q (1,0)‖
  rw [hEq,fderivWithin_of_mem_nhds hS]
  exact ((fderiv ℝ g (t,f q)).le_opNorm _).trans (by
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right ((hB _ hy).trans (le_max_left _ _)) (norm_nonneg _))

end JainFirst.Floer.V4
