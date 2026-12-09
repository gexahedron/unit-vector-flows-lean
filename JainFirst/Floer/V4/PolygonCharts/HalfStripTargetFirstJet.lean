module

public import JainFirst.Floer.V4.PolygonCharts.ChordFlowRawLimit
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Prod

/-! Returning a bounded end jet through the original time-dependent target map. -/

public noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A smooth time-dependent target formula preserves bounded first jets along
a tail converging uniformly to its chart origin. Its time variable ranges over
the original compact width. -/
theorem exists_halfStrip_targetFirstJet_bound (g : ℝ × V → W) {U : Set V}
    (hU : IsOpen U) (hzero : (0 : V) ∈ U)
    (hg : ContDiffOn ℝ 1 g ((univ : Set ℝ) ×ˢ U))
    {f : ℝ × ℝ → V} {l : Filter ℝ}
    (hlim : Tendsto f (l ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hjet : ∀ᶠ s in l, ∀ t ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ f (s, t) ∧ ‖fderiv ℝ f (s, t)‖ ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in l, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖fderiv ℝ (fun q : ℝ × ℝ ↦ g (q.2, f q)) (s, t)‖ ≤ B := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU 0 hzero
  let K : Set (ℝ × V) := Icc (0 : ℝ) 1 ×ˢ closedBall 0 (r / 2)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 (r / 2))
  have hKU : K ⊆ (univ : Set ℝ) ×ˢ U := by
    intro p hp
    exact ⟨mem_univ _, hrU (closedBall_subset_ball (by linarith : r / 2 < r) hp.2)⟩
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    ((hg.continuousOn_fderiv_of_isOpen (isOpen_univ.prod hU) le_rfl).mono hKU)
  let M := max 0 A
  have hM : 0 ≤ M := le_max_left _ _
  have hsmall : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖f (s, t)‖ ≤ r / 2 := by
    have h := hlim.eventually (Metric.ball_mem_nhds (0 : V) (half_pos hr))
    exact (eventually_prod_principal_iff.1 h).mono fun s hs t ht ↦
      (mem_ball_zero_iff.1 (hs t ht)).le
  have htime : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  refine ⟨M * (1 + C), mul_nonneg hM (by positivity), ?_⟩
  filter_upwards [hjet, hsmall] with s hs hfs t ht
  let q : ℝ × ℝ := (s, t)
  have hp : (t, f q) ∈ K := ⟨Ioo_subset_Icc_self ht,
    mem_closedBall_zero_iff.2 (hfs t (Ioo_subset_Icc_self ht))⟩
  have hgd := (hg.contDiffAt ((isOpen_univ.prod hU).mem_nhds (hKU hp))).differentiableAt (by simp)
  have hjoint := hasFDerivAt_snd.prodMk (hs t ht).1.hasFDerivAt
  have hd := (hgd.hasFDerivAt.comp q hjoint).fderiv
  have hprod : ‖(ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ f q)‖ ≤ 1 + C := by
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    exact max_le (htime.trans (le_add_of_nonneg_right hC))
      ((hs t ht).2.trans (le_add_of_nonneg_left zero_le_one))
  change ‖fderiv ℝ (g ∘ fun x : ℝ × ℝ ↦ (x.2, f x)) q‖ ≤ M * (1 + C)
  rw [hd]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ((hA (t, f q) hp).trans (le_max_right _ _)) hprod (norm_nonneg _) hM)

end JainFirst.Floer.V4
