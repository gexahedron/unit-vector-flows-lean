module

public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Lift
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.GraphEmbedding
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.GraphGradient
import all JainFirst.StripCompactnessRescaling

/-!
# Values and derivative bounds for the translated graph

Converging neck readings and residual shifts give local uniform graph
convergence. Adding these two coordinates costs at most one in the
derivative bound, independently of their values.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold NNReal Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open StripCompactness Floer Extraction.SmallEnergy ContinuationEndWindowPassage
  ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

local notation "R2" => (ℝ × ℝ)
local notation "W" => relativeBall

local notation "L" => Complex.equivRealProdCLM

theorem lifted_values {a b : ℕ → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    (hb : Tendsto b atTop (𝓝 b₀)) {w : ℕ → R2 → M} {v : R2 → M} {U : Set R2}
    (hval : TendstoLocallyUniformlyOn w v atTop U) :
    TendstoLocallyUniformlyOn (fun n ↦ lifted (a n) (b n) (w n)) (lifted a₀ b₀ v)
      atTop U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff] at hval ⊢
  intro ε hε z hz
  obtain ⟨B,hB,h⟩ := hval ε hε z hz
  refine ⟨B,hB,?_⟩
  filter_upwards [h,Metric.tendsto_nhds.1 ha ε hε,Metric.tendsto_nhds.1 hb ε hε]
    with n hn h₁ h₂ y hy
  simp only [lifted, ContinuationHomotopySmallEnergy.frozenFamilyLift, Prod.dist_eq,
    dist_add_left,dist_self,max_lt_iff]
  exact ⟨⟨(dist_comm _ _).trans_lt h₁,hε⟩,⟨(dist_comm _ _).trans_lt h₂,hε⟩,hn y hy⟩

omit [IsManifold I ∞ M] in
theorem lifted_gradient {i : M → Y} (hi : ContMDiff I 𝓘(ℝ, Y) 1 i)
    (a b : ℕ → ℝ) (w : ℕ → R2 → M)
    (hw : ∀ n, ContMDiffOn 𝓘(ℝ, R2) I ∞ (w n) closedStrip)
    {Q : Set ℂ} (hQS : Q ⊆ complexStrip)
    (hGrad : ∃ B, ∀ n, ∀ q ∈ L '' Q,
      ‖fderivWithin ℝ (i ∘ w n) closedStrip q‖ ≤ B) :
    ∃ B, ∀ n, ∀ z ∈ Q, ‖fderivWithin ℝ
      ((Prod.map (id : R2 → R2) (Prod.map (id : R2 → R2) i)) ∘
        lifted (a n) (b n) (w n) ∘ L) complexStrip z‖ ≤ B := by
  obtain ⟨B,hB⟩ := hGrad
  refine ⟨1 + max B 0, fun n z hz ↦ ?_⟩
  let f := i ∘ w n
  let g (q : R2) : R2 × (R2 × Y) := ((a n,0),q+(b n,0),f q)
  have hzR : L z ∈ closedStrip := hQS hz
  have hd : DifferentiableWithinAt ℝ f closedStrip (L z) :=
    ((contMDiffOn_iff_contDiffOn.1
      (hi.comp_contMDiffOn ((hw n).of_le (by simp)))).differentiableOn_one) _ hzR
  have hu := uniqueDiffOn_closedStrip _ hzR
  have hD : ‖fderivWithin ℝ g closedStrip (L z)‖ ≤ 1 + max B 0 := by
    let r : R2 → R2 × (R2 × Y) := fun q ↦ (0,id q,f q)
    have hgr : g = fun q ↦ r q + ((a n,0),(b n,0),0) := by
      ext q <;> simp [g,r]
    rw [hgr]
    erw [fderivWithin_add_const (𝕜 := ℝ) (f := r) ((a n,0),(b n,0),0)]
    change ‖fderivWithin ℝ (fun q ↦ ((0 : R2),id q,f q)) closedStrip (L z)‖ ≤ _
    rw [(differentiableWithinAt_const (0 : R2)).fderivWithin_prodMk (differentiableWithinAt_id.prodMk hd) hu,
      differentiableWithinAt_id.fderivWithin_prodMk hd hu, fderivWithin_id hu,
      fderivWithin_const_apply]
    simp only [ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero]
    refine max_le (by linarith [le_max_right B 0]) (max_le (by simp) ?_)
    exact (hB n (L z) (mem_image_of_mem L hz)).trans (by linarith [le_max_left B 0])
  have hpre : L ⁻¹' closedStrip = complexStrip := rfl
  have hchain := Complex.equivRealProdCLM.comp_right_fderivWithin (f := g) (s := closedStrip)
    (x := z) (by rw [hpre]; exact Extraction.uniqueDiffOn_complexStrip z (hQS hz))
  rw [hpre] at hchain
  change ‖fderivWithin ℝ (g ∘ L) complexStrip z‖ ≤ _
  rw [hchain]
  calc _ ≤ _ * ‖(L : ℂ →L[ℝ] R2)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ _ * 1 := mul_le_mul_of_nonneg_left EquationPassage.norm_equivRealProdCLM_le (norm_nonneg _)
    _ = _ := mul_one _
    _ ≤ _ := hD

end JainFirst.Unconditional.CompactHomotopyEquationPassage
