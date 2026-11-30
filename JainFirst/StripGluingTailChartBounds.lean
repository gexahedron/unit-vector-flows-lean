module

public import JainFirst.StripGluingChartBounds
import all JainFirst.StripGluingChartBounds

/-! Change to a prescribed chart on the observed half-strip alone. Smoothness
and the first derivative are only used sufficiently far down the chosen end. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V W E H M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

local notation "S" => Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1)
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

/-- The original within-strip first-jet bound can be read in a second chart
when the map is differentiable only on the observed deep end. -/
theorem exists_exp_end_bound_changeChart_of_eventually_mdifferentiableWithinAt
    (χ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞) {a : M}
    (hχ : a ∈ χ.source) (hψ : a ∈ ψ.source) (hχ₀ : χ a = 0) (hψ₀ : ψ a = 0)
    {u : ℝ × ℝ → M} {ℓ : Filter ℝ}
    (hu : ∀ᶠ s in ℓ, ∀ t ∈ Icc (0 : ℝ) 1,
      MDifferentiableWithinAt P I u S (s,t))
    (hlim : Tendsto u (ℓ ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 a))
    {C : ℝ} (hC : 0 < C) (rate : ℝ → ℝ)
    (hdecay : ∀ᶠ s in ℓ, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖χ (u (s,t))‖ + ‖fderivWithin ℝ (χ ∘ u) S (s,t)‖ ≤ C * Real.exp (rate s)) :
    ∃ B > 0, ∀ᶠ s in ℓ, ∀ t ∈ Icc (0 : ℝ) 1, u (s,t) ∈ ψ.source ∧
      ‖ψ (u (s,t))‖ + ‖fderivWithin ℝ (ψ ∘ u) S (s,t)‖ ≤ B * Real.exp (rate s) := by
  have hzero : (0 : V) ∈ χ.target := hχ₀ ▸ χ.map_source hχ
  have hinv : χ.symm 0 = a := by
    rw [← hχ₀,PartialDiffeomorph.symm_toPartialEquiv]
    exact χ.left_inv hχ
  let g : V → W := ψ ∘ χ.symm
  have hg : ContDiffAt ℝ 1 g 0 := by
    have h₁ : ContMDiffAt 𝓘(ℝ,V) I 1 χ.symm 0 :=
      (χ.symm.contMDiffOn.of_le (by simp)).contMDiffAt (χ.open_target.mem_nhds hzero)
    have h₂ : ContMDiffAt I 𝓘(ℝ,W) 1 ψ a :=
      (ψ.contMDiffOn.of_le (by simp)).contMDiffAt (ψ.open_source.mem_nhds hψ)
    rw [← hinv] at h₂
    exact (h₂.comp 0 h₁).contDiffAt
  have hg₀ : g 0 = 0 := by simp only [g,comp_apply,hinv,hψ₀]
  have hlimχ : Tendsto (χ ∘ u) (ℓ ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 (0 : V)) := by
    rw [← hχ₀]
    exact ((χ.contMDiffOn.contMDiffAt (χ.open_source.mem_nhds hχ)).continuousAt.tendsto).comp hlim
  have hχend := eventually_prod_principal_iff.mp (hlim.eventually (χ.open_source.mem_nhds hχ))
  have hψend := eventually_prod_principal_iff.mp (hlim.eventually (ψ.open_source.mem_nhds hψ))
  have hdiff : ∀ᶠ s in ℓ, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (χ ∘ u) S (s,t) := by
    filter_upwards [hu,hχend] with s hs hsχ
    intro t ht
    exact ((χ.mdifferentiableAt (by simp) (hsχ t ht)).comp_mdifferentiableWithinAt (s,t)
      (hs t ht)).differentiableWithinAt
  obtain ⟨A,hA,hbound⟩ := eventually_comp_C1_bound hg hg₀ hlimχ hdiff
  refine ⟨A*C,mul_pos hA hC,?_⟩
  filter_upwards [hbound,hχend,hψend,hu,hdecay] with s hs hsχ hsψ hsu hsd
  intro t ht
  have hz : (s,t) ∈ S := ⟨mem_univ _,ht⟩
  have heq : g ∘ (χ ∘ u) =ᶠ[𝓝[S] (s,t)] ψ ∘ u := by
    filter_upwards [(hsu t ht).continuousWithinAt.eventually
      (χ.open_source.mem_nhds (hsχ t ht))] with z hzχ
    change ψ (χ.symm (χ (u z))) = ψ (u z)
    rw [PartialDiffeomorph.symm_toPartialEquiv,χ.left_inv hzχ]
  have h := hs t ht
  rw [heq.fderivWithin_eq_of_mem hz,heq.self_of_nhdsWithin hz] at h
  refine ⟨hsψ t ht,h.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (hsd t ht) hA.le).trans_eq (mul_assoc _ _ _).symm

end JainFirst.StripGluing
