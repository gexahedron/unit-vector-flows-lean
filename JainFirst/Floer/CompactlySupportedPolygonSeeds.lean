module

public import JainFirst.Floer.ConsecutiveBlockSeedCovectors
import all JainFirst.Floer.ConsecutiveBlockSeedCovectors
import all JainFirst.Floer.ConsecutiveBlockCoreCoordinates
import all JainFirst.Floer.ConsecutiveBlockCoreMasks
import all JainFirst.Floer.ConsecutiveMarkBlockMasks

/-! A supported physical test has a smooth operator-valued seed whose normalized
source support lies in one fixed compact ball. -/

open Complex Metric Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]

private theorem real_complex_covector_eq (L : ℂ →L[ℝ] ℝ) :
    L = L 1 • Complex.reCLM + L Complex.I • Complex.imCLM := by
  ext z
  have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    apply Complex.ext <;> simp
  conv_lhs => rw [← hz]
  rw [map_add,map_smul,map_smul]
  simp only [add_apply,smul_apply,
    Complex.reCLM_apply,Complex.imCLM_apply,smul_eq_mul]
  ring

/-- Scalar evaluation smoothness of a complex real covector implies smoothness
in the operator norm. -/
theorem contMDiff_complex_covector_of_apply
    (K : ℂ → M → ℂ →L[ℝ] ℝ)
    (hK : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ K p.1 p.2 v)) :
    ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ,ℂ →L[ℝ] ℝ) ∞ (fun p : ℂ × M ↦ K p.1 p.2) := by
  have hRe : ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ,ℂ →L[ℝ] ℝ) ∞
      (fun p : ℂ × M ↦ K p.1 p.2 1 • Complex.reCLM) :=
    (hK 1).smul contMDiff_const
  have hIm : ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ,ℂ →L[ℝ] ℝ) ∞
      (fun p : ℂ × M ↦ K p.1 p.2 Complex.I • Complex.imCLM) :=
    (hK Complex.I).smul contMDiff_const
  convert hRe.add hIm using 1
  exact funext fun p ↦ real_complex_covector_eq (K p.1 p.2)

set_option maxHeartbeats 1000000 in
/-- A whole supported Hamiltonian covector admits a compactly supported
normalized seed, smooth in the actual covector norm. -/
theorem exists_blockSeedHamiltonian_eq_compactlySupported_covector
    {n : ℕ} (d : PolygonDomain n) (hn : 2 ≤ n)
    (K : ℂ → M → ℂ →L[ℝ] ℝ)
    (hK : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ K p.1 p.2 v))
    (hSupport : ∀ z ∉ blockSeedFreeRegion d hn, ∀ x, K z x = 0) :
    ∃ η : ℂ → M → ℂ →L[ℝ] ℝ,
      ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ,ℂ →L[ℝ] ℝ) ∞ (fun p : ℂ × M ↦ η p.1 p.2) ∧
      (∀ ζ ∉ closedBall Complex.I (1/8), ∀ x, η ζ x = 0) ∧
      ∀ z ∈ d.surface, ∀ x, blockSeedHamiltonian n η d z x = K z x := by
  obtain ⟨η,hη,hηK⟩ := exists_blockSeedHamiltonian_eq_covector d hn K hK hSupport
  let ζ (u : ℂ) (x : M) := seedInverseCutoff u • η u x
  refine ⟨ζ,?_,?_,?_⟩
  · exact (seedInverseCutoff_contDiff.contMDiff.comp contMDiff_fst).smul
      (contMDiff_complex_covector_of_apply η hη)
  · intro u hu x
    have hu' : (1/8 : ℝ) ≤ ‖u-Complex.I‖ := by
      rw [mem_closedBall,dist_eq_norm] at hu
      exact (lt_of_not_ge hu).le
    simp only [ζ,seedInverseCutoff_eq_zero hu',zero_smul]
  · intro z hz x
    let h₁ : 1 ≤ n := Nat.le_trans (by decide : 1 ≤ 2) hn
    let B := ConsecutiveMarkBlock.entire h₁
    let ξ := blockCoreDomainCoordinate d B z
    have hScale : blockSeedHamiltonian n ζ d z x =
        seedInverseCutoff ξ • blockSeedHamiltonian n η d z x := by
      rw [blockSeedHamiltonian_at_seed_arity ζ d h₁,blockSeedHamiltonian_at_seed_arity η d h₁]
      change _ • ((seedInverseCutoff ξ • η ξ x).comp _) =
        seedInverseCutoff ξ • (_ • (η ξ x).comp _)
      rw [ContinuousLinearMap.smul_comp,smul_comm]
    rw [hScale,hηK z hz x]
    by_cases hFree : z ∈ blockSeedFreeRegion d hn
    · obtain ⟨u,hu,rfl⟩ := hFree
      have hu' : ‖u - Complex.I‖ < 1/16 := by simpa only [mem_ball,dist_eq_norm] using hu
      have hui := im_pos_of_norm_sub_I_le (show ‖u - Complex.I‖ ≤ 1/8 by linarith)
      have hξ : ξ = u := blockCoreParameterization_coordinate d hn hui
      rw [hξ,seedInverseCutoff_eq_one hu'.le,one_smul]
    · rw [hSupport z hFree x,smul_zero]

end JainFirst.NativeInterface.V2

