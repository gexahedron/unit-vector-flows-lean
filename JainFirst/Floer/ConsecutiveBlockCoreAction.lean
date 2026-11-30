module

public import JainFirst.Floer.ConsecutiveBlockCoreCoordinates

/-! Realize a freely prescribed covector at an actual point of the inner core. -/

public noncomputable section

open Complex Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] {n : ℕ}

/-- At each point of the inner core, the variation realizes every smooth target covector. -/
theorem exists_blockCoreHamiltonian_readback (d : PolygonDomain n) (hn : 2 ≤ n)
    {ζ : ℂ} (hζ : 0 < ζ.im) (hBall : ‖ζ - Complex.I‖ ≤ 1 / 8)
    (K : M → ℂ →L[ℝ] ℝ) (hK : ∀ v, ContMDiff I 𝓘(ℝ) ∞ (fun x : M ↦ K x v)) :
    ∃ η : ℂ → M → ℂ →L[ℝ] ℝ,
      (∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun s : ℂ × M ↦ η s.1 s.2 v)) ∧
      ∀ x, blockCoreHamiltonian η d (blockCoreParameterization d hn ζ) x = K x := by
  let L := blockCoreDifferential d hn hζ
  let η (_ : ℂ) (x : M) := (K x).comp L.symm.toContinuousLinearMap
  refine ⟨η,fun v ↦ (hK (L.symm v)).comp contMDiff_snd,fun x ↦ ?_⟩
  have hWidth := entireBlock_width_pos d hn
  have hCoord := blockCoreParameterization_coordinate d hn hζ
  have hCore := blockCoreParameterization_mem_entireBlockCore d hn hζ (hBall.trans_lt (by norm_num))
  rw [blockCoreHamiltonian_eq_on_entireBlockCore η d _ _ x hWidth hCore (by rwa [hCoord])]
  rw [← blockCoreDifferential_toContinuousLinearMap d hn hζ]
  ext v
  change K x (L.symm (L v)) = K x v
  rw [L.symm_apply_apply]

end JainFirst.NativeInterface.V2
