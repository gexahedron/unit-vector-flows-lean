module

public import JainFirst.Analysis.LocalHadamardFactor
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Uniform first-jet estimates for a displacement in a smooth finite formula. -/

public noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false

variable {Z V Y : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A compact parameter range and a bounded parameter velocity give a
uniform first-jet estimate for the change in a smooth fibre formula. The
formula need not vanish at zero away from the actual parameter field. -/
theorem exists_fiberDifference_firstJet_bound
    (Q : Z × V → Y) (U : Set Z) (hU : IsOpen U) {ρ : ℝ} (hρ : 0 < ρ)
    (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : V) ρ))
    (K : Set Z) (hK : IsCompact K) (hKU : K ⊆ U)
    {r A : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (hA : 0 ≤ A) :
    ∃ C > (0 : ℝ), ∀ a ∈ K, ∀ v : V, ‖v‖ ≤ r →
      ∀ (da : Z) (dv : V), ‖da‖ ≤ A →
        ‖Q (a, v) - Q (a, 0)‖ +
          ‖fderiv ℝ (fun p : Z × V ↦ Q p - Q (p.1, 0)) (a, v) (da, dv)‖ ≤
            C * (‖v‖ + ‖dv‖) := by
  let H := fiberHadamardFactor Q
  let O : Set (Z × V) := U ×ˢ ball 0 ρ
  let L : Set (Z × V) := K ×ˢ closedBall 0 r
  have hO : IsOpen O := hU.prod isOpen_ball
  have hL : IsCompact L := hK.prod (isCompact_closedBall 0 r)
  have hLO : L ⊆ O := fun p hp ↦ ⟨hKU hp.1, closedBall_subset_ball hrρ hp.2⟩
  have hH : ContDiffOn ℝ ∞ H O :=
    contDiffOn_fiberHadamardFactor hU isOpen_ball (convex_ball (0 : V) ρ)
      (mem_ball_self hρ) hQ
  obtain ⟨B₀, hB₀⟩ := hL.exists_bound_of_continuousOn (hH.continuousOn.mono hLO)
  obtain ⟨B₁, hB₁⟩ := hL.exists_bound_of_continuousOn
    ((hH.continuousOn_fderiv_of_isOpen hO (by simp)).mono hLO)
  let M := max 1 (max B₀ B₁)
  have hMpos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hM : 0 ≤ M := hMpos.le
  have hB₀M : B₀ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hB₁M : B₁ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M * (1 + A + r), mul_pos hMpos (by positivity), ?_⟩
  intro a ha v hv da dv hda
  have hp : (a, v) ∈ L := ⟨ha, mem_closedBall_zero_iff.mpr hv⟩
  have hpO := hLO hp
  have hHnorm : ‖H (a, v)‖ ≤ M := (hB₀ (a, v) hp).trans hB₀M
  have hDnorm : ‖fderiv ℝ H (a, v)‖ ≤ M := (hB₁ (a, v) hp).trans hB₁M
  have hHv : ‖Q (a, v) - Q (a, 0)‖ ≤ M * ‖v‖ := by
    rw [sub_eq_fiberHadamardFactor_apply isOpen_ball (convex_ball (0 : V) ρ)
      (mem_ball_self hρ) hQ (hKU ha) hpO.2]
    exact ((H (a, v)).le_opNorm v).trans (mul_le_mul_of_nonneg_right hHnorm (norm_nonneg _))
  have heq : (fun p : Z × V ↦ Q p - Q (p.1, 0)) =ᶠ[𝓝 (a, v)]
      (fun p ↦ H p p.2) := by
    filter_upwards [hO.mem_nhds hpO] with p hp'
    exact sub_eq_fiberHadamardFactor_apply isOpen_ball (convex_ball (0 : V) ρ)
      (mem_ball_self hρ) hQ hp'.1 hp'.2
  have hHd := (hH.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by simp)
  have hd := hHd.hasFDerivAt.clm_apply
    ((ContinuousLinearMap.snd ℝ Z V).hasFDerivAt (x := (a, v)))
  have hdir := DFunLike.congr_fun (heq.fderiv_eq.trans hd.fderiv) (da, dv)
  change fderiv ℝ (fun p : Z × V ↦ Q p - Q (p.1, 0)) (a, v) (da, dv) =
    H (a, v) dv + fderiv ℝ H (a, v) (da, dv) v at hdir
  have hpair : ‖(da, dv)‖ ≤ A + ‖dv‖ := by
    rw [Prod.norm_def]
    exact max_le (hda.trans (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_left hA)
  have hDeriv : ‖fderiv ℝ (fun p : Z × V ↦ Q p - Q (p.1, 0)) (a, v) (da, dv)‖ ≤
      M * A * ‖v‖ + M * (1 + r) * ‖dv‖ := by
    rw [hdir]
    calc
      _ ≤ ‖H (a, v) dv‖ + ‖fderiv ℝ H (a, v) (da, dv) v‖ := norm_add_le _ _
      _ ≤ M * ‖dv‖ + (M * (A + ‖dv‖)) * ‖v‖ := by
        apply add_le_add
        · exact ((H (a, v)).le_opNorm dv).trans
            (mul_le_mul_of_nonneg_right hHnorm (norm_nonneg _))
        · apply ((fderiv ℝ H (a, v) (da, dv)).le_opNorm v).trans
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact ((fderiv ℝ H (a, v)).le_opNorm (da, dv)).trans
            (mul_le_mul hDnorm hpair (norm_nonneg _) hM)
      _ = M * ‖dv‖ + M * A * ‖v‖ + (M * ‖dv‖) * ‖v‖ := by ring
      _ ≤ M * ‖dv‖ + M * A * ‖v‖ + (M * ‖dv‖) * r :=
        add_le_add_right (mul_le_mul_of_nonneg_left hv (mul_nonneg hM (norm_nonneg dv))) _
      _ = _ := by ring
  calc
    _ ≤ M * ‖v‖ + (M * A * ‖v‖ + M * (1 + r) * ‖dv‖) := add_le_add hHv hDeriv
    _ = M * (1 + A) * ‖v‖ + M * (1 + r) * ‖dv‖ := by ring
    _ ≤ M * (1 + A + r) * ‖v‖ + M * (1 + A + r) * ‖dv‖ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hM) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hM) (norm_nonneg _)
    _ = _ := by ring

end JainFirst.Analysis
