module

public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Module

/-!
# Simultaneous alignment of the two strip end planes

Two complex-linear near-identity boundary changes interpolate across the
strip through invertible complex-linear maps. The two edge maps remain
exactly the prescribed boundary changes.
-/

public noncomputable section

open Set
open scoped ContDiff

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Affine interpolation between the two boundary frame changes. -/
@[expose] def stripEndFrameInterpolate (A B : ℝ → V →L[ℝ] V)
    (z : ℝ × ℝ) : V →L[ℝ] V :=
  (1 - z.2) • A z.1 + z.2 • B z.1

@[simp] theorem stripEndFrameInterpolate_bottom (A B : ℝ → V →L[ℝ] V) (s : ℝ) :
    stripEndFrameInterpolate A B (s, 0) = A s := by
  simp [stripEndFrameInterpolate]

@[simp] theorem stripEndFrameInterpolate_top (A B : ℝ → V →L[ℝ] V) (s : ℝ) :
    stripEndFrameInterpolate A B (s, 1) = B s := by
  simp [stripEndFrameInterpolate]

/-- Interpolation preserves the exact intertwining of the principal structure. -/
theorem stripEndFrameInterpolate_commutes (A B : ℝ → V →L[ℝ] V) (J : V →L[ℝ] V)
    (z : ℝ × ℝ) (hA : ∀ v, J (A z.1 v) = A z.1 (J v))
    (hB : ∀ v, J (B z.1 v) = B z.1 (J v)) (v : V) :
    J (stripEndFrameInterpolate A B z v) = stripEndFrameInterpolate A B z (J v) := by
  simp only [stripEndFrameInterpolate, add_apply, smul_apply, map_add, map_smul, hA, hB]

/-- The norm of the interpolated deviation is at most the common boundary bound. -/
theorem norm_stripEndFrameInterpolate_sub_id_le (A B : ℝ → V →L[ℝ] V) (z : ℝ × ℝ)
    (hz : z.2 ∈ Icc (0 : ℝ) 1) {ε : ℝ}
    (hA : ‖A z.1 - ContinuousLinearMap.id ℝ V‖ ≤ ε)
    (hB : ‖B z.1 - ContinuousLinearMap.id ℝ V‖ ≤ ε) :
    ‖stripEndFrameInterpolate A B z - ContinuousLinearMap.id ℝ V‖ ≤ ε := by
  let I := ContinuousLinearMap.id ℝ V
  have heq : stripEndFrameInterpolate A B z - I =
      (1 - z.2) • (A z.1 - I) + z.2 • (B z.1 - I) := by
    unfold stripEndFrameInterpolate
    module
  rw [heq]
  calc ‖(1 - z.2) • (A z.1 - I) + z.2 • (B z.1 - I)‖
      ≤ (1 - z.2) * ‖A z.1 - I‖ + z.2 * ‖B z.1 - I‖ := by
        simpa only [norm_smul, Real.norm_of_nonneg hz.1, Real.norm_of_nonneg (sub_nonneg.mpr hz.2)]
          using norm_add_le ((1 - z.2) • (A z.1 - I)) (z.2 • (B z.1 - I))
    _ ≤ (1 - z.2) * ε + z.2 * ε :=
      add_le_add (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hz.2))
        (mul_le_mul_of_nonneg_left hB hz.1)
    _ = ε := by ring

/-- Both edge changes interpolate to a smooth equivalence on the closed strip
whenever their common deviation from the identity is below one. -/
theorem stripEndFrameInterpolate_smoothInverse [CompleteSpace V]
    (A B : ℝ → V →L[ℝ] V) {U : Set ℝ} (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U)
    {ε : ℝ} (hε : ε < 1)
    (hAb : ∀ s ∈ U, ‖A s - ContinuousLinearMap.id ℝ V‖ ≤ ε)
    (hBb : ∀ s ∈ U, ‖B s - ContinuousLinearMap.id ℝ V‖ ≤ ε) :
    let P := U ×ˢ Icc (0 : ℝ) 1
    ContDiffOn ℝ ∞ (stripEndFrameInterpolate A B) P ∧
      ContDiffOn ℝ ∞ (fun z ↦ (stripEndFrameInterpolate A B z).inverse) P ∧
      ∀ z ∈ P, (stripEndFrameInterpolate A B z).IsInvertible := by
  let P := U ×ˢ Icc (0 : ℝ) 1
  have hF : MapsTo Prod.fst P U := fun _ hz ↦ hz.1
  have hA' := hA.comp contDiff_fst.contDiffOn hF
  have hB' := hB.comp contDiff_fst.contDiffOn hF
  have hT : ContDiffOn ℝ ∞ (stripEndFrameInterpolate A B) P := by
    unfold stripEndFrameInterpolate
    exact ((contDiffOn_const.sub contDiff_snd.contDiffOn).smul hA').add
      (contDiff_snd.contDiffOn.smul hB')
  have hI (z : ℝ × ℝ) (hz : z ∈ P) : (stripEndFrameInterpolate A B z).IsInvertible :=
    ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt
      (L := ContinuousLinearMap.id ℝ V) (C := 1) Function.surjective_id (fun v ↦ by simp)
      (by
        rw [one_mul]
        exact (norm_stripEndFrameInterpolate_sub_id_le A B z hz.2
          (hAb _ hz.1) (hBb _ hz.1)).trans_lt hε)
  exact ⟨hT, hT.clm_inverse hI, hI⟩

end JainFirst.Native.Slice.Block
