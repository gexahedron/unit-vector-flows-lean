module

public import JainFirst.NativeInterface.V2.AffineCollarCutoffs
import all JainFirst.NativeInterface.V2.AffineCollarCutoffs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact

/-! The compactly supported corrections used to move the finite ends. -/

open Complex Function Metric Set
open scoped ContDiff NNReal

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice
namespace AffineEndRadii

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

/-- The translation correction supported near one finite input. -/
def collarTranslationField (i : Fin n) (w : ℂ) : ℂ := (R.collarCutoff i.succ w : ℂ)

/-- The dilation correction supported near one finite input. -/
def collarDilationField (i : Fin n) (w : ℂ) : ℂ :=
  R.collarCutoff i.succ w • (w - (finiteCoordinate d i : ℂ))

theorem collarTranslationField_contDiff (i : Fin n) :
    ContDiff ℝ ∞ (R.collarTranslationField i) :=
  ofRealCLM.contDiff.comp (R.collarCutoff_contDiff i.succ)

theorem collarDilationField_contDiff (i : Fin n) :
    ContDiff ℝ ∞ (R.collarDilationField i) :=
  (R.collarCutoff_contDiff i.succ).smul (contDiff_id.sub contDiff_const)

/-- The cutoff is identically one on the full closed cap, including its centre. -/
theorem collarCutoff_one_on_inputCap (i : Fin n) {w : ℂ}
    (h : ‖w - (finiteCoordinate d i : ℂ)‖ ≤ R.input i) :
    R.collarCutoff i.succ w = 1 := R.inputCutoff_one i h

private theorem collarField_compactSupport (i : Fin n) {f : ℂ → ℂ}
    (h : ∀ w, R.collarCutoff i.succ w = 0 → f w = 0) : HasCompactSupport f := by
  apply (isCompact_closedBall (x := (finiteCoordinate d i : ℂ))
    (r := 2 * R.input i)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro w hw
  apply mem_closedBall.2
  rw [dist_eq_norm]
  by_contra! hfar
  exact hw (h w (R.inputCutoff_zero i hfar.le))

theorem collarTranslationField_hasCompactSupport (i : Fin n) :
    HasCompactSupport (R.collarTranslationField i) :=
  R.collarField_compactSupport i (fun w h ↦ by rw [collarTranslationField, h, ofReal_zero])

theorem collarDilationField_hasCompactSupport (i : Fin n) :
    HasCompactSupport (R.collarDilationField i) :=
  R.collarField_compactSupport i (fun w h ↦ by rw [collarDilationField, h, zero_smul])

private theorem exists_lipschitzWith_of_smooth_compactSupport {f : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (h : HasCompactSupport f) : ∃ C : ℝ≥0, LipschitzWith C f := by
  have hcont := hf.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := ((h.fderiv (𝕜 := ℝ)).isCompact_range hcont).bddAbove_image
    (continuous_norm.continuousOn (s := range (fderiv ℝ f)))
  refine ⟨⟨max C 0, le_max_right _ _⟩, lipschitzWith_of_nnNorm_fderiv_le
    (hf.differentiable (by simp)) ?_⟩
  intro z
  change ‖fderiv ℝ f z‖ ≤ max C 0
  exact (hC (mem_image_of_mem _ (mem_range_self z))).trans (le_max_left _ _)

/-- A finite collection of fixed Lipschitz bounds controls the entire plane. -/
theorem exists_lipschitz_transportFields :
    ∃ C B : Fin n → ℝ≥0, ∀ i,
      LipschitzWith (C i) (R.collarDilationField i) ∧
      LipschitzWith (B i) (R.collarTranslationField i) := by
  choose C hC using fun i ↦ exists_lipschitzWith_of_smooth_compactSupport
    (R.collarDilationField_contDiff i) (R.collarDilationField_hasCompactSupport i)
  choose B hB using fun i ↦ exists_lipschitzWith_of_smooth_compactSupport
    (R.collarTranslationField_contDiff i) (R.collarTranslationField_hasCompactSupport i)
  exact ⟨C, B, fun i ↦ ⟨hC i, hB i⟩⟩

end AffineEndRadii
end JainFirst.NativeInterface.V2.MarkedAffineSplice
