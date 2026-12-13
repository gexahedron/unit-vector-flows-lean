module

public import JainFirst.Unconditional.MovingEndInverse.Models

/-! One phase-slice bound for variable state spaces and every sufficiently long neck. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped BigOperators Topology

namespace JainFirst.Unconditional.MovingEndInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {ι : Type} [Fintype ι] {Z : ι → Type}
  [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]


variable [DecidableEq ι] [CompleteSpace Y]

theorem uniform_joint {V : ℝ → Type}
    [∀ R, NormedAddCommGroup (V R)] [∀ R, NormedSpace ℝ (V R)]
    (phase : ∀ R, V R →L[ℝ] ℝ)
    (D : ∀ R, V R →L[ℝ] Y) (P : ℝ → ℝ →L[ℝ] Y)
    {B A : ℝ} (hB : 1 ≤ B) (ha : 0 ≤ A)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ R in atTop,
      ∃ L : Components Z Y, L.budget B ≤ A ∧ Nonempty (JointCuts L (phase R) (D R) (P R) B ε)) :
    ∃ M > (0 : ℝ), ∀ᶠ R in atTop,
      ∃ e : ((phase R).ker × ℝ) ≃L[ℝ] Y,
        e.toContinuousLinearMap = ((D R).coprod (P R)).comp (sliceInclusion (phase R)) ∧
        ‖e.symm.toContinuousLinearMap‖ ≤ M := by
  have hb : 0 ≤ B := zero_le_one.trans hB
  let ε := (1 / 2 : ℝ) / (A + 1)
  have he : 0 < ε := by unfold ε; positivity
  have hs : ε * A ≤ 1 / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le) ?_
    unfold ε
    rw [div_mul_cancel₀ _ (by positivity)]
  refine ⟨2 * (B * A) + 1,by positivity,?_⟩
  filter_upwards [h ε he] with R hc
  obtain ⟨L,hA,⟨C⟩⟩ := hc
  obtain ⟨e,he,hM⟩ := at_one_length L (phase R) (D R) (P R) C hB he.le
    ((mul_le_mul_of_nonneg_left hA he.le).trans hs)
  exact ⟨e,he,hM.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hA hb) (by norm_num)).trans (le_add_of_nonneg_right zero_le_one))⟩

end JainFirst.Unconditional.MovingEndInverse
