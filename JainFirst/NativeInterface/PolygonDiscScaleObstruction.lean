module

public import JainFirst.NativeInterface.PolygonEndDifferentialSmall
public import JainFirst.Floer.PolygonResidualFrame

/-! The unscaled disc residual cannot be recovered by a uniformly bounded
operator on the actual cylindrical end fibres. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace JainFirst.Floer.StripLikeEnd

variable {n : ℕ} {d : PolygonDomain n} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]

/-- The scale of the actual disc-to-strip residual conversion rules out any
bounded inverse conversion on an output end with a bounded framed structure. -/
theorem not_bounded_discResidualConversion (a : StripLikeEnd d 0)
    (J B : ℝ → V →L[ℝ] V)
    (hJ : ∃ C : ℝ, ∀ᶠ s in atBot, ‖J s‖ ≤ C)
    (hInverse : ∀ᶠ s : ℝ in atBot, ∀ x : V,
      B s (crDirectionChange (J s).toLinearMap
        (deriv a.complexFun ((s : ℂ) + (1 / 2 : ℂ) * Complex.I)) x) = x) :
    ¬ ∃ C : ℝ, ∀ᶠ s in atBot, ‖B s‖ ≤ C := by
  intro hB
  obtain ⟨CJ, hCJ⟩ := hJ
  obtain ⟨CB, hCB⟩ := hB
  let C := max 1 (1 + CJ) * max 1 CB
  have hCp : 0 < C :=
    mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (zero_lt_one.trans_le (le_max_left _ _))
  have hε : 0 < (1 / (2 * C)) := by positivity
  have hsmall := a.eventually_norm_deriv_output_le hε
  have hfar : ∀ᶠ s : ℝ in atBot, ‖J s‖ ≤ CJ ∧ ‖B s‖ ≤ CB ∧
      ‖deriv a.complexFun ((s : ℂ) + (1 / 2 : ℂ) * Complex.I)‖ ≤ 1 / (2 * C) ∧
      ∀ x : V, B s (crDirectionChange (J s).toLinearMap
        (deriv a.complexFun ((s : ℂ) + (1 / 2 : ℂ) * Complex.I)) x) = x := by
    filter_upwards [hCJ, hCB, hsmall, hInverse] with s hj hb hs hi
    have hh := hs (1 / 2) (by constructor <;> norm_num)
    exact ⟨hj, hb, by simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hh, hi⟩
  obtain ⟨s, hj, hb, hscale, hi⟩ := hfar.exists
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  let p := deriv a.complexFun ((s : ℂ) + (1 / 2 : ℂ) * Complex.I)
  have hcontrol : ‖B s‖ * (1 + ‖J s‖) ≤ C := by
    rw [mul_comm]
    have hJ' : 1 + ‖J s‖ ≤ 1 + CJ := by linarith
    exact mul_le_mul (hJ'.trans (le_max_right _ _))
      (hb.trans (le_max_right _ _)) (norm_nonneg _) (zero_le_one.trans (le_max_left _ _))
  have hnorm : ‖x‖ ≤ C * (1 / (2 * C)) * ‖x‖ := calc
    ‖x‖ = ‖B s (crDirectionChange (J s).toLinearMap p x)‖ := congrArg norm (hi x).symm
    _ ≤ ‖B s‖ * ‖crDirectionChange (J s).toLinearMap p x‖ := (B s).le_opNorm _
    _ ≤ ‖B s‖ * ((1 + ‖J s‖) * ‖p‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (norm_crDirectionChange_apply_le _ _ _) (norm_nonneg _)
    _ = ‖B s‖ * (1 + ‖J s‖) * ‖p‖ * ‖x‖ := by ring
    _ ≤ C * (1 / (2 * C)) * ‖x‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul hcontrol hscale (norm_nonneg _) hCp.le) (norm_nonneg _)
  have heq : C * (1 / (2 * C)) = 1 / 2 := by field_simp [hCp.ne']
  rw [heq] at hnorm
  linarith [norm_pos_iff.2 hx]

end JainFirst.Floer.StripLikeEnd
