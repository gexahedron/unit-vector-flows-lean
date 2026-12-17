module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Middle comparison (package C2), part 6: the pointwise symbol defect

Operator algebra at one point of the middle patch. `k` is the chart transition (restored fibre →
chart fibre), `h = k⁻¹`, `ks, kt` its two strip derivatives, `Jm` the constant model structure of the
restored principal part, `Jc = J_ψ(w)` the chart structure at the core, `J0 = J_ψ(0)` the neck model,
`Sc` the chart zeroth-order term, `corr` the readback correction, `λ` the weight log-derivative. With
the derivatives of `h = k⁻¹`, the intertwining `Jc k = k Jm` and the readback
`S_R = h (Sc k + ks + Jc kt) + corr`, the defect of the restored symbol on the jet of `h` against
`h` times the neck symbol is

`h ((Jc - J0) j.2.2) + h (Sc j.1) + corr (h j.1)`

(`middleDefect_eq`): the weight terms and every derivative of the transition cancel.
-/

@[expose] public section

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The pointwise defect identity.** -/
theorem middleDefect_eq (h k Jm Jc J0 Sc corr ks kt hs ht : X →L[ℝ] X) (lam : ℝ)
    (hkh : ∀ x, k (h x) = x) (hhk : ∀ x, h (k x) = x)
    (hint : ∀ a, Jc (k a) = k (Jm a))
    (hhs : hs = -(h.comp (ks.comp h))) (hht : ht = -(h.comp (kt.comp h)))
    (j : X × X × X) :
    ((h j.2.1 + hs j.1) + Jm (h j.2.2 + ht j.1) +
        (h.comp (Sc.comp k - k.comp (0 : X →L[ℝ] X) + ks + Jc.comp kt) + corr) (h j.1) - lam • h j.1) -
      h (j.2.1 + J0 j.2.2 - lam • j.1) =
    h (Jc j.2.2 - J0 j.2.2) + h (Sc j.1) + corr (h j.1) := by
  have hJm : ∀ y, Jm (h y) = h (Jc y) := by
    intro y
    have h1 := hint (h y)
    rw [hkh] at h1
    rw [h1, hhk]
  subst hhs hht
  simp only [add_apply, sub_apply,
    ContinuousLinearMap.comp_apply, neg_apply, zero_apply,
    map_add, map_sub, map_neg, map_smul, map_zero, hkh, hJm]
  abel

/-- **The pointwise defect bound.** -/
theorem norm_middleDefect_le (h Jc J0 Sc corr : X →L[ℝ] X) (j : X × X × X) :
    ‖h (Jc j.2.2 - J0 j.2.2) + h (Sc j.1) + corr (h j.1)‖ ≤
      (‖h‖ * ‖Jc - J0‖ + ‖h‖ * ‖Sc‖ + ‖corr‖ * ‖h‖) * ‖j‖ := by
  have h₁ : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le j.2).trans (norm_snd_le j)
  have h₂ : ‖j.1‖ ≤ ‖j‖ := norm_fst_le j
  have e₁ : ‖h (Jc j.2.2 - J0 j.2.2)‖ ≤ ‖h‖ * ‖Jc - J0‖ * ‖j‖ := by
    calc ‖h (Jc j.2.2 - J0 j.2.2)‖ = ‖h ((Jc - J0) j.2.2)‖ := by
          rw [sub_apply]
      _ ≤ ‖h‖ * (‖Jc - J0‖ * ‖j.2.2‖) :=
          (h.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((Jc - J0).le_opNorm _) (norm_nonneg _))
      _ ≤ ‖h‖ * (‖Jc - J0‖ * ‖j‖) := by gcongr
      _ = _ := by ring
  have e₂ : ‖h (Sc j.1)‖ ≤ ‖h‖ * ‖Sc‖ * ‖j‖ := by
    calc ‖h (Sc j.1)‖ ≤ ‖h‖ * (‖Sc‖ * ‖j.1‖) :=
          (h.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Sc.le_opNorm _) (norm_nonneg _))
      _ ≤ ‖h‖ * (‖Sc‖ * ‖j‖) := by gcongr
      _ = _ := by ring
  have e₃ : ‖corr (h j.1)‖ ≤ ‖corr‖ * ‖h‖ * ‖j‖ := by
    calc ‖corr (h j.1)‖ ≤ ‖corr‖ * (‖h‖ * ‖j.1‖) :=
          (corr.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h.le_opNorm _) (norm_nonneg _))
      _ ≤ ‖corr‖ * (‖h‖ * ‖j‖) := by gcongr
      _ = _ := by ring
  calc _ ≤ ‖h (Jc j.2.2 - J0 j.2.2)‖ + ‖h (Sc j.1)‖ + ‖corr (h j.1)‖ := norm_add₃_le
    _ ≤ _ := by nlinarith [e₁, e₂, e₃]

end JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle
