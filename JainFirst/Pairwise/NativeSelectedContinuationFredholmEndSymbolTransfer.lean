module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmNormalizedEndAttachment

/-! Read the actual closed-width coefficients of the completed section
from the exact geometric frozen model. The geometric potential is only
used at interior times, where ordinary and one-sided jets agree. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Width" => Icc (0 : ℝ) 1

namespace NormalizedEndAttachment

variable {δ : ℝ} {P₀ P₁ : Submodule ℝ E}

/-- Coefficient equality on physical times is sufficient, since outside the
closed strip no part of the end truncation or Fredholm proof is evaluated. -/
def transferSymbols {Jp Zp Jc Zc : ℝ → E →L[ℝ] E}
    (F : NormalizedEndAttachment δ P₀ P₁ Jp Zp)
    (hJc : ContinuousOn Jc Width)
    (hJ : EqOn Jc Jp (Ioo (0 : ℝ) 1)) (hZ : EqOn Zc Zp (Ioo (0 : ℝ) 1)) :
    NormalizedEndAttachment δ P₀ P₁ Jc Zc := by
  let P (t : ℝ) : E →L[ℝ] E := (F.gauge t).toContinuousLinearMap.comp
    ((F.J t).toLinearMap.toContinuousLinearMap.comp (F.gauge t).symm.toContinuousLinearMap)
  have hP : ContinuousOn P Width := F.gauge_smooth.continuousOn.clm_comp
    (F.J_continuous.continuousOn.clm_comp F.inverse_smooth.continuousOn)
  have hEq : EqOn Jp P Width := by
    intro t ht
    apply ContinuousLinearMap.ext
    intro v
    change Jp t v = F.gauge t (F.J t ((F.gauge t).symm v))
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      (F.principal_intertwines t ht ((F.gauge t).symm v)).symm
  have hEq₀ : EqOn Jc P (Ioo (0 : ℝ) 1) := fun t ht ↦ (hJ ht).trans (hEq (Ioo_subset_Icc_self ht))
  have hClosure : closure (Ioo (0 : ℝ) 1) = Width := closure_Ioo zero_ne_one
  have hEq₁ : EqOn Jc P Width := hEq₀.of_subset_closure hJc hP
    Ioo_subset_Icc_self (by rw [hClosure])
  have hEq₂ : EqOn Jc Jp Width := fun t ht ↦ (hEq₁ ht).trans (hEq ht).symm
  exact {
    __ := F
    principal_intertwines := fun t ht v ↦ by rw [hEq₂ ht]; exact F.principal_intertwines t ht v
    potential_cancels := fun t ht v ↦ by
      rw [hJ ht,hZ ht]; exact F.potential_cancels t ht v }

end NormalizedEndAttachment
end JainFirst.Pairwise.NativeSelectedContinuationFredholm
