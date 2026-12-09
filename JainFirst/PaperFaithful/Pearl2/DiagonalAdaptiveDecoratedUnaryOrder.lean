module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveDecoratedUnarySource
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveDecoratedUnarySource
import all TauCeti.Analysis.Complex.Conformal.BlaschkeProduct

/-! Reversing the two ordered boundary marks reverses the finite phase. -/

public noncomputable section

open Complex Function Metric Set TauCeti
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
namespace DecoratedUnarySource

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

/-- The same physical domain with the exterior marks interchanged. -/
def swap (u : DecoratedUnarySource) : DecoratedUnarySource :=
  ⟨u.center, u.second, u.first, u.distinct.symm⟩

private theorem blaschke_mark_ne_zero (u : DecoratedUnarySource) (w : discBoundary) :
    blaschkeFactor (u.center : ℂ) w ≠ 0 :=
  norm_ne_zero_iff.mp (by
    rw [norm_blaschkeFactor_eq_one u.center.norm_lt_one.le (mem_sphere_zero_iff_norm.1 w.property)]
    exact one_ne_zero)

theorem normalizedSecond_swap (u : DecoratedUnarySource) :
    (u.swap.normalizedSecond.val : ℂ) = starRingEnd ℂ (u.normalizedSecond.val : ℂ) := by
  let a := blaschkeFactor (u.center : ℂ) u.first
  let b := blaschkeFactor (u.center : ℂ) u.second
  have hA : a ≠ 0 := blaschke_mark_ne_zero u u.first
  have hB : b ≠ 0 := blaschke_mark_ne_zero u u.second
  have h (u : DecoratedUnarySource) :
      (u.normalizedSecond.val : ℂ) = (blaschkeFactor (u.center : ℂ) u.first)⁻¹ *
        blaschkeFactor (u.center : ℂ) u.second :=
    DiscAutomorphism.markedNormalization_apply u.center u.first u.second
  let w : Circle := u.normalizedSecond.val
  have hNorm : Complex.normSq (w : ℂ) = 1 := by rw [Complex.normSq_eq_norm_sq, w.norm_coe, one_pow]
  have hInv : (w : ℂ)⁻¹ = starRingEnd ℂ (w : ℂ) := by rw [Complex.inv_def, hNorm]; simp
  rw [← hInv]
  change (u.swap.normalizedSecond.val : ℂ) = (u.normalizedSecond.val : ℂ)⁻¹
  rw [h u.swap, h u]
  change b⁻¹ * a = (a⁻¹ * b)⁻¹
  field_simp [hA, hB]

/-- Thus a single choice on the physical input-first parameter gives the
opposite sign when a representative is written output first. -/
theorem parameter_swap (u : DecoratedUnarySource) : u.swap.parameter = -u.parameter := by
  unfold parameter
  rw [normalizedSecond_swap, Complex.conj_re, Complex.conj_im, neg_div]

end DecoratedUnarySource
end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
