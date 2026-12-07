module

public import JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Native.StripAnalysis.FibreDefect

/-! The Hamiltonian-normalized invertible end is pulled back before this
comparison, so neither physical potential has to converge to zero. The
localized CR defect decays from convergence to the same full time profile. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (V →L[ℝ] V)

theorem norm_angularCRCorrection_le
    (A J S Z : Point → Endo) (z : Point) :
    ‖stripFibreCRCorrection A J S Z z‖ ≤
      ‖Z z - S z‖ + (‖Z z‖ + ‖S z‖) * ‖A z - ContinuousLinearMap.id ℝ V‖ +
      (1 + ‖J z‖) * ‖fderiv ℝ A z‖ := by
  let C := A z - ContinuousLinearMap.id ℝ V
  have heq : (Z z).comp (A z) - (A z).comp (S z) =
      (Z z - S z) + ((Z z).comp C - C.comp (S z)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [C]
    abel
  have hz : ‖(Z z).comp C - C.comp (S z)‖ ≤ (‖Z z‖ + ‖S z‖) * ‖C‖ := by
    calc
      _ ≤ ‖Z z‖ * ‖C‖ + ‖C‖ * ‖S z‖ := (norm_sub_le _ _).trans
        (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _))
      _ = _ := by ring
  have hs : ‖fderiv ℝ A z (1, 0)‖ ≤ ‖fderiv ℝ A z‖ := by
    simpa [Prod.norm_def] using (fderiv ℝ A z).le_opNorm ((1 : ℝ), (0 : ℝ))
  have ht : ‖fderiv ℝ A z (0, 1)‖ ≤ ‖fderiv ℝ A z‖ := by
    simpa [Prod.norm_def] using (fderiv ℝ A z).le_opNorm ((0 : ℝ), (1 : ℝ))
  have hJ : ‖(J z).comp (fderiv ℝ A z (0, 1))‖ ≤ ‖J z‖ * ‖fderiv ℝ A z‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  rw [stripFibreCRCorrection, heq]
  calc
    _ ≤ (‖Z z - S z‖ + (‖Z z‖ + ‖S z‖) * ‖C‖) +
        ‖fderiv ℝ A z‖ + ‖J z‖ * ‖fderiv ℝ A z‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl hz)) hs)) hJ)
    _ = _ := by ring

/-- Two decaying errors are sufficient: the near-identity C¹ overlap and the
difference between the two whole physical potentials. The individual
potentials need only be bounded. -/
theorem norm_angularCRCorrection_le_exp
    (A J S Z : Point → Endo) (z : Point) {M D E r : ℝ}
    (hM : 0 ≤ M) (_hD : 0 ≤ D) (_hE : 0 ≤ E)
    (hJ : ‖J z‖ ≤ M) (hS : ‖S z‖ ≤ M) (hZ : ‖Z z‖ ≤ M)
    (hA : ‖A z - ContinuousLinearMap.id ℝ V‖ + ‖fderiv ℝ A z‖ ≤ D * Real.exp (-r * |z.1|))
    (hSZ : ‖Z z - S z‖ ≤ E * Real.exp (-r * |z.1|)) :
    ‖stripFibreCRCorrection A J S Z z‖ ≤ (E + (1 + 3 * M) * D) * Real.exp (-r * |z.1|) := by
  have hA₁ := (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ A z))).trans hA
  have hA₂ := (le_add_of_nonneg_left (norm_nonneg (A z - ContinuousLinearMap.id ℝ V))).trans hA
  have hSZ' : ‖Z z‖ + ‖S z‖ ≤ 2*M := by linarith only [hS, hZ]
  refine (norm_angularCRCorrection_le A J S Z z).trans ?_
  calc
    _ ≤ E * Real.exp (-r * |z.1|) + 2 * M * (D * Real.exp (-r * |z.1|)) +
        (1 + M) * (D * Real.exp (-r * |z.1|)) :=
      add_le_add (add_le_add hSZ (mul_le_mul hSZ' hA₁ (norm_nonneg _) (by positivity)))
        (mul_le_mul (add_le_add le_rfl hJ) hA₂ (fderiv ℝ A z).opNorm_nonneg (by positivity))
    _ = _ := by ring

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
