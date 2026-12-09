module

public import JainFirst.Native.StripAnalysis.StripRealOrthogonalGauge
public import TauCeti.Analysis.Matrix.UnitaryGroup.Basic

/-!
# Coherent end frames of a moving Lagrangian boundary

Changing a unitary frame on the right by a real orthogonal matrix preserves its
actual boundary plane. The two end corrections extend over the strip exactly
when they have the same orientation. The construction below interpolates those
corrections smoothly and makes them constant on the tails.
-/

public noncomputable section

open Complex Function Matrix Matrix.UnitaryGroup Set TauCeti
open scoped ContDiff Matrix.Norms.Elementwise

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ

/-- Squaring the determinant removes either orientation of a real orthogonal
change of frame. -/
theorem detCircle_stripOrthogonalComplexification_sq {n : ℕ} (C : O n) :
    detCircle (stripOrthogonalComplexification C) ^ 2 = 1 := by
  have h : (C : Matrix (Fin n) (Fin n) ℝ).det ^ 2 = 1 := by
    simpa only [pow_two, star_trivial] using
      Unitary.star_mul_self_of_mem (det_of_mem_unitary C.2)
  apply Subtype.ext
  simp only [Circle.coe_pow, coe_detCircle, stripOrthogonalComplexification_matrix, Circle.coe_one]
  have hd : ((C : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal).det =
      ((C : Matrix (Fin n) (Fin n) ℝ).det : ℂ) := by
    have hc : (Complex.ofRealHom : ℝ → ℂ) = Complex.ofReal := funext Complex.ofRealHom_eq_coe
    simpa only [RingHom.mapMatrix_apply, hc, Complex.ofRealHom_eq_coe] using
      (Complex.ofRealHom.map_det (C : Matrix (Fin n) (Fin n) ℝ)).symm
  rw [hd]
  exact_mod_cast h

/-- Equal orientation is sufficient for smooth interpolation of real orthogonal
end frames; either common orientation is allowed. -/
theorem exists_smooth_stripOrthogonal_plateau_of_det_eq {n : Type*}
    [Fintype n] [DecidableEq n] (L R : unitaryGroup n ℝ)
    (hDet : (L : Matrix n n ℝ).det = (R : Matrix n n ℝ).det) :
    ∃ C : ℝ → unitaryGroup n ℝ,
      ContDiff ℝ ∞ (fun s ↦ (C s : Matrix n n ℝ)) ∧
      (∀ s ≤ -1, C s = L) ∧ (∀ s ≥ 1, C s = R) := by
  have hD : ((L⁻¹ * R : unitaryGroup n ℝ) : Matrix n n ℝ).det = 1 := by
    calc
      _ = ((L⁻¹ : unitaryGroup n ℝ) : Matrix n n ℝ).det * (R : Matrix n n ℝ).det := by
        rw [UnitaryGroup.mul_val, Matrix.det_mul]
      _ = ((L⁻¹ : unitaryGroup n ℝ) : Matrix n n ℝ).det * (L : Matrix n n ℝ).det := by rw [hDet]
      _ = ((L⁻¹ * L : unitaryGroup n ℝ) : Matrix n n ℝ).det := by
        rw [UnitaryGroup.mul_val, Matrix.det_mul]
      _ = 1 := by simp
  obtain ⟨C, hC, hCL, hCR⟩ := exists_smooth_stripOrthogonal_plateau
    (1 : unitaryGroup n ℝ) (L⁻¹ * R) (by simp) hD
  refine ⟨fun s ↦ L * C s, ?_, ?_, ?_⟩
  · apply contDiff_pi.2
    intro i
    apply contDiff_pi.2
    intro j
    change ContDiff ℝ ∞ fun s ↦ ((L : Matrix n n ℝ) * (C s : Matrix n n ℝ)) i j
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun k _ ↦
      contDiff_const.mul (contDiff_pi.1 (contDiff_pi.1 hC k) j)
  · intro s hs
    change L * C s = L
    rw [hCL s hs, mul_one]
  · intro s hs
    change L * C s = R
    rw [hCR s hs, mul_inv_cancel_left]

/-- Two unitary frames of the same plane differ by an actual real orthogonal
matrix. This records the geometric comparison used at each end. -/
theorem exists_stripOrthogonal_frameComparison {n : ℕ} (A B : U n)
    (hPlane : (A : Mat n).realImage = (B : Mat n).realImage) :
    ∃ C : O n, B = A * stripOrthogonalComplexification C := by
  obtain ⟨C, hC, hEq⟩ := Matrix.exists_mem_orthogonalGroup_eq_mul_map_ofReal
    (M := Unitary.toUnits A) (M' := Unitary.toUnits B) (by simpa using hPlane)
    (by simp [Unitary.val_toUnits_apply, ← star_eq_conjTranspose])
    (by simp [Unitary.val_toUnits_apply, ← star_eq_conjTranspose])
  refine ⟨⟨C, hC⟩, Subtype.ext ?_⟩
  simpa only [UnitaryGroup.mul_val, stripOrthogonalComplexification_matrix,
    Unitary.val_toUnits_apply] using hEq

/-- Correct both endpoints of a smooth unitary boundary frame without changing
any boundary plane. The only compatibility condition is that the two real end
corrections have the same determinant. -/
theorem exists_smooth_stripUnitaryFrame_with_prescribed_ends {n : ℕ}
    (A : ℝ → U n) (hA : ContDiff ℝ ∞ (fun s ↦ (A s : Mat n)))
    (W₀ W₁ : Bool → U n) (C : Bool → O n) {R : ℝ}
    (hTail : ∀ (d : Bool) s, (if d then R ≤ s else s ≤ -R) → A s = W₀ d)
    (hCompare : ∀ d, W₁ d = W₀ d * stripOrthogonalComplexification (C d))
    (hOrientation : (C false : Matrix (Fin n) (Fin n) ℝ).det =
      (C true : Matrix (Fin n) (Fin n) ℝ).det) :
    ∃ B : ℝ → U n,
      ContDiff ℝ ∞ (fun s ↦ (B s : Mat n)) ∧
      (∀ s, (B s : Mat n).realImage = (A s : Mat n).realImage) ∧
      ∀ (d : Bool) s, (if d then max R 1 ≤ s else s ≤ -(max R 1)) → B s = W₁ d := by
  obtain ⟨O₁, hO₁, hOL, hOR⟩ := exists_smooth_stripOrthogonal_plateau_of_det_eq
    (C false) (C true) hOrientation
  let B (s : ℝ) := A s * stripOrthogonalComplexification (O₁ s)
  refine ⟨B, ?_, ?_, ?_⟩
  · apply contDiff_pi.2
    intro i
    apply contDiff_pi.2
    intro j
    change ContDiff ℝ ∞ fun s ↦
      ((A s : Mat n) * (O₁ s : Matrix (Fin n) (Fin n) ℝ).map ((↑) : ℝ → ℂ)) i j
    simp only [Matrix.mul_apply, Matrix.map_apply]
    exact ContDiff.sum fun k _ ↦
      (contDiff_pi.1 (contDiff_pi.1 hA i) k).mul
        (Complex.ofRealCLM.contDiff.comp (contDiff_pi.1 (contDiff_pi.1 hO₁ k) j))
  · intro s
    change ((A s : Mat n) * (stripOrthogonalComplexification (O₁ s) : Mat n)).realImage = _
    rw [stripOrthogonalComplexification_matrix]
    exact Matrix.realImage_mul_map_ofReal _
      ((Matrix.isUnit_iff_isUnit_det _).mpr (UnitaryGroup.det_isUnit (O₁ s)))
  · intro d s hs
    have hAs : A s = W₀ d := by
      apply hTail
      cases d
      · exact hs.trans (neg_le_neg (le_max_left R 1))
      · exact (le_max_left R 1).trans hs
    have hOs : O₁ s = C d := by
      cases d
      · exact hOL s (hs.trans (neg_le_neg (le_max_right R 1)))
      · exact hOR s ((le_max_right R 1).trans hs)
    change A s * stripOrthogonalComplexification (O₁ s) = W₁ d
    rw [hAs, hOs, ← hCompare d]

end JainFirst.Native.StripAnalysis
