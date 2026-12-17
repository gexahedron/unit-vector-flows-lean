module

public import JainFirst.Native.StripAnalysis.StripUnitaryEndNormalization
import all JainFirst.Native.StripAnalysis.StripDiagonalMatrixGauge

/-!
# A smooth unitary extension of the two literal height end paths

The entire two transverse unitary paths are kept unchanged on the two
infinite tails. Only their midpoint gauges are joined in the middle.
Unlike a compactified linear reparameterization, this construction has
literally zero longitudinal derivative on both tails.
-/

public noncomputable section

open Matrix Matrix.UnitaryGroup TauCeti
open scoped ContDiff Matrix.Norms.Elementwise

namespace JainFirst.Pairwise.TrineAmbient

open JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

local notation "Point" => (ℝ × ℝ)
local notation "Mat" n => Matrix (Fin n) (Fin n) ℂ
local notation "U" n => Matrix.unitaryGroup (Fin n) ℂ

/-- Smooth unitary paths specified on the ends extend to a single smooth
unitary field retaining the exact paths, not just endpoint values. -/
theorem exists_trineSpatial_smoothUnitaryPathPlateau {n : ℕ}
    (L R : ℝ → U n) (hL : ContDiff ℝ ∞ (fun t ↦ (L t : Mat n)))
    (hR : ContDiff ℝ ∞ (fun t ↦ (R t : Mat n))) :
    ∃ G : Point → U n, ContDiff ℝ ∞ (fun w ↦ (G w : Mat n)) ∧
      (∀ s ≤ -1, ∀ t, G (s, t) = L t) ∧ (∀ s ≥ 1, ∀ t, G (s, t) = R t) := by
  let m : ℝ := 1 / 2
  obtain ⟨C, hC, hCL, hCR⟩ := exists_smooth_stripUnitary_plateau (L m) (R m)
  let χ (s : ℝ) := TauCeti.Floer.pregluingCutoff s
  let a (w : Point) := χ w.1 * w.2 + (1 - χ w.1) * m
  let b (w : Point) := (1 - χ w.1) * w.2 + χ w.1 * m
  have hχ : ContDiff ℝ ∞ (fun w : Point ↦ χ w.1) :=
    TauCeti.Floer.contDiff_pregluingCutoff.comp contDiff_fst
  have ha : ContDiff ℝ ∞ a :=
    (hχ.mul contDiff_snd).add ((contDiff_const.sub hχ).mul contDiff_const)
  have hb : ContDiff ℝ ∞ b :=
    ((contDiff_const.sub hχ).mul contDiff_snd).add (hχ.mul contDiff_const)
  let G (w : Point) := L (a w) * (L m)⁻¹ * C w.1 * (R m)⁻¹ * R (b w)
  refine ⟨G, ?_, ?_, ?_⟩
  · exact contDiff_complexMatrix_mul
      (contDiff_complexMatrix_mul (contDiff_complexMatrix_mul
        (contDiff_complexMatrix_mul (hL.comp ha) contDiff_const) (hC.comp contDiff_fst))
          contDiff_const) (hR.comp hb)
  · intro s hs t
    have hχs : χ s = 1 := TauCeti.Floer.pregluingCutoff_of_le_neg_one hs
    have hA : a (s, t) = t := by simp [a, hχs]
    have hB : b (s, t) = m := by simp [b, hχs]
    simp [G, hA, hB, hCL s hs, mul_assoc]
  · intro s hs t
    have hχs : χ s = 0 := TauCeti.Floer.pregluingCutoff_of_one_le hs
    have hA : a (s, t) = m := by simp [a, hχs]
    have hB : b (s, t) = t := by simp [b, hχs]
    simp [G, hA, hB, hCR s hs]

end JainFirst.Pairwise.TrineAmbient
