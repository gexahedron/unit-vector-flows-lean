module

public import JainFirst.Pairwise.TrineSpatialSectionUnitaryPlateau
public import JainFirst.Native.StripAnalysis.StripPlateauCompactification
import all JainFirst.Native.StripAnalysis.StripDiagonalMatrixGauge
import Mathlib.Tactic.Ring

/-!
# Compactified smooth unitary plateaux on the actual strip parameter

A single unitary field simultaneously retains the prescribed entire end
paths on the two compactified faces and the literal smooth plateaux in the
cylindrical coordinates. Only its longitudinal interpolation is compressed.
-/

public noncomputable section

open Function Matrix Matrix.UnitaryGroup Set TauCeti
open scoped ContDiff Matrix.Norms.Elementwise

namespace JainFirst.Pairwise.TrineAmbient

open Floer JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Mat" n => Matrix (Fin n) (Fin n) ℂ
local notation "U" n => Matrix.unitaryGroup (Fin n) ℂ

/-- Smooth unitary end paths extend over the actual compactified strip with
literal, not asymptotic, cylindrical end plateaux. -/
theorem exists_trineSpatial_smoothCompactUnitaryPathPlateau {n : ℕ}
    (L R : ℝ → U n) (hL : ContDiff ℝ ∞ (fun t ↦ (L t : Mat n)))
    (hR : ContDiff ℝ ∞ (fun t ↦ (R t : Mat n))) :
    ∃ G : C(Square, U n),
      ContDiffOn ℝ ∞ (fun w : Point ↦ (G (stripParameter w.1, chordParameter w.2) : Mat n)) Floer.closedStrip ∧
      (∀ t, G (chordStart, t) = L (t : ℝ)) ∧ (∀ t, G (chordFinish, t) = R (t : ℝ)) ∧
      (∀ s ≤ -1, ∀ t : ChordInterval, G (stripParameter s, t) = L (t : ℝ)) ∧
      (∀ s ≥ 1, ∀ t : ChordInterval, G (stripParameter s, t) = R (t : ℝ)) := by
  let m : ℝ := 1 / 2
  obtain ⟨C, hC, hCL, hCR⟩ := exists_smooth_stripUnitary_plateau (L m) (R m)
  let χ (s : ℝ) := TauCeti.Floer.pregluingCutoff s
  have hχ : ContDiff ℝ ∞ χ := TauCeti.Floer.contDiff_pregluingCutoff
  have hχL (s : ℝ) (hs : s ≤ -1) : χ s = 1 :=
    TauCeti.Floer.pregluingCutoff_of_le_neg_one hs
  have hχR (s : ℝ) (hs : 1 ≤ s) : χ s = 0 :=
    TauCeti.Floer.pregluingCutoff_of_one_le hs
  obtain ⟨X, hX, hX₀, hX₁⟩ := exists_stripPlateauCompactification χ hχ.continuous 1 0 1 hχL hχR
  obtain ⟨C', hC', hC'₀, hC'₁⟩ := exists_stripPlateauCompactification C
    (continuous_induced_rng.2 hC.continuous) (L m) (R m) 1 hCL hCR
  let a (q : Square) := X q.1 * (q.2 : ℝ) + (1 - X q.1) * m
  let b (q : Square) := (1 - X q.1) * (q.2 : ℝ) + X q.1 * m
  have hx : Continuous (fun q : Square ↦ X q.1) := X.continuous.comp continuous_fst
  have ht : Continuous (fun q : Square ↦ (q.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
  have ha : Continuous a :=
    (hx.mul ht).add ((continuous_const.sub hx).mul continuous_const)
  have hb : Continuous b :=
    ((continuous_const.sub hx).mul ht).add (hx.mul continuous_const)
  have hLc : Continuous L := continuous_induced_rng.2 hL.continuous
  have hRc : Continuous R := continuous_induced_rng.2 hR.continuous
  let g (q : Square) := L (a q) * (L m)⁻¹ * C' q.1 * (R m)⁻¹ * R (b q)
  have hg : Continuous g := ((((hLc.comp ha).mul continuous_const).mul
    (C'.continuous.comp continuous_fst)).mul continuous_const).mul (hRc.comp hb)
  refine ⟨⟨g, hg⟩, ?_, ?_, ?_, ?_, ?_⟩
  · let a' (w : Point) := χ w.1 * w.2 + (1 - χ w.1) * m
    let b' (w : Point) := (1 - χ w.1) * w.2 + χ w.1 * m
    let g' (w : Point) := L (a' w) * (L m)⁻¹ * C w.1 * (R m)⁻¹ * R (b' w)
    have hχ' : ContDiff ℝ ∞ (fun w : Point ↦ χ w.1) := hχ.comp contDiff_fst
    have ha' : ContDiff ℝ ∞ a' :=
      (hχ'.mul contDiff_snd).add ((contDiff_const.sub hχ').mul contDiff_const)
    have hb' : ContDiff ℝ ∞ b' :=
      ((contDiff_const.sub hχ').mul contDiff_snd).add (hχ'.mul contDiff_const)
    have hg' : ContDiff ℝ ∞ (fun w ↦ (g' w : Mat n)) :=
      contDiff_complexMatrix_mul (contDiff_complexMatrix_mul (contDiff_complexMatrix_mul
        (contDiff_complexMatrix_mul (hL.comp ha') contDiff_const) (hC.comp contDiff_fst))
          contDiff_const) (hR.comp hb')
    refine hg'.contDiffOn.congr ?_
    intro w hw
    have ht' : (chordParameter w.2 : ℝ) = w.2 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one hw)
    change (g (stripParameter w.1, chordParameter w.2) : Mat n) = _
    simp only [g, g', a, a', b, b', hX, hC', ht']
  · intro t
    have hA : a (chordStart,t) = t := by
      change X chordStart * (t : ℝ) + (1 - X chordStart) * m = _
      rw [hX₀]
      ring
    have hB : b (chordStart,t) = m := by
      change (1 - X chordStart) * (t : ℝ) + X chordStart * m = _
      rw [hX₀]
      ring
    change L (a (chordStart,t)) * (L m)⁻¹ * C' chordStart * (R m)⁻¹ * R (b (chordStart,t)) = _
    rw [hA, hB, hC'₀]
    simp [mul_assoc]
  · intro t
    have hA : a (chordFinish,t) = m := by
      change X chordFinish * (t : ℝ) + (1 - X chordFinish) * m = _
      rw [hX₁]
      ring
    have hB : b (chordFinish,t) = t := by
      change (1 - X chordFinish) * (t : ℝ) + X chordFinish * m = _
      rw [hX₁]
      ring
    change L (a (chordFinish,t)) * (L m)⁻¹ * C' chordFinish * (R m)⁻¹ * R (b (chordFinish,t)) = _
    rw [hA, hB, hC'₁]
    simp
  · intro s hs t
    change g (stripParameter s, t) = _
    simp [g, a, b, hX, hC', hχL s hs, hCL s hs, mul_assoc]
  · intro s hs t
    change g (stripParameter s, t) = _
    simp [g, a, b, hX, hC', hχR s hs, hCR s hs]

end JainFirst.Pairwise.TrineAmbient
