module

public import JainFirst.Native.StripAnalysis.StripDiagonalMatrixGauge
public import JainFirst.Native.StripAnalysis.StripCircleAngle
public import JainFirst.Native.StripAnalysis.StripScalarCrossingProfile
public import JainFirst.Native.StripAnalysis.StripScalarAngleFredholm
import Mathlib.Analysis.Matrix.Normed

/-! Diagonal end frames keep their actual scalar spectra under the strip gauge. -/

public noncomputable section

open Complex Function Matrix Set TauCeti
open scoped BoundedContinuousFunction ContDiff Matrix.Norms.Elementwise

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local notation "Pt" => (ℝ × ℝ)
local notation "Mat" n => Matrix (Fin n) (Fin n) ℂ
local notation "U" n => Matrix.unitaryGroup (Fin n) ℂ

/-- The exact strip gauge produces actual bounded smooth scalar angles with the
original end angles modulo full turns. The lower boundary stays real. -/
theorem exists_smooth_stripGauge_diagonalAngles
    {n : ℕ} (A : ℝ → U (n + 1)) (hA : ContDiff ℝ ∞ (fun s ↦ (A s : Mat (n + 1))))
    (l r : Fin (n + 1) → ℝ) {R : ℝ} (hR : 0 < R)
    (hL : ∀ s ≤ -R, A s = unitaryTorusHom _ (fun i ↦ Circle.exp (-l i)))
    (hU : ∀ s ≥ R, A s = unitaryTorusHom _ (fun i ↦ Circle.exp (-r i))) :
    ∃ (b : Pt → Mat (n + 1)) (q : Fin (n + 1) → ℝ →ᵇ ℝ)
      (m k : Fin (n + 1) → ℤ),
      ContDiff ℝ ∞ b ∧ (∀ z, (b z).det ≠ 0) ∧ (∀ i, ContDiff ℝ ∞ (q i)) ∧
      (∀ s, b (s, 0) = 1 ∧ b (s, 1) * (A s : Mat (n + 1)) =
        diagonal (fun i ↦ scalarStripAngleVector (q i s))) ∧
      (∀ z, R + 1 ≤ |z.1| → b z = 1) ∧
      (∀ s ≤ -R, ∀ i, q i s = l i + m i * (2 * Real.pi)) ∧
      (∀ s ≥ R, ∀ i, q i s = r i + k i * (2 * Real.pi)) := by
  let χ (s : ℝ) := TauCeti.Floer.pregluingCutoff (s / R)
  have hχ : ContDiff ℝ ∞ χ := TauCeti.Floer.contDiff_pregluingCutoff.comp (contDiff_id.div_const R)
  let f (s : ℝ) (i : Fin (n + 1)) := r i + χ s * (l i - r i)
  let d₀ (s : ℝ) (i : Fin (n + 1)) := Circle.exp (-f s i)
  have hf (i : Fin (n + 1)) : ContDiff ℝ ∞ (fun s ↦ f s i) :=
    contDiff_const.add (hχ.mul contDiff_const)
  have hd₀ (i : Fin (n + 1)) : ContDiff ℝ ∞ (fun s ↦ (d₀ s i : ℂ)) := by
    simp only [d₀, Circle.coe_exp]
    exact (((Complex.ofRealCLM.contDiff.comp (hf i).neg).mul contDiff_const).cexp)
  have hL₀ (s : ℝ) (hs : s ≤ -R) (i : Fin (n + 1)) : d₀ s i = Circle.exp (-l i) := by
    have h := TauCeti.Floer.pregluingCutoff_of_le_neg_one
      ((div_le_iff₀ hR).2 (by simpa using hs))
    change Circle.exp (-(r i + TauCeti.Floer.pregluingCutoff (s / R) * (l i - r i))) = _
    rw [h]
    congr 1
    ring
  have hU₀ (s : ℝ) (hs : R ≤ s) (i : Fin (n + 1)) : d₀ s i = Circle.exp (-r i) := by
    have h := TauCeti.Floer.pregluingCutoff_of_one_le ((one_le_div hR).2 hs)
    change Circle.exp (-(r i + TauCeti.Floer.pregluingCutoff (s / R) * (l i - r i))) = _
    simp only [h, zero_mul, add_zero]
  have hEnds (s : ℝ) (hs : R ≤ |s|) : A s = unitaryTorusHom _ (d₀ s) := by
    by_cases hs₀ : s ≤ 0
    · rw [abs_of_nonpos hs₀] at hs
      have h : s ≤ -R := by linarith
      rw [hL s h, funext (hL₀ s h)]
    · rw [abs_of_pos (lt_of_not_ge hs₀)] at hs
      rw [hU s hs, funext (hU₀ s hs)]
  obtain ⟨b, d, hb, hDet, hd, hEdge, hTail, hdTail⟩ :=
    exists_smooth_stripGauge_diagonalize_unitary A hA d₀ hd₀ hR hEnds
  have hLift (i : Fin (n + 1)) :
      ∃ (q : ℝ →ᵇ ℝ) (m k : ℤ), ContDiff ℝ ∞ q ∧
        (∀ s, d s i = Circle.exp (-q s)) ∧
        (∀ s ≤ -R, q s = l i + m * (2 * Real.pi)) ∧
        ∀ s ≥ R, q s = r i + k * (2 * Real.pi) := by
    have hc : Continuous (fun s ↦ d s i) := continuous_induced_rng.2 (hd i).continuous
    let e : C(ℝ, Circle) := ⟨fun s ↦ (d s i)⁻¹, hc.inv⟩
    have he : ContDiff ℝ ∞ (fun s ↦ (e s : ℂ)) := by
      change ContDiff ℝ ∞ (fun s ↦ ((d s i)⁻¹ : Circle) : ℝ → ℂ)
      simp only [Circle.coe_inv_eq_conj]
      exact Complex.conjCLE.contDiff.comp (hd i)
    have hLeft (s : ℝ) (hs : s ≤ -R) : e s = Circle.exp (l i) := by
      change (d s i)⁻¹ = _
      rw [hdTail s (by rw [abs_of_nonpos (by linarith)]; linarith), hL₀ s hs, ← Circle.exp_neg, neg_neg]
    have hRight (s : ℝ) (hs : R ≤ s) : e s = Circle.exp (r i) := by
      change (d s i)⁻¹ = _
      rw [hdTail s (hs.trans (le_abs_self s)), hU₀ s hs, ← Circle.exp_neg, neg_neg]
    obtain ⟨q, m, k, hq, hExp, hl, hr⟩ :=
      exists_bounded_contDiff_circle_angle_of_plateau e he R (l i) (r i) hLeft hRight
    refine ⟨q, m, k, hq, fun s ↦ ?_, hl, hr⟩
    rw [Circle.exp_neg, hExp]
    exact (inv_inv (d s i)).symm
  choose q m k hq hExp hLeft hRight using hLift
  refine ⟨b, q, m, k, hb, hDet, hq, fun s ↦ ⟨(hEdge s).1, ?_⟩,
    hTail, fun s hs i ↦ hLeft i s hs, fun s hs i ↦ hRight i s hs⟩
  rw [(hEdge s).2]
  congr 1
  funext i
  rw [hExp i s, Circle.coe_exp, scalarStripAngleVector]

end JainFirst.Native.StripAnalysis

