module

public import JainFirst.Native.StripAnalysis.StripDetOneGauge
public import TauCeti.Analysis.Calculus.ContDiff.Matrix
import all JainFirst.DiscSplitGauge
import Mathlib.Analysis.Matrix.Normed

/-!
# Exact diagonalization of a unitary boundary frame with diagonal ends

Extract its determinant winding into one diagonal entry. The determinant-one remainder
fills across the strip with bottom identity and with both end plateaux fixed.
-/

public noncomputable section

open Complex Function Matrix Set TauCeti
open Matrix.UnitaryGroup
open scoped ContDiff Matrix.Norms.Elementwise

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

local notation "Pt" => (ℝ × ℝ)
local notation "Mat" n => Matrix (Fin n) (Fin n) ℂ
local notation "U" n => Matrix.unitaryGroup (Fin n) ℂ

private theorem contDiff_complexMatrix_mul {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {n : ℕ} {A B₀ : B → Mat n} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B₀) :
    ContDiff ℝ ∞ (fun s ↦ A s * B₀ s) := by
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ ↦
    ((contDiff_pi.1 (contDiff_pi.1 hA i) k).mul (contDiff_pi.1 (contDiff_pi.1 hB k) j))

private theorem contDiff_unitaryMatrix_inv {n : ℕ}
    {A : ℝ → U n} (hA : ContDiff ℝ ∞ (fun s ↦ (A s : Mat n))) :
    ContDiff ℝ ∞ (fun s ↦ ((A s)⁻¹ : U n) : ℝ → Mat n) := by
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  change ContDiff ℝ ∞ (fun s : ℝ ↦ Complex.conjCLE ((A s : Mat n) j i))
  exact Complex.conjCLE.contDiff.comp (contDiff_pi.1 (contDiff_pi.1 hA j) i)

private theorem contDiff_diagonal_unitary {n : ℕ}
    {f : ℝ → Fin n → Circle} (hf : ∀ i, ContDiff ℝ ∞ (fun s ↦ (f s i : ℂ))) :
    ContDiff ℝ ∞ (fun s ↦ (unitaryTorusHom (Fin n) (f s) : Mat n)) := by
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  by_cases hij : i = j
  · subst j
    simpa only [coe_unitaryTorusHom, diagonal_apply_eq] using hf i
  · simp only [coe_unitaryTorusHom, diagonal_apply_ne _ hij]
    exact contDiff_const

/-- A smooth unitary top frame equal to a diagonal reference on both tails is taken to
a smooth diagonal frame by a smooth invertible strip field. The lower edge and the tails
are fixed. Only the first diagonal phase can change in the compact part. -/
theorem exists_smooth_stripGauge_diagonalize_unitary
    {n : ℕ} (A : ℝ → U (n + 1)) (hA : ContDiff ℝ ∞ (fun s ↦ (A s : Mat (n + 1))))
    (d₀ : ℝ → Fin (n + 1) → Circle) (hd₀ : ∀ i, ContDiff ℝ ∞ (fun s ↦ (d₀ s i : ℂ)))
    {R : ℝ} (hR : 0 < R)
    (hEnd : ∀ s, R ≤ |s| → A s = unitaryTorusHom (Fin (n + 1)) (d₀ s)) :
    ∃ (b : Pt → Mat (n + 1)) (d : ℝ → Fin (n + 1) → Circle),
      ContDiff ℝ ∞ b ∧ (∀ z, (b z).det ≠ 0) ∧
      (∀ i, ContDiff ℝ ∞ (fun s ↦ (d s i : ℂ))) ∧
      (∀ s, b (s, 0) = 1 ∧
        b (s, 1) * (A s : Mat (n + 1)) = diagonal (fun i ↦ (d s i : ℂ))) ∧
      (∀ z, R + 1 ≤ |z.1| → b z = 1) ∧
      (∀ s, R ≤ |s| → d s = d₀ s) := by
  let D₀ (s : ℝ) : U (n + 1) := unitaryTorusHom _ (d₀ s)
  let g (s : ℝ) : U (n + 1) := (D₀ s)⁻¹ * A s
  let ρ (s : ℝ) : Circle := detCircle (g s)
  let dρ (s : ℝ) (i : Fin (n + 1)) : Circle := if i = 0 then ρ s else 1
  let d (s : ℝ) (i : Fin (n + 1)) := d₀ s i * dρ s i
  let D (s : ℝ) : U (n + 1) := unitaryTorusHom _ (d s)
  let E (s : ℝ) : U (n + 1) := (D s)⁻¹ * A s
  have hD₀ : ContDiff ℝ ∞ (fun s ↦ (D₀ s : Mat (n + 1))) := contDiff_diagonal_unitary hd₀
  have hg : ContDiff ℝ ∞ (fun s ↦ (g s : Mat (n + 1))) :=
    contDiff_complexMatrix_mul (contDiff_unitaryMatrix_inv hD₀) hA
  have hρ : ContDiff ℝ ∞ (fun s ↦ (ρ s : ℂ)) := by
    simp only [ρ, coe_detCircle]
    exact ContDiff.matrix_det fun i j ↦ contDiff_pi.1 (contDiff_pi.1 hg i) j
  have hdρ (i : Fin (n + 1)) : ContDiff ℝ ∞ (fun s ↦ (dρ s i : ℂ)) := by
    by_cases hi : i = 0
    · simpa only [dρ, hi, ite_true] using hρ
    · simp only [dρ, hi, ite_false, Circle.coe_one]
      exact contDiff_const
  have hd (i : Fin (n + 1)) : ContDiff ℝ ∞ (fun s ↦ (d s i : ℂ)) := by
    simpa only [d, Circle.coe_mul] using (hd₀ i).mul (hdρ i)
  have hD : ContDiff ℝ ∞ (fun s ↦ (D s : Mat (n + 1))) := contDiff_diagonal_unitary hd
  have hDi := contDiff_unitaryMatrix_inv hD
  have hE : ContDiff ℝ ∞ (fun s ↦ (E s : Mat (n + 1))) := contDiff_complexMatrix_mul hDi hA
  have hDprod (s : ℝ) :
      D s = D₀ s * JainFirst.DiscSobolev.determinantDiagonal n (ρ s) := by
    change unitaryTorusHom _ (d₀ s * dρ s) = _
    rw [map_mul]
    rfl
  have hEDet (s : ℝ) : detCircle (E s) = 1 := by
    change detCircle ((D s)⁻¹ * A s) = 1
    rw [hDprod, _root_.mul_inv_rev, mul_assoc, ← show g s = (D₀ s)⁻¹ * A s from rfl,
      map_mul, map_inv, JainFirst.DiscSobolev.detCircle_determinantDiagonal]
    exact inv_mul_cancel (ρ s)
  have hdEnd (s : ℝ) (hs : R ≤ |s|) : d s = d₀ s := by
    have hgs : g s = 1 := by
      change (D₀ s)⁻¹ * A s = 1
      rw [hEnd s hs]
      exact inv_mul_cancel (D₀ s)
    have hρs : ρ s = 1 := by simp [ρ, hgs]
    funext i
    simp [d, dρ, hρs]
  have hETail (s : ℝ) (hs : R ≤ |s|) : E s = 1 := by
    change (D s)⁻¹ * A s = 1
    have hDs : D s = A s := by
      change unitaryTorusHom _ (d s) = _
      rw [hdEnd s hs, hEnd s hs]
    rw [hDs, inv_mul_cancel]
  let e (s : ℝ) : Mat (n + 1) := ((E s)⁻¹ : U (n + 1))
  obtain ⟨β, hβ, hβinv, hEdge, hTail⟩ := exists_smooth_stripGauge_of_det_one e
    (contDiff_unitaryMatrix_inv hE) (fun s ↦ ((E s)⁻¹).property)
    (fun s ↦ by
      change (((E s)⁻¹ : U (n + 1)) : Mat (n + 1)).det = 1
      rw [← coe_detCircle, map_inv, hEDet, inv_one]
      rfl)
    hR (fun s hs ↦ by simp [e, hETail s hs])
  let b (z : Pt) : Mat (n + 1) := (D z.1 : Mat (n + 1)) * β z * ((D z.1)⁻¹ : U (n + 1))
  refine ⟨b, d, contDiff_complexMatrix_mul
    (contDiff_complexMatrix_mul (hD.comp contDiff_fst) hβ) (hDi.comp contDiff_fst),
    ?_, hd, ?_, ?_, hdEnd⟩
  · intro z
    simp only [b, det_mul]
    exact mul_ne_zero (mul_ne_zero
      ((det_isUnit (D z.1)).ne_zero) (hβinv z))
      ((det_isUnit ((D z.1)⁻¹)).ne_zero)
  · intro s
    have hDinv : (D s : Mat (n + 1)) * ((D s)⁻¹ : U (n + 1)) = 1 :=
      congrArg Subtype.val (mul_inv_cancel (D s))
    constructor
    · change (D s : Mat (n + 1)) * β (s, 0) * ((D s)⁻¹ : U (n + 1)) = 1
      rw [(hEdge s).1, mul_one, hDinv]
    · change (D s : Mat (n + 1)) * β (s, 1) * ((D s)⁻¹ : U (n + 1)) * A s = _
      rw [(hEdge s).2]
      change (D s : Mat (n + 1)) * ((E s)⁻¹ : U (n + 1)) *
        ((D s)⁻¹ : U (n + 1)) * A s = _
      have h : D s * (E s)⁻¹ * (D s)⁻¹ * A s = D s := by
        rw [mul_assoc (D s * (E s)⁻¹)]
        change D s * (E s)⁻¹ * E s = D s
        rw [mul_assoc, inv_mul_cancel, mul_one]
      exact (congrArg Subtype.val h).trans (coe_unitaryTorusHom (d s))
  · intro z hz
    change (D z.1 : Mat (n + 1)) * β z * ((D z.1)⁻¹ : U (n + 1)) = 1
    rw [hTail z hz, mul_one]
    exact congrArg Subtype.val (mul_inv_cancel (D z.1))

end JainFirst.Native.StripAnalysis

