module

public import JainFirst.Floer.ConsecutiveBlockSeedSelector
public import JainFirst.Floer.ConsecutiveBlockBodyProjective
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! A signed smooth arity selector using only the finite marks in the active block. -/

public noncomputable section

open Complex Set
open scoped ContDiff

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

variable {n : ℕ}

/-- The finite coordinates used by a block. Marks outside it are immaterial. -/
def projectiveBlockSeedCoordinates (B : ConsecutiveMarkBlock n) (u : Fin n → ℂ) (i : Fin n) : ℝ :=
  if i ∈ Icc B.first B.last then (inverseCayley (u i)).re else 0

/-- The elementary symmetric selector in this signed projective frame. -/
def projectiveBlockSeedSelector (r : ℕ) (B : ConsecutiveMarkBlock n) (u : Fin n → ℂ) : ℝ :=
  blockSeedSelector r (projectiveBlockSeedCoordinates B u) B

theorem projectiveBlockSeedCoordinates_eq_of_mark (B : ConsecutiveMarkBlock n) {u : Fin n → ℂ}
    {i : Fin n} (hi : i ∈ Icc B.first B.last) {x : ℝ} (h : u i = realBoundaryPoint x) :
    projectiveBlockSeedCoordinates B u i = x := by
  rw [projectiveBlockSeedCoordinates,ite_eq_left hi,h]
  have hx : inverseCayley (realBoundaryPoint x) = (x : ℂ) := inverseCayley_cayley (by simp)
  rw [hx,ofReal_re]

theorem projectiveBlockSeedSelector_real (r : ℕ) (B : ConsecutiveMarkBlock n) (x : Fin n → ℝ) :
    projectiveBlockSeedSelector r B (fun j ↦ realBoundaryPoint (x j)) = blockSeedSelector r x B := by
  apply blockSeedSelector_congr
  intro i hi
  exact projectiveBlockSeedCoordinates_eq_of_mark B hi rfl

theorem projectiveBlockSeedCoordinates_contDiffAt (B : ConsecutiveMarkBlock n) {u : Fin n → ℂ}
    (hFinite : ∀ i ∈ Icc B.first B.last, u i ≠ 1) :
    ContDiffAt ℝ ∞ (projectiveBlockSeedCoordinates B) u := by
  apply contDiffAt_pi.mpr
  intro i
  by_cases hi : i ∈ Icc B.first B.last
  · have h := (contDiffAt_inverseCayley (hFinite i hi)).comp u
      ((contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) i).contDiffAt (x := u))
    have hReal : ContDiffAt ℝ ∞ (fun v : Fin n → ℂ ↦ (inverseCayley (v i)).re) u :=
      reCLM.contDiff.contDiffAt.comp u h
    simpa only [projectiveBlockSeedCoordinates,ite_eq_left hi] using hReal
  · have h : (fun v : Fin n → ℂ ↦ projectiveBlockSeedCoordinates B v i) = fun _ ↦ 0 := by
      funext v
      exact ite_eq_right hi
    rw [h]
    exact contDiffAt_const

/-- The projective coefficient is smooth once the actual interior marks and width survive. -/
theorem projectiveBlockSeedSelector_contDiffAt (r : ℕ) (B : ConsecutiveMarkBlock n) {u : Fin n → ℂ}
    (hFinite : ∀ i ∈ Icc B.first B.last, u i ≠ 1) (hW : B.width (projectiveBlockSeedCoordinates B u) ≠ 0) :
    ContDiffAt ℝ ∞ (projectiveBlockSeedSelector r B) u := by
  exact ContDiffAt.comp u (f := projectiveBlockSeedCoordinates B) (g := fun x ↦ blockSeedSelector r x B)
    (blockSeedSelector_contDiffAt r B hW) (projectiveBlockSeedCoordinates_contDiffAt B hFinite)

end JainFirst.NativeInterface.V2
