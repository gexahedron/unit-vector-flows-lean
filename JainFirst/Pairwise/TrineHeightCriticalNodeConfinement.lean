module

public import JainFirst.Pairwise.TrineHeightCriticalNeckSmallImage
public import Mathlib.Topology.Order.Compact

/-!
# First-exit confinement on a closed half-annulus

Uniform control on fixed-modulus shells and on chart-confined middle
annuli prevents a continuous map from leaving a prescribed target ball.
The middle estimate is used only after its image hypothesis has been
established. In particular, confinement of the whole neck is a conclusion.
-/

@[expose] public noncomputable section

open Complex Metric Set Topology

namespace JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- A closed half-annulus remains in a target chart if fixed-modulus
shells have small image, every already confined tail has a small middle
image, and the outer real point is close to the chart centre. The proof
uses the outermost possible exit and therefore never assumes that the
whole annulus already lies in the chart. -/
theorem halfAnnulus_mapsTo_ball_of_shell_and_confined_middle
    {M : Type*} [MetricSpace M] {u : ℂ → M} {q : M}
    {z₀ : ℂ} {a b R η : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hz₀ : z₀.im = 0) (hη : 0 < η) (hηR : 10 * η < R)
    (hu : ContinuousOn u
      {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b})
    (hAnchor : dist (u (z₀ + (b : ℂ))) q < η)
    (hShell : ∀ r ∈ Icc a b,
      ∀ x ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
      r / 2 ≤ ‖x - z₀‖ → ‖x - z₀‖ ≤ r →
      ∀ y ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
      r / 2 ≤ ‖y - z₀‖ → ‖y - z₀‖ ≤ r → dist (u x) (u y) ≤ η)
    (hMiddle : ∀ r ∈ Icc a b,
      MapsTo u {z : ℂ | 0 ≤ z.im ∧ r ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}
        (ball q R) →
      ∀ x ∈ {z : ℂ | 0 ≤ z.im ∧ 2 * r ≤ ‖z - z₀‖ ∧ 3 * ‖z - z₀‖ ≤ 2 * b},
      ∀ y ∈ {z : ℂ | 0 ≤ z.im ∧ 2 * r ≤ ‖z - z₀‖ ∧ 3 * ‖z - z₀‖ ≤ 2 * b},
        dist (u x) (u y) ≤ η) :
    MapsTo u {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}
      (ball q (R / 2)) := by
  let S := {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}
  have hSc : IsClosed S :=
    (isClosed_le continuous_const Complex.continuous_im).inter
      ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
  have hSk : IsCompact S := (isCompact_closedBall z₀ b).of_isClosed_subset hSc
    (fun z hz ↦ by simpa only [mem_closedBall, dist_eq_norm] using hz.2.2)
  let B := S ∩ (fun z ↦ dist (u z) q) ⁻¹' Ici (R / 2)
  have hBc : IsClosed B := ((continuous_id.dist continuous_const).comp_continuousOn hu).preimage_isClosed_of_isClosed
    hSc isClosed_Ici
  have hBk : IsCompact B := hSk.of_isClosed_subset hBc inter_subset_left
  let ray (r : ℝ) : ℂ := z₀ + (r : ℂ)
  have hRayNorm (r : ℝ) (hr : 0 ≤ r) : ‖ray r - z₀‖ = r := by
    simp only [ray, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr]
  have hRayIm (r : ℝ) : (ray r).im = 0 := by simp [ray, hz₀]
  have hRayMem {r : ℝ} (hr : r ∈ Icc a b) : ray r ∈ S := by
    exact ⟨le_of_eq (hRayIm r).symm, by rw [hRayNorm r (ha.le.trans hr.1)]; exact hr⟩
  have hb : 0 < b := ha.trans_le hab
  have hBmem : ray b ∈ S := hRayMem ⟨hab, le_rfl⟩
  have hBnorm : ‖ray b - z₀‖ = b := hRayNorm b hb.le
  intro z hz
  change dist (u z) q < R / 2
  by_contra! hBad
  obtain ⟨x, hx, hMax⟩ := hBk.exists_isMaxOn ⟨z, hz, hBad⟩
    (continuous_id.sub continuous_const).norm.continuousOn
  let ρ := ‖x - z₀‖
  have hρa : a ≤ ρ := hx.1.2.1
  have hρb : ρ ≤ b := hx.1.2.2
  have hρ : 0 < ρ := ha.trans_le hρa
  have hxBad : R / 2 ≤ dist (u x) q := hx.2
  have hxNorm : ‖x - z₀‖ = ρ := rfl
  have hOuter {y : ℂ} (hy : y ∈ S) (hyHalf : b / 2 ≤ ‖y - z₀‖) :
      dist (u y) (u (ray b)) ≤ η :=
    hShell b ⟨hab, le_rfl⟩ y hy hyHalf hy.2.2 (ray b) hBmem
      (by rw [hBnorm]; linarith only [hb]) hBnorm.le
  by_cases hρHalf : b / 2 ≤ ρ
  · have hxb := hOuter hx.1 hρHalf
    have ht := dist_triangle (u x) (u (ray b)) q
    change dist (u (ray b)) q < η at hAnchor
    linarith only [hxBad, hxb, ht, hAnchor, hηR, hη]
  have hρHalf' : ρ < b / 2 := lt_of_not_ge hρHalf
  have hTwoMem : ray (2 * ρ) ∈ S := hRayMem ⟨by linarith only [hρa, hρ], by linarith⟩
  have hTwoNorm : ‖ray (2 * ρ) - z₀‖ = 2 * ρ := hRayNorm _ (by positivity)
  have hxTwo : dist (u x) (u (ray (2 * ρ))) ≤ η :=
    hShell (2 * ρ) ⟨by linarith only [hρa, hρ], by linarith⟩ x hx.1
      (by rw [hxNorm]; linarith) (by rw [hxNorm]; linarith)
      _ hTwoMem (by rw [hTwoNorm]; linarith) hTwoNorm.le
  by_cases hρQuarter : b / 4 ≤ ρ
  · have hTwoOuter := hOuter hTwoMem (by rw [hTwoNorm]; linarith only [hρQuarter])
    have ht₁ := dist_triangle (u x) (u (ray (2 * ρ))) q
    have ht₂ := dist_triangle (u (ray (2 * ρ))) (u (ray b)) q
    change dist (u (ray b)) q < η at hAnchor
    linarith only [hxBad, hxTwo, hTwoOuter, ht₁, ht₂, hAnchor, hηR, hη]
  have hρQuarter' : ρ < b / 4 := lt_of_not_ge hρQuarter
  have hFourMem : ray (4 * ρ) ∈ S :=
    hRayMem ⟨by linarith only [hρa, hρ], by linarith⟩
  have hFourNorm : ‖ray (4 * ρ) - z₀‖ = 4 * ρ := hRayNorm _ (by positivity)
  have hTwoFour : dist (u (ray (2 * ρ))) (u (ray (4 * ρ))) ≤ η :=
    hShell (4 * ρ) ⟨by linarith only [hρa, hρ], by linarith⟩ _ hTwoMem
      (by rw [hTwoNorm]; linarith) (by rw [hTwoNorm]; linarith)
      _ hFourMem (by rw [hFourNorm]; linarith) hFourNorm.le
  by_cases hρEighth : b / 8 ≤ ρ
  · have hFourOuter := hOuter hFourMem (by rw [hFourNorm]; linarith only [hρEighth])
    have ht₁ := dist_triangle (u x) (u (ray (2 * ρ))) q
    have ht₂ := dist_triangle (u (ray (2 * ρ))) (u (ray (4 * ρ))) q
    have ht₃ := dist_triangle (u (ray (4 * ρ))) (u (ray b)) q
    change dist (u (ray b)) q < η at hAnchor
    linarith only [hxBad, hxTwo, hTwoFour, hFourOuter, ht₁, ht₂, ht₃, hAnchor, hηR, hη]
  have hρEighth' : ρ < b / 8 := lt_of_not_ge hρEighth
  have hTail : MapsTo u
      {y : ℂ | 0 ≤ y.im ∧ 2 * ρ ≤ ‖y - z₀‖ ∧ ‖y - z₀‖ ≤ b} (ball q R) := by
    intro y hy
    have hyS : y ∈ S := ⟨hy.1, by linarith only [hy.2.1, hρa, hρ], hy.2.2⟩
    have hyGood : dist (u y) q < R / 2 := by
      by_contra! hyBad
      have hmax := hMax (show y ∈ B from ⟨hyS, hyBad⟩)
      change ‖y - z₀‖ ≤ ρ at hmax
      linarith only [hmax, hy.2.1, hρ]
    exact hyGood.trans (by linarith only [hηR, hη])
  have hHalfNorm : ‖ray (b / 2) - z₀‖ = b / 2 := hRayNorm _ (by positivity)
  have hHalfMem : ray (b / 2) ∈ S :=
    hRayMem ⟨by linarith only [hρEighth', hρa, hρ], by linarith only [hb]⟩
  have hFourHalf : dist (u (ray (4 * ρ))) (u (ray (b / 2))) ≤ η :=
    hMiddle (2 * ρ) ⟨by linarith only [hρa, hρ], by linarith⟩ hTail
      _ ⟨le_of_eq (hRayIm _).symm, by rw [hFourNorm]; constructor <;> linarith⟩
      _ ⟨le_of_eq (hRayIm _).symm, by rw [hHalfNorm]; constructor <;> linarith⟩
  have hHalfOuter := hOuter hHalfMem hHalfNorm.ge
  have ht₁ := dist_triangle (u x) (u (ray (2 * ρ))) q
  have ht₂ := dist_triangle (u (ray (2 * ρ))) (u (ray (4 * ρ))) q
  have ht₃ := dist_triangle (u (ray (4 * ρ))) (u (ray (b / 2))) q
  have ht₄ := dist_triangle (u (ray (b / 2))) (u (ray b)) q
  change dist (u (ray b)) q < η at hAnchor
  linarith only [hxBad, hxTwo, hTwoFour, hFourHalf, hHalfOuter, ht₁, ht₂, ht₃,
    ht₄, hAnchor, hηR]

end JainFirst.StripCompactness
