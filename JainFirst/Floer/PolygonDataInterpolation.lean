module

public import JainFirst.Floer.StripLikeEndShortening
public import JainFirst.Floer.PolygonCalculus
public import JainFirst.Floer.PolygonDataTransport
import all JainFirst.Floer.StripLikeEndShortening
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# Shortening and interpolation of polygon perturbations

Shorten the first end charts before changing the coefficients. Once the
second set of charts agrees on the retained half-strips, the interpolation
retains the same one-form at every end.
-/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n}

private theorem shorten_zero {i : Fin (n + 1)} (A : StripLikeEnd d i) (h : (0 : ℝ) ≤ 0) :
    A.shorten 0 h = A := by
  have he : (A.shorten 0 h).toFun = A.toFun := by
    funext p
    have hz : StripLikeEnd.lengthTranslation (decide (i = 0)) 0 = 0 := by
      unfold StripLikeEnd.lengthTranslation
      split <;> simp
    rw [A.shorten_apply, StripLikeEnd.shortenParameter, hz]
    change A.toFun (p + 0) = _
    rw [add_zero]
  generalize A.shorten 0 h = B at he ⊢
  cases A
  cases B
  cases he
  rfl

/-- Interpolate the Hamiltonian coefficients and shorten the first charts.
The compatible structure is the one from the first datum. -/
def interpolateShortenedPolygonData (D B : PolygonData d form) (b : ℝ)
    (δ : Fin (n + 1) → ℝ) (hδ : ∀ i, 0 ≤ δ i) : PolygonData d form where
  hamiltonianReal z x := (1 - b) * D.hamiltonianReal z x + b * B.hamiltonianReal z x
  hamiltonianImag z x := (1 - b) * D.hamiltonianImag z x + b * B.hamiltonianImag z x
  smoothReal := (contMDiffOn_const.mul D.smoothReal).add (contMDiffOn_const.mul B.smoothReal)
  smoothImag := (contMDiffOn_const.mul D.smoothImag).add (contMDiffOn_const.mul B.smoothImag)
  complexStructure := D.complexStructure
  smoothStructure := D.smoothStructure
  compatible := D.compatible
  endChart i := (D.endChart i).shorten (δ i) (hδ i)
  separatedEnds i j hij := (D.separatedEnds hij).mono
    ((D.endChart i).shorten_image_subset (δ i) (hδ i))
    ((D.endChart j).shorten_image_subset (δ j) (hδ j))

theorem interpolateShortenedPolygonData_zero (D B : PolygonData d form)
    (hδ : ∀ _i : Fin (n + 1), (0 : ℝ) ≤ 0) :
    interpolateShortenedPolygonData D B 0 (fun _ ↦ 0) hδ = D := by
  let B₀ := interpolateShortenedPolygonData D B 0 (fun _ ↦ 0) hδ
  have h₁ : B₀.hamiltonianReal = D.hamiltonianReal := by simp [B₀, interpolateShortenedPolygonData]
  have h₂ : B₀.hamiltonianImag = D.hamiltonianImag := by simp [B₀, interpolateShortenedPolygonData]
  have h₃ : B₀.complexStructure = D.complexStructure := rfl
  have h₄ : B₀.endChart = D.endChart := funext fun i ↦ shorten_zero (D.endChart i) (hδ i)
  change B₀ = _
  generalize B₀ = F at h₁ h₂ h₃ h₄ ⊢
  cases D
  cases F
  cases h₁
  cases h₂
  cases h₃
  cases h₄
  rfl

theorem interpolateShortenedPolygonData_form (D B : PolygonData d form) (b : ℝ)
    (δ : Fin (n + 1) → ℝ) (hδ : ∀ i, 0 ≤ δ i) (z v : ℂ) (x : M) :
    (interpolateShortenedPolygonData D B b δ hδ).hamiltonianForm z x v =
      (1 - b) * D.hamiltonianForm z x v + b * B.hamiltonianForm z x v := by
  simp only [PolygonData.hamiltonianForm_apply, interpolateShortenedPolygonData]
  ring

theorem interpolateShortenedPolygonData_tangent (D B : PolygonData d form) (b : ℝ)
    (δ : Fin (n + 1) → ℝ) (hδ : ∀ i, 0 ≤ δ i) {z : ℂ} (x : M)
    (hD : D.hamiltonianForm z x (Complex.I * z) = 0)
    (hB : B.hamiltonianForm z x (Complex.I * z) = 0) :
    (interpolateShortenedPolygonData D B b δ hδ).hamiltonianForm z x (Complex.I * z) = 0 := by
  simp [interpolateShortenedPolygonData_form, hD, hB]

/-- The one-form restrictions hold on the selected ends throughout the interpolation. -/
theorem interpolateShortenedPolygonData_matchesEnds (D B : PolygonData d form) (b : ℝ)
    (δ : Fin (n + 1) → ℝ) (hδ : ∀ i, 0 ≤ δ i) (i : Fin (n + 1)) (x : M) (H : ℝ → ℝ)
    (hD : ∀ p ∈ endHalfStrip (decide (i = 0)), ∀ v : ℝ × ℝ, D.hamiltonianForm ((D.endChart i).toFun p) x
      (fderivWithin ℝ (D.endChart i).toFun (endHalfStrip (decide (i = 0))) p v) = v.2 * H p.2)
    (hB : ∀ p ∈ endHalfStrip (decide (i = 0)), ∀ v : ℝ × ℝ, B.hamiltonianForm ((B.endChart i).toFun p) x
      (fderivWithin ℝ (B.endChart i).toFun (endHalfStrip (decide (i = 0))) p v) = v.2 * H p.2)
    (hEq : b ≠ 0 → EqOn ((D.endChart i).shorten (δ i) (hδ i)).toFun (B.endChart i).toFun
      (endHalfStrip (decide (i = 0))))
    {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) (v : ℝ × ℝ) :
    let F := interpolateShortenedPolygonData D B b δ hδ
    let A := F.endChart i
    F.hamiltonianForm (A.toFun p) x (fderivWithin ℝ A.toFun (endHalfStrip (decide (i = 0))) p v) =
      v.2 * H p.2 := by
  dsimp only
  rw [interpolateShortenedPolygonData_form]
  let A := (D.endChart i).shorten (δ i) (hδ i)
  let U := endHalfStrip (decide (i = 0))
  change (1 - b) * D.hamiltonianForm (A.toFun p) x (fderivWithin ℝ A.toFun U p v) +
    b * B.hamiltonianForm (A.toFun p) x (fderivWithin ℝ A.toFun U p v) = _
  have h := (D.endChart i).shorten_preserves_timeForm (δ i) (hδ i)
    (fun z w ↦ D.hamiltonianForm z x w) H hD hp v
  rw [h]
  by_cases hb : b = 0
  · simp [hb]
  · rw [hEq hb hp, fderivWithin_congr' (hEq hb) hp, hB p hp v]
    ring

end JainFirst.Floer
