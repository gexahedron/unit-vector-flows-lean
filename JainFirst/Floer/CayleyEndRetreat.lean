module

public import JainFirst.Floer.CenteredCayleyEndCharts
public import JainFirst.Floer.StripLikeEndShortening
import all JainFirst.Floer.CenteredCayleyEndCharts
import all JainFirst.Floer.StripLikeEndShortening
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Retreats in a fixed strip time coordinate are exact changes of its Cayley radius. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff

namespace JainFirst.Floer.CayleyEnds

/-- The positive retreat from an old radius to a more restrictive radius. -/
def radiusRetreat (out : Bool) (oldRadius newRadius : ℝ) : ℝ :=
  (if out then Real.log (newRadius / oldRadius) else Real.log (oldRadius / newRadius)) / Real.pi

theorem radiusRetreat_nonneg (out : Bool) {oldRadius newRadius : ℝ}
    (hOld : 0 < oldRadius) (hNew : 0 < newRadius)
    (hle : if out then oldRadius ≤ newRadius else newRadius ≤ oldRadius) :
    0 ≤ radiusRetreat out oldRadius newRadius := by
  apply div_nonneg _ Real.pi_pos.le
  cases out
  · exact Real.log_nonneg ((one_le_div hNew).2 hle)
  · exact Real.log_nonneg ((one_le_div hOld).2 hle)

/-- The actual radius after translating the strip length toward the puncture. -/
def shortenedRadius (out : Bool) (ρ δ : ℝ) : ℝ :=
  ρ * Real.exp (-Real.pi * StripLikeEnd.lengthTranslation out δ)

theorem shortenedRadius_retreat (out : Bool) {oldRadius newRadius : ℝ}
    (hOld : 0 < oldRadius) (hNew : 0 < newRadius) :
    shortenedRadius out oldRadius (radiusRetreat out oldRadius newRadius) = newRadius := by
  have hπ := Real.pi_ne_zero
  cases out
  · have he : -Real.pi * (Real.log (oldRadius / newRadius) / Real.pi) =
        -Real.log (oldRadius / newRadius) := by field_simp
    simp only [shortenedRadius, radiusRetreat, StripLikeEnd.lengthTranslation, Bool.false_eq_true, ite_false, he,
      Real.exp_neg, Real.exp_log (div_pos hOld hNew), inv_div]
    field_simp
  · have he : -Real.pi * -(Real.log (newRadius / oldRadius) / Real.pi) =
        Real.log (newRadius / oldRadius) := by field_simp
    simp only [shortenedRadius, radiusRetreat, StripLikeEnd.lengthTranslation, ite_true, he,
      Real.exp_log (div_pos hNew hOld)]
    field_simp

theorem shortenedRadius_pos (out : Bool) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) :
    0 < shortenedRadius out ρ δ := mul_pos hρ (Real.exp_pos _)

theorem shorten_centeredStrip (out : Bool) (c ρ δ : ℝ) (p : ℝ × ℝ) :
    centeredStrip c ρ (StripLikeEnd.shortenParameter out δ p) =
      centeredStrip c (shortenedRadius out ρ δ) p := by
  have h₁ : (StripLikeEnd.shortenParameter out δ p).1 = p.1 + StripLikeEnd.lengthTranslation out δ := rfl
  have h₂ := StripLikeEnd.shortenParameter_snd out δ p
  unfold centeredStrip
  rw [h₁, h₂, stripExp_length_translate]
  simp only [shortenedRadius, ofReal_mul, mul_assoc]

/-- An actual shortened chart is still the centered strip on its entire half-strip. -/
theorem shortenedEndChart_eq_centeredStrip {n : ℕ} {d : PolygonDomain n} {i : Fin (n + 1)}
    (A : StripLikeEnd d i) {c ρ : ℝ} (δ : ℝ) (hδ : 0 ≤ δ)
    (hA : EqOn A.toFun (centeredStrip c ρ) (endHalfStrip (decide (i = 0)))) :
    EqOn (A.shorten δ hδ).toFun (centeredStrip c (shortenedRadius (decide (i = 0)) ρ δ))
      (endHalfStrip (decide (i = 0))) := by
  intro q hq
  rw [A.shorten_apply, hA (StripLikeEnd.shortenParameter_mapsTo _ hδ hq), shorten_centeredStrip]

theorem radiusRetreat_contDiffOn {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set A}
    (out : Bool) {R S : A → ℝ} (hR : ContDiffOn ℝ ∞ R U) (hS : ContDiffOn ℝ ∞ S U)
    (hR₀ : ∀ a ∈ U, 0 < R a) (hS₀ : ∀ a ∈ U, 0 < S a) :
    ContDiffOn ℝ ∞ (fun a ↦ radiusRetreat out (R a) (S a)) U := by
  cases out
  · exact ((hR.div hS (fun a ha ↦ (hS₀ a ha).ne')).log
      (fun a ha ↦ (div_pos (hR₀ a ha) (hS₀ a ha)).ne')).div_const _
  · exact ((hS.div hR (fun a ha ↦ (hR₀ a ha).ne')).log
      (fun a ha ↦ (div_pos (hS₀ a ha) (hR₀ a ha)).ne')).div_const _

theorem shortenedRadius_contDiffOn {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set A}
    (out : Bool) {R δ : A → ℝ} (hR : ContDiffOn ℝ ∞ R U) (hδ : ContDiffOn ℝ ∞ δ U) :
    ContDiffOn ℝ ∞ (fun a ↦ shortenedRadius out (R a) (δ a)) U := by
  cases out
  · exact hR.mul ((contDiffOn_const.mul hδ).exp)
  · exact hR.mul ((contDiffOn_const.mul hδ.neg).exp)

end JainFirst.Floer.CayleyEnds
