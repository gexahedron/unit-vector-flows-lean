module

public import JainFirst.Floer.QuadrilateralTransitionCoordinates
public import JainFirst.Floer.CayleyEndRetreat
import all JainFirst.Floer.QuadrilateralCayleyBaseline
import all JainFirst.Floer.TwoInputCayleyInheritance
import all JainFirst.NativeInterface.V2.CommonOutputSewingGaugeFormula

/-! A common baseline shortens every end from either enlarged sewing family. -/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface.V2

open Floer Floer.CayleyEnds CommonOutputSewing

private def minInputRadius : ℝ := min (twoInputTriangleEndRadius 1) (twoInputTriangleEndRadius 2)

/-- A common positive baseline scale, small enough for both sewings at once. -/
def quadrilateralBaselineScale : ℝ :=
  min 1 (min ((1 + twoInputTriangleEndRadius 0)⁻¹) (16 * minInputRadius / oneNodeCayleyGap))

theorem quadrilateralBaselineScale_pos : 0 < quadrilateralBaselineScale := by
  have h0 := twoInputTriangleEndRadius_pos 0
  have hm : 0 < minInputRadius := lt_min (twoInputTriangleEndRadius_pos 1) (twoInputTriangleEndRadius_pos 2)
  exact lt_min one_pos (lt_min (inv_pos.mpr (by linarith)) (div_pos (mul_pos (by norm_num) hm) oneNodeCayleyGap_pos))

theorem quadrilateralBaselineScale_le_one : quadrilateralBaselineScale ≤ 1 := min_le_left _ _

private theorem inputScale_bound :
    quadrilateralBaselineScale * oneNodeCayleyGap / 16 ≤ minInputRadius := by
  have h₀ : quadrilateralBaselineScale ≤ 16 * minInputRadius / oneNodeCayleyGap :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h₁ := (le_div_iff₀ oneNodeCayleyGap_pos).1 h₀
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).2 (by simpa only [mul_comm 16 minInputRadius] using h₁)

private theorem outputScale_bound :
    twoInputTriangleEndRadius 0 ≤ quadrilateralOutputRadius quadrilateralBaselineScale := by
  have h₀ : quadrilateralBaselineScale ≤ (1 + twoInputTriangleEndRadius 0)⁻¹ :=
    (min_le_right _ _).trans (min_le_left _ _)
  rw [← one_div] at h₀
  have h1 : (0 : ℝ) < 1 + twoInputTriangleEndRadius 0 := by linarith [twoInputTriangleEndRadius_pos 0]
  have he := (le_div_iff₀ h1).1 h₀
  have hb : 1 + twoInputTriangleEndRadius 0 ≤ 1 / quadrilateralBaselineScale :=
    (le_div_iff₀ quadrilateralBaselineScale_pos).2 (by simpa only [mul_comm] using he)
  rw [one_div] at hb
  unfold quadrilateralOutputRadius
  linarith [oneNodeCayleyGap_pos]

private theorem baselineInputRadius_eq (d : NormalizedDomain 3) :
    quadrilateralInputRadius d quadrilateralBaselineScale =
      (quadrilateralBaselineScale * oneNodeCayleyGap / 16) *
        oneNodeNormalizedScale d * (1 - oneNodeNormalizedScale d) := by
  unfold quadrilateralInputRadius
  rw [quadrilateralCayleyStep_eq]
  field_simp [oneNodeCayleyGap_pos.ne']

/-- In the first channel the common baseline only shortens the inherited ends. -/
theorem quadrilateralBaseline_first_radius_le (d : NormalizedDomain 3) (i : Fin 4) :
    if i = 0 then firstParentCayleyRadius (oneNodeNormalizedScale d) i ≤ quadrilateralCayleyRadius d quadrilateralBaselineScale i
    else quadrilateralCayleyRadius d quadrilateralBaselineScale i ≤ firstParentCayleyRadius (oneNodeNormalizedScale d) i := by
  let t := oneNodeNormalizedScale d
  let ρ := quadrilateralInputRadius d quadrilateralBaselineScale
  have ht := oneNodeNormalizedScale_pos d
  have ht' := oneNodeNormalizedScale_lt_one d
  have hsm : ρ ≤ t * minInputRadius := by
    change quadrilateralInputRadius d quadrilateralBaselineScale ≤ _
    rw [baselineInputRadius_eq]
    change (quadrilateralBaselineScale * oneNodeCayleyGap / 16) * t * (1 - t) ≤ _
    rw [mul_comm (quadrilateralBaselineScale * oneNodeCayleyGap / 16) t]
    have hk : 0 ≤ t * (quadrilateralBaselineScale * oneNodeCayleyGap / 16) :=
      mul_nonneg ht.le (div_nonneg (mul_nonneg quadrilateralBaselineScale_pos.le oneNodeCayleyGap_pos.le) (by norm_num))
    exact (mul_le_of_le_one_right hk (by linarith)).trans (mul_le_mul_of_nonneg_left inputScale_bound ht.le)
  have h₁ : minInputRadius ≤ twoInputTriangleEndRadius 1 := min_le_left _ _
  have h₂ : minInputRadius ≤ twoInputTriangleEndRadius 2 := min_le_right _ _
  fin_cases i
  · change 1 * twoInputTriangleEndRadius 0 ≤ quadrilateralOutputRadius quadrilateralBaselineScale
    rw [one_mul]
    exact outputScale_bound
  · change ρ ≤ t * twoInputTriangleEndRadius 1
    exact hsm.trans (mul_le_mul_of_nonneg_left h₁ ht.le)
  · change ρ ≤ t * twoInputTriangleEndRadius 2
    exact hsm.trans (mul_le_mul_of_nonneg_left h₂ ht.le)
  · change ρ ≤ 1 * twoInputTriangleEndRadius 2
    rw [one_mul]
    exact hsm.trans ((mul_le_mul_of_nonneg_left h₂ ht.le).trans
      (mul_le_of_le_one_left (twoInputTriangleEndRadius_pos 2).le ht'.le))

/-- In the second channel the same baseline only shortens the inherited ends. -/
theorem quadrilateralBaseline_second_radius_le (d : NormalizedDomain 3)
    (hsmall : secondInputDilationLinear (secondInputRecoveredParameter d) ≤ 1) (i : Fin 4) :
    let s := secondInputDilationLinear (secondInputRecoveredParameter d)
    if i = 0 then secondParentCayleyRadius s i ≤ quadrilateralCayleyRadius d quadrilateralBaselineScale i
    else quadrilateralCayleyRadius d quadrilateralBaselineScale i ≤ secondParentCayleyRadius s i := by
  let t := oneNodeNormalizedScale d
  let s := secondInputDilationLinear (secondInputRecoveredParameter d)
  let ρ := quadrilateralInputRadius d quadrilateralBaselineScale
  have ht := oneNodeNormalizedScale_pos d
  have ht' := oneNodeNormalizedScale_lt_one d
  have hsForm : s = (1 - t) / t := secondInputDilationLinear_recovered d
  have hs : 0 < s := hsForm ▸ div_pos (sub_pos.mpr ht') ht
  have hs' : 0 < 1 + s := by linarith
  have hst : s * t = 1 - t := (eq_div_iff ht.ne').mp hsForm
  have htForm : 1 - t = s / (1 + s) := by
    apply (eq_div_iff hs'.ne').2
    calc
      (1 - t) * (1 + s) = s + (1 - t) - s * t := by ring
      _ = s := by rw [hst, add_sub_cancel_right]
  have hsm : ρ ≤ s / (1 + s) * minInputRadius := by
    change quadrilateralInputRadius d quadrilateralBaselineScale ≤ _
    rw [baselineInputRadius_eq]
    change (quadrilateralBaselineScale * oneNodeCayleyGap / 16) * t * (1 - t) ≤ _
    rw [htForm]
    have h₀ : 0 ≤ s / (1 + s) := (div_pos hs hs').le
    have hk : 0 ≤ s / (1 + s) * (quadrilateralBaselineScale * oneNodeCayleyGap / 16) :=
      mul_nonneg h₀ (div_nonneg (mul_nonneg quadrilateralBaselineScale_pos.le oneNodeCayleyGap_pos.le) (by norm_num))
    calc
      _ = s / (1 + s) * (quadrilateralBaselineScale * oneNodeCayleyGap / 16) * t := by ring
      _ ≤ _ := (mul_le_of_le_one_right hk ht'.le).trans (mul_le_mul_of_nonneg_left inputScale_bound h₀)
  have h₁ : minInputRadius ≤ twoInputTriangleEndRadius 1 := min_le_left _ _
  have h₂ : minInputRadius ≤ twoInputTriangleEndRadius 2 := min_le_right _ _
  fin_cases i
  · change 1 * twoInputTriangleEndRadius 0 / (1 + s) ≤ quadrilateralOutputRadius quadrilateralBaselineScale
    rw [one_mul]
    exact (div_le_self (twoInputTriangleEndRadius_pos 0).le (by linarith)).trans outputScale_bound
  · change ρ ≤ 1 * twoInputTriangleEndRadius 1 / (1 + s)
    rw [one_mul]
    calc
      ρ ≤ s / (1 + s) * twoInputTriangleEndRadius 1 :=
        hsm.trans (mul_le_mul_of_nonneg_left h₁ (div_pos hs hs').le)
      _ = s * twoInputTriangleEndRadius 1 / (1 + s) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_of_le_one_left (twoInputTriangleEndRadius_pos 1).le hsmall) hs'.le
  · change ρ ≤ s * twoInputTriangleEndRadius 1 / (1 + s)
    rw [← div_mul_eq_mul_div]
    exact hsm.trans (mul_le_mul_of_nonneg_left h₁ (div_pos hs hs').le)
  · change ρ ≤ s * twoInputTriangleEndRadius 2 / (1 + s)
    rw [← div_mul_eq_mul_div]
    exact hsm.trans (mul_le_mul_of_nonneg_left h₂ (div_pos hs hs').le)

/-- A smooth transition with prescribed endpoints. -/
def polygonIntervalTransition (l h x : ℝ) : ℝ := Real.smoothTransition ((x - l) / (h - l))

theorem polygonIntervalTransition_zero {l h x : ℝ} (hlh : l < h) (hx : x ≤ l) :
    polygonIntervalTransition l h x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hlh).le)

theorem polygonIntervalTransition_one {l h x : ℝ} (hlh : l < h) (hx : h ≤ x) :
    polygonIntervalTransition l h x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hlh)).2 (sub_le_sub_right hx l))

theorem polygonIntervalTransition_nonneg (l h x : ℝ) : 0 ≤ polygonIntervalTransition l h x :=
  Real.smoothTransition.nonneg _

theorem polygonIntervalTransition_contDiff (l h : ℝ) : ContDiff ℝ ∞ (polygonIntervalTransition l h) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

end JainFirst.NativeInterface.V2
