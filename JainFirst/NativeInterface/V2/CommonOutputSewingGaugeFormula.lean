module

public import JainFirst.NativeInterface.V2.CommonOutputSewingClassification
import all JainFirst.NativeInterface.V2.CommonOutputSewingClassification
import all JainFirst.NativeInterface.V2.CommonOutputSewing
import all JainFirst.NativeInterface.V2.OneNodeSecondNodalEnd
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeWideCollars
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.TriangleGauge

/-! Explicit affine formulas for both actual normalized second sewing gauges. -/

open Complex Function Metric Set TauCeti
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.CommonOutputSewing

open Floer Floer.UnaryStrip MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

/-- The dilation coordinate extends linearly across the nodal parameter. -/
def secondInputDilationLinear (r : ℝ) : ℝ := 2 * r / (1 + oneNodeCayleyGap)

theorem secondInputDilation_eq_linear (r : ℝ) (hr : 0 < r) :
    secondInputDilation r hr = secondInputDilationLinear r := by
  have hn : nextGap normalizedTriangle (1 : Fin 2) = 1 := by
    unfold nextGap
    rw [dite_eq_right (by decide : ¬ (1 : Fin 2).val + 1 < 2)]
  have hw : width normalizedTriangle childArity = separation := by
    change finiteCoordinate normalizedTriangle (1 : Fin 2) -
      finiteCoordinate normalizedTriangle (0 : Fin 2) = b - a
    rw [coordinate_first, coordinate_second]
    rfl
  change (2 * r) * nextGap normalizedTriangle (1 : Fin 2) /
    (nextGap normalizedTriangle (1 : Fin 2) + width normalizedTriangle childArity) =
      2 * r / (1 + separation)
  rw [hn, hw, mul_one]

private theorem secondNormalizer_cayley (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    {w : ℂ} (hw : 0 ≤ w.im) :
    (stableNormalizer (by decide : 2 ≤ 3) (rawSecondInputParent r hr hr')).toFun (cayley w) =
      cayley ((w + (secondInputDilation r hr : ℂ) * (a : ℂ)) /
        ((1 + secondInputDilation r hr : ℝ) : ℂ)) := by
  let D := rawSecondInputParent r hr hr'
  let B := frameTriangle (by decide : 2 ≤ 3) D
  let s := secondInputDilation r hr
  have hpos : 0 < 1 + s := by linarith [secondInputDilation_pos r hr]
  have hdeg : (b - a) ≠ 0 := sub_ne_zero.mpr a_lt_b.ne'
  have ha := rawAngles r hr hr'
  have h1 : triangleCayleyCoordinate B 1 = a := by
    change boundaryCayleyCoordinate (D.angle 1 - D.angle 0) = a
    rw [ha]
    change boundaryCayleyCoordinate (boundaryCayleyAngle a - 0) = a
    rw [sub_zero, boundaryCayleyCoordinate_angle]
  have h3 : triangleCayleyCoordinate B 2 = b + s * (b - a) := by
    change boundaryCayleyCoordinate (D.angle 3 - D.angle 0) = _
    rw [ha]
    change boundaryCayleyCoordinate (boundaryCayleyAngle (b + s * (b - a)) - 0) = _
    rw [sub_zero, boundaryCayleyCoordinate_angle]
  have hOut : B.puncture 0 = 1 :=
    mergedDomain_output normalizedTriangle normalizedTriangle 1 childArity r hr hr'
  let k := triangleGaugeScale B normalizedTriangle
  let δ := triangleGaugeShift B normalizedTriangle
  have hk : k = 1 / (1 + s) := by
    dsimp only [k, triangleGaugeScale]
    rw [show triangleCayleyCoordinate normalizedTriangle 1 = a from coordinate_first,
      show triangleCayleyCoordinate normalizedTriangle 2 = b from coordinate_second, h1, h3]
    rw [show b + s * (b - a) - a = (1 + s) * (b - a) by ring]
    field_simp [hpos.ne', hdeg]
  have hδ : δ = a - k * a := by
    dsimp only [δ, triangleGaugeShift, k]
    rw [show triangleCayleyCoordinate normalizedTriangle 1 = a from coordinate_first, h1]
  have hw₁ : cayley w ≠ 1 := by
    intro h
    exact (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hw).2 (Set.mem_singleton_iff.mpr h)
  have hIm : 0 ≤ ((k : ℂ) * w).im := by
    simpa only [mul_im, ofReal_im, ofReal_re, zero_mul, add_zero] using
      mul_nonneg (triangleGaugeScale_pos B normalizedTriangle).le hw
  change (triangleGauge B normalizedTriangle).toFun (cayley w) = _
  simp only [triangleGauge, DiscAutomorphism.trans, DiscAutomorphism.symm,
    StableExtraction.rotationDisc, Function.comp_apply]
  rw [hOut, triangle_puncture_0, inv_one, one_mul, one_mul, scaleDisc_eq_cayley _ _ hw₁]
  change (translateDisc δ).toFun (cayley ((k : ℂ) * inverseCayley (cayley w))) = _
  rw [inverseCayley_cayley hw, translateDisc_toCayley δ hIm]
  congr 1
  rw [hδ, hk]
  change ((1 / (1 + s) : ℝ) : ℂ) * w + ((a - 1 / (1 + s) * a : ℝ) : ℂ) =
    (w + (s : ℂ) * (a : ℂ)) / ((1 + s : ℝ) : ℂ)
  push_cast
  have hn : ((1 + s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  push_cast at hn
  field_simp [hn]
  ring

private def scaledUpper (s : ℝ) (v : Fin 2) (z : ℂ) : ℂ :=
  Fin.cases (inverseCayley z + (s : ℂ) * (a : ℂ))
    (fun _ ↦ (b : ℂ) + (s : ℂ) * inverseCayley z) v

/-- The denominator of the normalized component embedding, with the common
normalization denominator already cleared. -/
def secondInputRationalDenominator (s : ℝ) (v : Fin 2) (z : ℂ) : ℂ :=
  scaledUpper s v z + ((1 + s : ℝ) : ℂ) * I

/-- A total rational extension of the two component maps across (s=0). -/
def secondInputRationalEmbed (s : ℝ) (v : Fin 2) (z : ℂ) : ℂ :=
  (scaledUpper s v z - ((1 + s : ℝ) : ℂ) * I) / secondInputRationalDenominator s v z

theorem secondInputRationalDenominator_ne_zero {s : ℝ} (hs : 0 ≤ s) (v : Fin 2) {z : ℂ}
    (hz : z ∈ closedDisc) (h1 : z ≠ 1) :
    secondInputRationalDenominator s v z ≠ 0 := by
  have hzIm := inverseCayley_im_nonneg hz h1
  have hW : 0 ≤ (scaledUpper s v z).im := by
    fin_cases v
    · change 0 ≤ (inverseCayley z + (s : ℂ) * (a : ℂ)).im
      simpa only [add_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_mul, add_zero] using hzIm
    · change 0 ≤ ((b : ℂ) + (s : ℂ) * inverseCayley z).im
      simpa only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add] using
        mul_nonneg hs hzIm
  intro he
  have h := congrArg Complex.im he
  unfold secondInputRationalDenominator at h
  simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
    add_zero, zero_im] at h
  linarith

private theorem cayley_scaled (z : ℂ) (s : ℝ) (hs : 0 < 1 + s) :
    cayley (z / ((1 + s : ℝ) : ℂ)) =
      (z - ((1 + s : ℝ) : ℂ) * I) / (z + ((1 + s : ℝ) : ℂ) * I) := by
  let k : ℂ := (1 + s : ℝ)
  have h : k ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have h₁ : (z - k * I) / k = z / k - I := by
    rw [sub_div, mul_comm k I, mul_div_cancel_right₀ _ h]
  have h₂ : (z + k * I) / k = z / k + I := by
    rw [add_div, mul_comm k I, mul_div_cancel_right₀ _ h]
  change (z / k - I) / (z / k + I) = (z - k * I) / (z + k * I)
  rw [← h₁, ← h₂, div_div_div_cancel_right₀ h]

theorem secondInputRationalEmbed_root_eq (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    {z : ℂ} (hz : z ∈ closedDisc) (h1 : z ≠ 1) :
    secondInputRationalEmbed (secondInputDilation r hr) 0 z =
      (secondInputRootGauge r hr hr').toFun z := by
  let s := secondInputDilation r hr
  let f := stableNormalizer (by decide : 2 ≤ 3) (rawSecondInputParent r hr hr')
  change _ = f.toFun ((outputFrame normalizedTriangle).toFun z)
  rw [triangle_outputFrame_toFun]
  have h := secondNormalizer_cayley r hr hr' (inverseCayley_im_nonneg hz h1)
  rw [cayley_inverseCayley h1, cayley_scaled _ s (by linarith [secondInputDilation_pos r hr])] at h
  exact h.symm

theorem secondInputRationalEmbed_child_eq (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    {z : ℂ} (hz : z ∈ closedDisc) (h1 : z ≠ 1) :
    secondInputRationalEmbed (secondInputDilation r hr) 1 z =
      (secondInputChildGauge r hr hr').toFun z := by
  let s := secondInputDilation r hr
  let w := (b : ℂ) + (s : ℂ) * (inverseCayley z - (a : ℂ))
  let f := stableNormalizer (by decide : 2 ≤ 3) (rawSecondInputParent r hr hr')
  change _ = f.toFun ((rawChildGauge r hr).toFun z)
  have hw : 0 ≤ w.im := by
    dsimp only [w]
    simpa only [add_im, ofReal_im, mul_im, ofReal_re, sub_im, sub_zero, zero_mul, add_zero,
      zero_add] using mul_nonneg (secondInputDilation_pos r hr).le (inverseCayley_im_nonneg hz h1)
  have hu : ((rawChildGauge r hr).toFun z) = cayley w := by
    have h := rawChildGauge_cayley r hr (inverseCayley_im_nonneg hz h1)
    rwa [cayley_inverseCayley h1] at h
  have hW : w + (s : ℂ) * (a : ℂ) = scaledUpper s 1 z := by
    change (b : ℂ) + (s : ℂ) * (inverseCayley z - (a : ℂ)) + (s : ℂ) * (a : ℂ) =
      (b : ℂ) + (s : ℂ) * inverseCayley z
    ring
  rw [hu, secondNormalizer_cayley r hr hr' hw, hW,
    cayley_scaled _ s (by linarith [secondInputDilation_pos r hr])]
  rfl

theorem secondInputRationalEmbed_zero_root {z : ℂ} (h1 : z ≠ 1) :
    secondInputRationalEmbed 0 0 z = z := by
  unfold secondInputRationalEmbed secondInputRationalDenominator scaledUpper
  simp only [Fin.cases_zero, ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul]
  exact cayley_inverseCayley h1

theorem secondInputRationalEmbed_zero_child (z : ℂ) :
    secondInputRationalEmbed 0 1 z = normalizedTriangle.puncture 2 := by
  rw [triangle_puncture_2]
  change ((b : ℂ) + (0 : ℝ) * inverseCayley z - ((1 + (0 : ℝ) : ℝ) : ℂ) * I) /
    ((b : ℂ) + (0 : ℝ) * inverseCayley z + ((1 + (0 : ℝ) : ℝ) : ℂ) * I) = realCayley b
  simp only [ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul]
  rfl

/-- Joint smoothness on the true rational domain includes a neighborhood of
every punctured-triangle point at (s=0). -/
theorem contDiffAt_secondInputRationalEmbed (v : Fin 2) {p : ℝ × ℂ} (h1 : p.2 ≠ 1)
    (hden : secondInputRationalDenominator p.1 v p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℂ ↦ secondInputRationalEmbed q.1 v q.2) p := by
  have hU := (contDiffAt_inverseCayley h1).comp p contDiff_snd.contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ ↦ (q.1 : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p contDiff_fst.contDiffAt
  have hUpper : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ ↦ scaledUpper q.1 v q.2) p := by
    fin_cases v
    · exact hU.add (hs.mul contDiffAt_const)
    · exact contDiffAt_const.add (hs.mul hU)
  have hk : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ ↦ ((1 + q.1 : ℝ) : ℂ) * I) p := by
    have ha : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ ↦ 1 + q.1) p :=
      contDiffAt_const.add contDiff_fst.contDiffAt
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p ha).mul contDiffAt_const
  have hD : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ ↦ secondInputRationalDenominator q.1 v q.2) p :=
    hUpper.add hk
  unfold secondInputRationalEmbed
  simpa only [div_eq_mul_inv, Pi.inv_apply] using! (hUpper.sub hk).mul (hD.inv hden)

end JainFirst.NativeInterface.V2.CommonOutputSewing
