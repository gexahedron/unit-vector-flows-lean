module

public import JainFirst.Unconditional.Extraction.EnergyArea.MaskGradients
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import all JainFirst.Floer.ConsecutiveBlockCoreMasks

/-!
# The curvature density in the half-plane coordinate and its integral

Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, §8g after (8.12) and §9i, Lemma 9.5:
the curvature integral is bounded independently of the domain. In the half-plane coordinate the
curvature of the selected block data is dominated by the density

`curvatureDensity x w = Σ_B ( blockAnnuli x B w / |w − x_{first B}|² + 1[|ζ_B(w) − i| ≤ 1/4] / width_B² )`

(transition annuli of fixed modulus, and core discs of radius `width/4` at height `width`).
Its integral over the plane is at most `curvatureDensityBound n`, **independently of the marks**:
an annulus `ρ ≤ |w − c| ≤ kρ` carries `∫ |w − c|⁻² ≤ π k²` and a core disc carries `π/16`.
-/

public noncomputable section

open Complex Function MeasureTheory Metric Set
open scoped ENNReal

namespace JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open JainFirst.NativeInterface.V2

theorem measurable_inv_normSq_sub (c : ℂ) : Measurable (fun w : ℂ ↦ 1 / ‖w - c‖ ^ 2) :=
  measurable_const.div ((measurable_id.sub_const c).norm.pow_const 2)

theorem measureReal_closedBall (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall c r) = r ^ 2 * Real.pi := by
  rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi]

theorem annulus_subset_closedBall (c : ℂ) (ρ₁ ρ₂ : ℝ) : annulus c ρ₁ ρ₂ ⊆ closedBall c ρ₂ :=
  fun w hw ↦ by rw [mem_closedBall, dist_eq_norm]; exact (mem_annulus.mp hw).2

/-- **Annuli of fixed modulus** carry a bounded amount of `|w − c|⁻²`. -/
theorem integrable_annulus_and_le {α β s : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hs : 0 ≤ s) (c : ℂ) :
    Integrable ((annulus c (α * s) (β * s)).indicator fun w ↦ 1 / ‖w - c‖ ^ 2) ∧
      ∫ w, (annulus c (α * s) (β * s)).indicator (fun w ↦ 1 / ‖w - c‖ ^ 2) w ≤
        Real.pi * (β / α) ^ 2 := by
  set S := annulus c (α * s) (β * s)
  have hS : MeasurableSet S := measurableSet_annulus c _ _
  have hfin : volume S ≠ ∞ := ((measure_mono (annulus_subset_closedBall c _ _)).trans_lt
    measure_closedBall_lt_top).ne
  have hbd : ∀ w ∈ S, ‖1 / ‖w - c‖ ^ 2‖ ≤ 1 / (α * s) ^ 2 := by
    intro w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hw' := mem_annulus.mp hw
    rcases hs.lt_or_eq with hpos | hzero
    · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hw'.1 2)
    · have h0 : ‖w - c‖ = 0 := le_antisymm (by
        have := hw'.2; rwa [← hzero, mul_zero] at this) (norm_nonneg _)
      rw [h0, ← hzero]; simp
  have hint : IntegrableOn (fun w ↦ 1 / ‖w - c‖ ^ 2) S :=
    Measure.integrableOn_of_bounded hfin (measurable_inv_normSq_sub c).aestronglyMeasurable
      ((ae_restrict_iff' hS).mpr (Filter.Eventually.of_forall hbd))
  refine ⟨(integrable_indicator_iff hS).mpr hint, ?_⟩
  rw [integral_indicator hS]
  have h1 : ∫ w in S, 1 / ‖w - c‖ ^ 2 ≤ ∫ w in S, 1 / (α * s) ^ 2 :=
    setIntegral_mono_on hint (integrableOn_const hfin) hS fun w hw ↦ by
      have := hbd w hw; rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
  rw [setIntegral_const, smul_eq_mul] at h1
  have h2 : volume.real S ≤ (β * s) ^ 2 * Real.pi := by
    rw [← measureReal_closedBall c (mul_nonneg (hα.le.trans hαβ) hs)]
    exact measureReal_mono (annulus_subset_closedBall c _ _) measure_closedBall_lt_top.ne
  refine h1.trans ?_
  rcases hs.lt_or_eq with hpos | hzero
  · calc volume.real S * (1 / (α * s) ^ 2) ≤ (β * s) ^ 2 * Real.pi * (1 / (α * s) ^ 2) := by
          gcongr
      _ = Real.pi * (β / α) ^ 2 := by field_simp
  · rw [← hzero, mul_zero]; simp; positivity

/-- **Core discs** carry `∫ 1[|ζ − i| ≤ 1/4] / width² = π/16`. -/
theorem integrable_coreDisc_and_le (c W : ℝ) (hW : 0 ≤ W) :
    Integrable (fun w : ℂ ↦ (closedBall Complex.I (1 / 4)).indicator 1 ((w - c) / (W : ℂ)) / W ^ 2) ∧
      ∫ w : ℂ, (closedBall Complex.I (1 / 4)).indicator 1 ((w - c) / (W : ℂ)) / W ^ 2 ≤
        Real.pi / 16 := by
  rcases hW.lt_or_eq with hpos | hzero
  · set S := closedBall ((c : ℂ) + (W : ℂ) * Complex.I) (W / 4)
    have hWc : (W : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
    have hmem (w : ℂ) : (w - c) / (W : ℂ) ∈ closedBall Complex.I (1 / 4) ↔ w ∈ S := by
      rw [mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm]
      have he : (w - c) / (W : ℂ) - Complex.I = (w - (c + W * Complex.I)) / (W : ℂ) := by
        field_simp
        ring
      rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
        div_le_iff₀ hpos]
      constructor <;> intro h <;> linarith
    have heq : (fun w : ℂ ↦ (closedBall Complex.I (1 / 4)).indicator 1 ((w - c) / (W : ℂ)) / W ^ 2) =
        S.indicator fun _ ↦ 1 / W ^ 2 := by
      funext w
      by_cases h : w ∈ S
      · rw [indicator_of_mem h, indicator_of_mem ((hmem w).mpr h), Pi.one_apply]
      · rw [indicator_of_notMem h, indicator_of_notMem (fun h' ↦ h ((hmem w).mp h')), zero_div]
    rw [heq]
    have hS : MeasurableSet S := measurableSet_closedBall
    refine ⟨(integrable_indicator_iff hS).mpr (integrableOn_const measure_closedBall_lt_top.ne), ?_⟩
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul,
      measureReal_closedBall _ (by positivity)]
    apply le_of_eq
    field_simp
    ring
  · have h0 : (fun w : ℂ ↦ (closedBall Complex.I (1 / 4)).indicator 1 ((w - c) / (W : ℂ)) / W ^ 2) =
        fun _ ↦ 0 := by
      funext w
      rw [← hzero]
      simp
    rw [h0]
    exact ⟨integrable_zero _ _ _, by simp; positivity⟩

variable {n : ℕ}

/-- The core coordinate of a block in the half-plane coordinate. -/
theorem blockCoreCoordinate_eq (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) :
    blockCoreCoordinate x B w = (w - x B.first) / (B.width x : ℂ) := by
  unfold blockCoreCoordinate; rfl

/-- **The curvature density** of the block data in the half-plane coordinate. -/
@[expose] def curvatureDensity (x : Fin n → ℝ) (w : ℂ) : ℝ :=
  ∑ B : ConsecutiveMarkBlock n, (blockAnnuli x B w / ‖w - x B.first‖ ^ 2 +
    (closedBall Complex.I (1 / 4)).indicator 1 (blockCoreCoordinate x B w) / B.width x ^ 2)

/-- The integral bound of the curvature density, depending only on the arity. -/
def curvatureDensityBound (n : ℕ) : ℝ := Fintype.card (ConsecutiveMarkBlock n) * (5 * Real.pi)

theorem curvatureDensity_nonneg (x : Fin n → ℝ) (w : ℂ) : 0 ≤ curvatureDensity x w :=
  Finset.sum_nonneg fun B _ ↦ add_nonneg (div_nonneg (blockAnnuli_nonneg x B w) (by positivity))
    (div_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (by positivity))

private theorem indicator_div_eq (S : Set ℂ) (c : ℂ) (w : ℂ) :
    S.indicator (1 : ℂ → ℝ) w / ‖w - c‖ ^ 2 = S.indicator (fun w ↦ 1 / ‖w - c‖ ^ 2) w := by
  by_cases h : w ∈ S
  · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply]
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_div]

private theorem neighbor_integrable_and_le (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n)
    (j : Option (Fin n)) :
    Integrable (fun w ↦ neighborAnnulus x B j w / ‖w - x B.first‖ ^ 2) ∧
      ∫ w, neighborAnnulus x B j w / ‖w - x B.first‖ ^ 2 ≤ Real.pi * (9 / 8) ^ 2 := by
  cases j with
  | none =>
    simp only [neighborAnnulus, Option.elim_none, zero_div]
    exact ⟨integrable_zero _ _ _, by simp; positivity⟩
  | some i =>
    have h := integrable_annulus_and_le (α := 4 / 9) (β := 1 / 2) (s := |x i - x B.first|)
      (by norm_num) (by norm_num) (abs_nonneg _) (x B.first)
    have he : (fun w ↦ neighborAnnulus x B (some i) w / ‖w - x B.first‖ ^ 2) =
        (annulus (x B.first) (4 / 9 * |x i - x B.first|) (1 / 2 * |x i - x B.first|)).indicator
          fun w ↦ 1 / ‖w - x B.first‖ ^ 2 := funext fun w ↦ indicator_div_eq _ _ w
    rw [he]
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    norm_num

theorem integrable_curvatureDensity_and_le (x : Fin n → ℝ) (hx : Monotone x) :
    Integrable (curvatureDensity x) ∧ ∫ w, curvatureDensity x w ≤ curvatureDensityBound n := by
  have hblock (B : ConsecutiveMarkBlock n) :
      Integrable (fun w ↦ blockAnnuli x B w / ‖w - x B.first‖ ^ 2 +
        (closedBall Complex.I (1 / 4)).indicator 1 (blockCoreCoordinate x B w) / B.width x ^ 2) ∧
      ∫ w, (blockAnnuli x B w / ‖w - x B.first‖ ^ 2 +
        (closedBall Complex.I (1 / 4)).indicator 1 (blockCoreCoordinate x B w) / B.width x ^ 2) ≤
        5 * Real.pi := by
    have hW := B.width_nonneg hx
    obtain ⟨i1, b1⟩ := integrable_annulus_and_le (α := 3 / 2) (β := 15 / 8) (s := B.width x)
      (by norm_num) (by norm_num) hW (x B.first)
    obtain ⟨i2, b2⟩ := neighbor_integrable_and_le x B B.leftNeighbor
    obtain ⟨i3, b3⟩ := neighbor_integrable_and_le x B B.rightNeighbor
    obtain ⟨i4, b4⟩ := integrable_coreDisc_and_le (x B.first) (B.width x) hW
    have he : (fun w ↦ blockAnnuli x B w / ‖w - x B.first‖ ^ 2 +
        (closedBall Complex.I (1 / 4)).indicator 1 (blockCoreCoordinate x B w) / B.width x ^ 2) =
        fun w ↦ (((annulus (x B.first) (3 / 2 * B.width x) (15 / 8 * B.width x)).indicator
          (fun w ↦ 1 / ‖w - x B.first‖ ^ 2) w +
          neighborAnnulus x B B.leftNeighbor w / ‖w - x B.first‖ ^ 2) +
          neighborAnnulus x B B.rightNeighbor w / ‖w - x B.first‖ ^ 2) +
          (closedBall Complex.I (1 / 4)).indicator 1 ((w - x B.first) / (B.width x : ℂ)) /
            B.width x ^ 2 := by
      funext w
      rw [← indicator_div_eq, blockCoreCoordinate_eq]
      unfold blockAnnuli
      ring
    rw [he]
    have i12 : Integrable (fun w ↦ (annulus (x B.first) (3 / 2 * B.width x)
        (15 / 8 * B.width x)).indicator (fun w ↦ 1 / ‖w - x B.first‖ ^ 2) w +
        neighborAnnulus x B B.leftNeighbor w / ‖w - x B.first‖ ^ 2) := i1.add i2
    have i123 : Integrable (fun w ↦ (annulus (x B.first) (3 / 2 * B.width x)
        (15 / 8 * B.width x)).indicator (fun w ↦ 1 / ‖w - x B.first‖ ^ 2) w +
        neighborAnnulus x B B.leftNeighbor w / ‖w - x B.first‖ ^ 2 +
        neighborAnnulus x B B.rightNeighbor w / ‖w - x B.first‖ ^ 2) := i12.add i3
    refine ⟨i123.add i4, ?_⟩
    rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2]
    have hpi := Real.pi_pos
    norm_num at b1 b2 b3 b4 ⊢
    linarith
  have hint : Integrable (curvatureDensity x) := by
    have := integrable_finsetSum (Finset.univ : Finset (ConsecutiveMarkBlock n))
      (fun B _ ↦ (hblock B).1)
    unfold curvatureDensity
    exact this
  refine ⟨hint, ?_⟩
  unfold curvatureDensity
  rw [integral_finsetSum _ (fun B _ ↦ (hblock B).1)]
  unfold curvatureDensityBound
  calc ∑ B : ConsecutiveMarkBlock n, ∫ w, (blockAnnuli x B w / ‖w - x B.first‖ ^ 2 +
        (closedBall Complex.I (1 / 4)).indicator 1 (blockCoreCoordinate x B w) / B.width x ^ 2)
      ≤ ∑ _B : ConsecutiveMarkBlock n, 5 * Real.pi := Finset.sum_le_sum fun B _ ↦ (hblock B).2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end JainFirst.Unconditional.Extraction.EnergyArea
