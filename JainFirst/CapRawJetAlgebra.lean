module

public import JainFirst.DiscSobolev
public import TauCeti.Analysis.RCLike.OperatorNorm
import all JainFirst.DiscSobolev
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Pointwise comparison of the three cylindrical raw slots with the filled graph. -/

public noncomputable section

open Complex ComplexConjugate ContinuousLinearMap
open scoped ContDiff

namespace JainFirst.CornerCap

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A real-linear planar derivative from its two Cartesian values. -/
def planarDerivativeL : (V × V) →L[ℝ] ℂ →L[ℝ] V :=
  ((smulRightL ℝ ℂ V reCLM).comp (fst ℝ V V)) +
    ((smulRightL ℝ ℂ V imCLM).comp (snd ℝ V V))

theorem planarDerivativeL_apply (u : V × V) (z : ℂ) :
    planarDerivativeL u z = z.re • u.1 + z.im • u.2 := by
  simp [planarDerivativeL]

@[simp]
theorem planarDerivativeL_one (u : V × V) : planarDerivativeL u 1 = u.1 := by
  simp [planarDerivativeL_apply]

@[simp]
theorem planarDerivativeL_I (u : V × V) : planarDerivativeL u I = u.2 := by
  simp [planarDerivativeL_apply]

private theorem one_add_I_decomposition (z : ℂ) : z.re • (1 : ℂ) + z.im • I = z := by
  apply Complex.ext <;> simp [Complex.real_smul]

private theorem planarDerivativeL_recover (D : ℂ →L[ℝ] V) :
    planarDerivativeL (D 1, D I) = D := by
  ext z
  rw [planarDerivativeL_apply, ← map_smul, ← map_smul, ← map_add, one_add_I_decomposition]

private theorem norm_planarDerivativeL (u : V × V) :
    ‖planarDerivativeL u‖ ≤ ‖u.1‖ + ‖u.2‖ := by
  unfold planarDerivativeL
  apply (norm_add_le _ _).trans
  change ‖reCLM.smulRight u.1‖ + ‖imCLM.smulRight u.2‖ ≤ _
  rw [norm_smulRight_apply, norm_smulRight_apply]
  have hr : ‖(reCLM : ℂ →L[ℝ] ℝ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    simpa only [reCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm
  have hi : ‖(imCLM : ℂ →L[ℝ] ℝ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    simpa only [imCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_im_le_norm
  have h₁ := mul_le_mul_of_nonneg_right hr (norm_nonneg u.1)
  have h₂ := mul_le_mul_of_nonneg_right hi (norm_nonneg u.2)
  simpa only [one_mul] using add_le_add h₁ h₂

private abbrev planeMulL (b : ℂ) : ℂ →L[ℝ] ℂ := b • ContinuousLinearMap.id ℝ ℂ

private theorem planeMulL_apply (b z : ℂ) : planeMulL b z = b * z := by simp [planeMulL, smul_eq_mul]

private theorem planeMulL_norm (b : ℂ) : ‖planeMulL b‖ = ‖b‖ := by simp [planeMulL, norm_smul]

private abbrev rawValueL := fst ℝ V (V × V)
private abbrev rawLengthL := (fst ℝ V V).comp (snd ℝ V (V × V))
private abbrev rawWidthL := (snd ℝ V V).comp (snd ℝ V (V × V))

private def correctedRawL (b k : ℂ) : (V × V × V) →L[ℝ] V × V :=
  ((rawLengthL (V := V)) - (k * b) • (rawValueL (V := V))).prod
    ((rawWidthL (V := V)) - (k * (I * b)) • (rawValueL (V := V)))

/-- Recover the ordinary value and Cartesian derivative from the exact normalized raw jet.
Here `m` is the scalar multiplying the original value and `k` is the logarithmic
derivative of the holomorphic factor. -/
def readCappedJetL (b m k : ℂ) : (V × V × V) →L[ℝ] V × (ℂ →L[ℝ] V) :=
  (m⁻¹ • (rawValueL (V := V))).prod
    (m⁻¹ • ((compL ℝ ℂ ℂ V).flip (planeMulL b⁻¹)).comp
      ((planarDerivativeL (V := V)).comp (correctedRawL b k)))

theorem readCappedJetL_apply (b m k : ℂ) (u : V × V × V) :
    readCappedJetL b m k u =
      (m⁻¹ • u.1, m⁻¹ • (planarDerivativeL (u.2.1 - (k * b) • u.1,
        u.2.2 - (k * (I * b)) • u.1)).comp (b⁻¹ • ContinuousLinearMap.id ℝ ℂ)) := by
  simp [readCappedJetL, correctedRawL, rawValueL, rawLengthL, rawWidthL]

private theorem cappedDerivative_apply_length {b : ℂ} (hb : b ≠ 0)
    (m k : ℂ) (u : V × V × V) :
    (readCappedJetL b m k u).2 b = m⁻¹ • (u.2.1 - (k * b) • u.1) := by
  rw [readCappedJetL_apply]
  simp only [smul_apply, comp_apply, id_apply, smul_eq_mul, inv_mul_cancel₀ hb, planarDerivativeL_one]

private theorem cappedDerivative_apply_width {b : ℂ} (hb : b ≠ 0)
    (m k : ℂ) (u : V × V × V) :
    (readCappedJetL b m k u).2 (I * b) = m⁻¹ • (u.2.2 - (k * (I * b)) • u.1) := by
  rw [readCappedJetL_apply]
  simp only [smul_apply, comp_apply, id_apply, smul_eq_mul, mul_left_comm b⁻¹ I,
    inv_mul_cancel₀ hb, mul_one, planarDerivativeL_I]

/-- Apply the gauge to the unweighted value and derivative and read the three
cylindrical raw slots. -/
def writeCappedJet (b m k : ℂ) (v : V × (ℂ →L[ℝ] V)) : V × V × V :=
  (m • v.1, m • (v.2 b + (k * b) • v.1),
    m • (v.2 (I * b) + (k * (I * b)) • v.1))

private theorem complex_smul_cancel_term {m : ℂ} (hm : m ≠ 0) (k : ℂ) (x v : V) :
    m⁻¹ • (m • (x + k • v) - k • (m • v)) = x := by
  rw [smul_add, smul_smul, smul_smul, mul_comm k m, add_sub_cancel_right,
    smul_smul, inv_mul_cancel₀ hm, one_smul]

/-- Exact coordinate comparison at an unpunctured point, with the original two
directional derivative slots recovered from the ordinary derivative. -/
theorem writeCappedJet_readCappedJetL {b m : ℂ} (hb : b ≠ 0) (hm : m ≠ 0)
    (k : ℂ) (u : V × V × V) :
    writeCappedJet b m k (readCappedJetL b m k u) = u := by
  have hValue : (readCappedJetL b m k u).1 = m⁻¹ • u.1 := by rw [readCappedJetL_apply]
  have h (c : ℂ) (x : V) :
      m • (m⁻¹ • (x - c • u.1) + c • (m⁻¹ • u.1)) = x := by
    rw [← smul_comm m⁻¹ c, ← smul_add, sub_add_cancel, smul_smul, mul_inv_cancel₀ hm, one_smul]
  rcases u with ⟨u₀, u₁, u₂⟩
  simp only [writeCappedJet, hValue, cappedDerivative_apply_length hb, cappedDerivative_apply_width hb]
  rw [smul_smul, mul_inv_cancel₀ hm, one_smul, h, h]

/-- The pointwise source comparison is injective even though its inverse at the
puncture requires the Sobolev Hardy estimate. -/
theorem injective_readCappedJetL {b m : ℂ} (hb : b ≠ 0) (hm : m ≠ 0) (k : ℂ) :
    Function.Injective (readCappedJetL (V := V) b m k) :=
  (show Function.LeftInverse (writeCappedJet b m k) (readCappedJetL b m k) from
    writeCappedJet_readCappedJetL hb hm k).injective

/-- Conversion really recovers the given ordinary derivative and value from the raw slots. -/
theorem readCappedJetL_writeCappedJet {b m : ℂ} (hb : b ≠ 0) (hm : m ≠ 0)
    (k : ℂ) (v : V × (ℂ →L[ℝ] V)) : readCappedJetL b m k (writeCappedJet b m k v) = v := by
  have hValue : (readCappedJetL b m k (writeCappedJet b m k v)).1 = v.1 := by
    rw [readCappedJetL_apply]
    simp only [writeCappedJet, smul_smul, inv_mul_cancel₀ hm, one_smul]
  apply Prod.ext hValue
  have hD : ((readCappedJetL b m k (writeCappedJet b m k v)).2).comp (planeMulL b) =
      v.2.comp (planeMulL b) := by
    let L := ((readCappedJetL b m k (writeCappedJet b m k v)).2).comp (planeMulL b)
    let M := v.2.comp (planeMulL b)
    have h₁ : L 1 = M 1 := by
      simp only [L, M, comp_apply, planeMulL_apply, mul_one, cappedDerivative_apply_length hb,
        writeCappedJet, complex_smul_cancel_term hm]
    have h₂ : L I = M I := by
      simp only [L, M, comp_apply, planeMulL_apply, mul_comm b I, cappedDerivative_apply_width hb,
        writeCappedJet, complex_smul_cancel_term hm]
    change L = M
    rw [← planarDerivativeL_recover L, ← planarDerivativeL_recover M, h₁, h₂]
  ext z
  have h := DFunLike.congr_fun hD (b⁻¹ * z)
  simpa only [comp_apply, planeMulL_apply, ← mul_assoc, mul_inv_cancel₀ hb, one_mul] using h

private theorem norm_correctedRawL (b k : ℂ) (u : V × V × V) :
    ‖(correctedRawL b k u).1‖ + ‖(correctedRawL b k u).2‖ ≤
      (2 * (1 + ‖k * b‖)) * ‖u‖ := by
  have h₀ : ‖u.1‖ ≤ ‖u‖ := le_max_left _ _
  have h₁ : ‖u.2.1‖ ≤ ‖u‖ := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : ‖u.2.2‖ ≤ ‖u‖ := (le_max_right _ _).trans (le_max_right _ _)
  have hK : ‖k * (I * b)‖ = ‖k * b‖ := by simp
  have hA : ‖u.2.1 - (k * b) • u.1‖ ≤ ‖u‖ + ‖k * b‖ * ‖u‖ := by
    exact (norm_sub_le _ _).trans (by rw [norm_smul]; gcongr)
  have hB : ‖u.2.2 - (k * (I * b)) • u.1‖ ≤ ‖u‖ + ‖k * b‖ * ‖u‖ := by
    exact (norm_sub_le _ _).trans (by rw [norm_smul, hK]; gcongr)
  change ‖u.2.1 - (k * b) • u.1‖ + ‖u.2.2 - (k * (I * b)) • u.1‖ ≤ _
  exact (add_le_add hA hB).trans_eq (by ring)

/-- The pointwise map to the ordinary graph loses no bound near a puncture if the
product `m*b` and the logarithmic derivative in the cylinder direction are controlled. -/
theorem norm_readCappedJetL_apply_le (b m k : ℂ) (u : V × V × V) :
    ‖readCappedJetL b m k u‖ ≤
      max ‖m⁻¹‖ (‖m * b‖⁻¹ * (2 * (1 + ‖k * b‖))) * ‖u‖ := by
  rw [readCappedJetL_apply, Prod.norm_def]
  apply max_le
  · rw [norm_smul]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _)
      ((norm_nonneg _).trans (le_max_left _ _))
  · rw [norm_smul]
    have h : ‖(planarDerivativeL (u.2.1 - (k * b) • u.1, u.2.2 - (k * (I * b)) • u.1)).comp
        (planeMulL b⁻¹)‖ ≤ (2 * (1 + ‖k * b‖)) * ‖u‖ * ‖b⁻¹‖ := by
      refine (opNorm_comp_le _ _).trans ?_
      rw [planeMulL_norm]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (norm_planarDerivativeL (correctedRawL b k u)).trans (norm_correctedRawL b k u)
    calc
      _ ≤ ‖m⁻¹‖ * ((2 * (1 + ‖k * b‖)) * ‖u‖ * ‖b⁻¹‖) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = (‖m * b‖⁻¹ * (2 * (1 + ‖k * b‖))) * ‖u‖ := by
        rw [norm_mul m b, mul_inv_rev, norm_inv, norm_inv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end JainFirst.CornerCap
