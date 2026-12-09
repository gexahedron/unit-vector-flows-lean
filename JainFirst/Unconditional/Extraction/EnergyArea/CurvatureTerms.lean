module

public import JainFirst.Unconditional.Extraction.EnergyArea.FormCurvature
public import JainFirst.Unconditional.Extraction.EnergyArea.AnnulusIntegrals
public import JainFirst.Floer.ConsecutiveBlockSeedSelector
import all JainFirst.Floer.ConsecutiveBlockSeedSelector
import all JainFirst.Floer.ConsecutiveBlockCoreMasks

/-!
# Neck and seed terms of the block data, estimated through the half-plane coordinate

Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, §8g after (8.12): the curvature is
bounded by the derivatives of the interpolating cutoffs times the `C¹` sizes of the Hamiltonians.
Here the cutoffs, transverse times and core coordinates of the block data are pulled back from
the half-plane coordinate `w = W(z)` (`dW = A`), so every exterior derivative picks up the factor
`‖A‖²` (`neckTerm_alt_le_of_comp`, `seedTerm_alt_le_of_comp`); the factor `‖A‖² ≤ |det A|` is the
Jacobian of the change of variables back to the half-plane.

* `seedWeight_hasFDerivAt`: the seed weight `F · s · E · b(ζ_B)` of a block has gradient at most
  `s · seedSlope n / width` in `w`, and vanishes near every point outside the closed core disc;
  on the core disc the height `Im w ≥ (3/4) width` controls every mask gradient.
* `blockSeedSelector_mem_Icc`: the seed selectors are bounded by `2ⁿ`, uniformly in the marks.
-/

public noncomputable section

open Complex Filter Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open JainFirst.NativeInterface.V2

private theorem abs_apply_comp_le (L : ℂ →L[ℝ] ℝ) (A : ℂ →L[ℝ] ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    |L (A u)| ≤ ‖L‖ * ‖A‖ := by
  rw [← Real.norm_eq_abs]
  calc ‖L (A u)‖ ≤ ‖L‖ * ‖A u‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (‖A‖ * ‖u‖) := by gcongr; exact A.le_opNorm u
    _ = ‖L‖ * ‖A‖ := by rw [hu, mul_one]

/-- **Neck terms in the half-plane coordinate.** For `β = βw ∘ W` and `τ = τw ∘ W`, the exterior
derivative of `β · H(τ, ·) dτ` is at most `2 |H(τ)| ‖dβw‖ ‖dτw‖ ‖A‖²`. -/
theorem neckTerm_alt_le_of_comp {W : ℂ → ℂ} {A : ℂ →L[ℝ] ℂ} {z : ℂ} (hW : HasFDerivAt W A z)
    {βw : ℂ → ℝ} {β' : ℂ →L[ℝ] ℝ} (hβ : HasFDerivAt βw β' (W z))
    {τw : ℂ → ℝ} {t' : ℂ →L[ℝ] ℝ} (hτw : HasFDerivAt τw t' (W z))
    {τ : ℂ → ℝ} (hτe : τ = fun z' ↦ τw (W z')) (hτ : ContDiffAt ℝ 2 τ z)
    {h : ℝ → ℝ} (hh : DifferentiableAt ℝ h (τ z)) :
    ∃ T, HasFDerivAt (fun z' ↦ βw (W z') • (h (τ z') • fderiv ℝ τ z')) T z ∧
      |alt T| ≤ 2 * |h (τ z)| * ‖β'‖ * ‖t'‖ * ‖A‖ ^ 2 := by
  obtain ⟨T, hT, halt⟩ := neckTerm_hasFDerivAt (β := fun z' ↦ βw (W z')) (hβ.comp z hW) hτ hh
  refine ⟨T, hT, ?_⟩
  have hdτ : fderiv ℝ τ z = t'.comp A := by
    rw [hτe]; exact (hτw.comp z hW).fderiv
  rw [halt, hdτ]
  simp only [ContinuousLinearMap.comp_apply]
  have e1 : ‖(1 : ℂ)‖ = 1 := by simp
  have eI : ‖Complex.I‖ = 1 := by simp
  have a1 := abs_apply_comp_le β' A e1
  have a2 := abs_apply_comp_le β' A eI
  have b1 := abs_apply_comp_le t' A e1
  have b2 := abs_apply_comp_le t' A eI
  rw [abs_mul]
  calc |h (τ z)| * |β' (A 1) * t' (A Complex.I) - β' (A Complex.I) * t' (A 1)|
      ≤ |h (τ z)| * (|β' (A 1)| * |t' (A Complex.I)| + |β' (A Complex.I)| * |t' (A 1)|) := by
        gcongr
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
    _ ≤ |h (τ z)| * ((‖β'‖ * ‖A‖) * (‖t'‖ * ‖A‖) + (‖β'‖ * ‖A‖) * (‖t'‖ * ‖A‖)) := by
        gcongr
    _ = 2 * |h (τ z)| * ‖β'‖ * ‖t'‖ * ‖A‖ ^ 2 := by ring

/-- The core coordinate `(W z − c)/width` of a block, in the disc coordinate. -/
theorem coreCoordinate_hasFDerivAt {W : ℂ → ℂ} {A : ℂ →L[ℝ] ℂ} {z : ℂ} (hW : HasFDerivAt W A z)
    (c : ℂ) (Wb : ℝ) (hWb : 0 ≤ Wb) :
    ∃ A' : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z' ↦ (W z' - c) / (Wb : ℂ)) A' z ∧ ‖A'‖ ≤ ‖A‖ / Wb := by
  have h := (hW.sub_const c).mul_const ((Wb : ℂ)⁻¹)
  refine ⟨_, by simpa only [div_eq_mul_inv] using h, ?_⟩
  refine (norm_smul_le ((Wb : ℂ)⁻¹) A).trans ?_
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hWb, inv_mul_eq_div]

/-- **Seed terms in the half-plane coordinate.** For the core coordinate `ζ = (W − c)/width`, the
exterior derivative of `φ · ζ^*η` is at most
`2 ‖dφ‖ ‖η(ζ)‖ ‖A‖/width + 2 |φ| ‖dη(ζ)‖ (‖A‖/width)²`. -/
theorem seedTerm_alt_le_of_comp {W : ℂ → ℂ} {A : ℂ →L[ℝ] ℂ} {z : ℂ} (hW : HasFDerivAt W A z)
    (hW2 : ContDiffAt ℝ 2 W z) (c : ℂ) (Wb : ℝ) (hWb : 0 ≤ Wb)
    {ζ : ℂ → ℂ} (hζe : ζ = fun z' ↦ (W z' - c) / (Wb : ℂ))
    {φ : ℂ → ℝ} {φ' : ℂ →L[ℝ] ℝ} (hφ : HasFDerivAt φ φ' z)
    {η : ℂ → ℂ →L[ℝ] ℝ} (hη : DifferentiableAt ℝ η (ζ z)) :
    ∃ T, HasFDerivAt (fun z' ↦ φ z' • (η (ζ z')).comp (fderiv ℝ ζ z')) T z ∧
      |alt T| ≤ 2 * ‖φ'‖ * ‖η (ζ z)‖ * (‖A‖ / Wb) +
        2 * |φ z| * ‖fderiv ℝ η (ζ z)‖ * (‖A‖ / Wb) ^ 2 := by
  have hζ2 : ContDiffAt ℝ 2 ζ z := by
    rw [hζe]; exact (hW2.sub contDiffAt_const).div_const _
  obtain ⟨T, hT, hb⟩ := seedTerm_hasFDerivAt hφ hζ2 hη
  refine ⟨T, hT, hb.trans ?_⟩
  obtain ⟨A', hA', hA'b⟩ := coreCoordinate_hasFDerivAt hW c Wb hWb
  have hd : fderiv ℝ ζ z = A' := by rw [hζe]; exact hA'.fderiv
  rw [hd]
  have h1 : 0 ≤ ‖A'‖ := norm_nonneg _
  gcongr

/-! ### Seed selectors and seed weights -/

variable {n : ℕ}

theorem blockGapWeight_mem_Icc (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (j : ℕ) :
    blockGapWeight x B j ∈ Icc (0 : ℝ) 1 := by
  have he : blockGapWeight x B j = (blockMarkAt x j - blockMarkAt x (j - 1)) ^ 2 /
      (B.width x ^ 2 + (blockMarkAt x j - blockMarkAt x (j - 1)) ^ 2) := by
    unfold blockGapWeight; rfl
  rw [he]
  set g := blockMarkAt x j - blockMarkAt x (j - 1)
  refine ⟨by positivity, ?_⟩
  rcases (add_nonneg (sq_nonneg (B.width x)) (sq_nonneg g)).lt_or_eq with h | h
  · rw [div_le_one h]; nlinarith [sq_nonneg (B.width x)]
  · rw [← h, div_zero]; exact zero_le_one

/-- **Seed selectors are bounded uniformly in the marks.** -/
theorem blockSeedSelector_mem_Icc (r : ℕ) (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) :
    blockSeedSelector r x B ∈ Icc (0 : ℝ) (2 ^ n) := by
  unfold blockSeedSelector
  have hprod (t : Finset ℕ) : (∏ j ∈ t, blockGapWeight x B j) ∈ Icc (0 : ℝ) 1 :=
    ⟨Finset.prod_nonneg fun j _ ↦ (blockGapWeight_mem_Icc x B j).1,
      Finset.prod_le_one₀ (fun j _ ↦ (blockGapWeight_mem_Icc x B j).1)
        fun j _ ↦ (blockGapWeight_mem_Icc x B j).2⟩
  refine ⟨Finset.sum_nonneg fun t _ ↦ (hprod t).1, ?_⟩
  calc ∑ t ∈ (blockGapIndices B).powersetCard (r - 1), ∏ j ∈ t, blockGapWeight x B j
      ≤ ∑ _t ∈ (blockGapIndices B).powersetCard (r - 1), (1 : ℝ) :=
        Finset.sum_le_sum fun t _ ↦ (hprod t).2
    _ = ((blockGapIndices B).card.choose (r - 1) : ℝ) := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]
    _ ≤ 2 ^ (blockGapIndices B).card := by
        exact_mod_cast Nat.choose_le_two_pow _ _
    _ ≤ 2 ^ n := by
        have : (blockGapIndices B).card ≤ n := by
          rw [blockGapIndices_card]; have := B.last.isLt; omega
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) this

/-- One slope constant for the seed weights of arity `n`. -/
def seedSlope (n : ℕ) : ℝ :=
  4 * (Fintype.card (ConsecutiveMarkBlock n) + 1) * maskSlope + bumpSlope

theorem seedSlope_nonneg (n : ℕ) : 0 ≤ seedSlope n := by
  unfold seedSlope
  have := maskSlope_nonneg
  have := bumpSlope_nonneg
  positivity

/-- The indicator of the closed core disc of a block, in the half-plane coordinate. -/
@[expose] def coreIndicator (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) : ℝ :=
  (closedBall Complex.I (1 / 4)).indicator 1 (blockCoreCoordinate x B w)

theorem coreIndicator_nonneg (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) :
    0 ≤ coreIndicator x B w := indicator_nonneg (fun _ _ ↦ zero_le_one) _

theorem coreIndicator_le_one (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) :
    coreIndicator x B w ≤ 1 := by
  unfold coreIndicator
  by_cases h : blockCoreCoordinate x B w ∈ closedBall Complex.I (1 / 4)
  · rw [indicator_of_mem h, Pi.one_apply]
  · rw [indicator_of_notMem h]; exact zero_le_one

/-- On the closed core disc of a block the width is positive and the height is at least
`3/4` of it. -/
theorem height_of_coreIndicator {x : Fin n → ℝ} (hx : Monotone x) {B : ConsecutiveMarkBlock n}
    {w : ℂ} (h : blockCoreCoordinate x B w ∈ closedBall Complex.I (1 / 4)) :
    0 < B.width x ∧ 3 / 4 * B.width x ≤ w.im := by
  have hW : B.width x ≠ 0 := by
    intro h0
    rw [mem_closedBall, dist_eq_norm, blockCoreCoordinate_eq, h0, ofReal_zero, div_zero,
      zero_sub, norm_neg, norm_I] at h
    norm_num at h
  have hpos : 0 < B.width x := lt_of_le_of_ne (B.width_nonneg hx) (Ne.symm hW)
  have hζ := (Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.mp h)
  rw [blockCoreCoordinate_eq, sub_im, I_im, Complex.div_ofReal_im, sub_im, ofReal_im,
    sub_zero] at hζ
  have habs := abs_le.mp hζ
  refine ⟨hpos, ?_⟩
  have : 3 / 4 ≤ w.im / B.width x := by linarith [habs.1]
  rwa [le_div_iff₀ hpos] at this

/-- The radius about a real mark dominates the height. -/
theorem im_le_norm_sub_real (w : ℂ) (c : ℝ) : w.im ≤ ‖w - c‖ := by
  have := Complex.abs_im_le_norm (w - c)
  rw [sub_im, ofReal_im, sub_zero] at this
  exact (le_abs_self _).trans this

/-- At height `≥ (3/4) W`, every block mask gradient is at most `4 maskSlope / W`. -/
theorem maskGradient_le_of_height (x : Fin n → ℝ) (C : ConsecutiveMarkBlock n) {w : ℂ} {W : ℝ}
    (hW : 0 < W) (hIm : 3 / 4 * W ≤ w.im) :
    maskSlope * blockAnnuli x C w / ‖w - x C.first‖ ≤ 4 * maskSlope / W := by
  have hR : 3 / 4 * W ≤ ‖w - x C.first‖ := hIm.trans (im_le_norm_sub_real w _)
  have hRpos : 0 < ‖w - x C.first‖ := lt_of_lt_of_le (by positivity) hR
  rw [div_le_div_iff₀ hRpos hW]
  have hA := blockAnnuli_le_three x C w
  have hA0 := blockAnnuli_nonneg x C w
  have hM := maskSlope_nonneg
  nlinarith [mul_nonneg (mul_nonneg hM hW.le) (sub_nonneg.mpr hA),
    mul_nonneg hM (sub_nonneg.mpr hR)]

theorem seedWeight_abs_le (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) {s : ℝ} (hs : 0 ≤ s)
    (w : ℂ) :
    |blockFreeWeight x w * (s * blockExteriorWeight x B w * blockCoreBump (blockCoreCoordinate x B w))|
      ≤ s * coreIndicator x B w := by
  have hF := blockFreeWeight_mem_Icc x w
  have hE := blockExteriorWeight_mem_Icc x B w
  have hb := blockCoreBump_mem_Icc (blockCoreCoordinate x B w)
  have hbi := blockCoreBump_le_indicator (blockCoreCoordinate x B w)
  rw [abs_of_nonneg (mul_nonneg hF.1 (mul_nonneg (mul_nonneg hs hE.1) hb.1))]
  unfold coreIndicator
  set b := blockCoreBump (blockCoreCoordinate x B w)
  have h1 : s * blockExteriorWeight x B w * b ≤ s * b :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hE.2 hs).trans (by rw [mul_one])) hb.1
  have h2 : blockFreeWeight x w * (s * blockExteriorWeight x B w * b) ≤
      s * blockExteriorWeight x B w * b :=
    mul_le_of_le_one_left (mul_nonneg (mul_nonneg hs hE.1) hb.1) hF.2
  exact h2.trans (h1.trans (mul_le_mul_of_nonneg_left hbi hs))

theorem blockCoreCoordinate_hasFDerivAt (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) :
    HasFDerivAt (blockCoreCoordinate x B)
      ((B.width x : ℂ)⁻¹ • ContinuousLinearMap.id ℝ ℂ) w := by
  have he : blockCoreCoordinate x B = fun v ↦ (v - x B.first) * (B.width x : ℂ)⁻¹ :=
    funext fun v ↦ by rw [blockCoreCoordinate_eq, div_eq_mul_inv]
  rw [he]
  exact ((hasFDerivAt_id w).sub_const _).mul_const _

/-- **Seed weights.** The weight `F · (s · E · b(ζ_B))` of a seed term has gradient at most
`s · seedSlope n · 1[core disc] / width` in the half-plane coordinate. -/
theorem seedWeight_hasFDerivAt {x : Fin n → ℝ} (hx : StrictMono x) (B : ConsecutiveMarkBlock n)
    {s : ℝ} (hs : 0 ≤ s) {w : ℂ} (hw : ∀ i, w ≠ (x i : ℂ)) :
    ∃ φ' : ℂ →L[ℝ] ℝ, HasFDerivAt (fun v ↦ blockFreeWeight x v *
        (s * blockExteriorWeight x B v * blockCoreBump (blockCoreCoordinate x B v))) φ' w ∧
      ‖φ'‖ ≤ s * seedSlope n * coreIndicator x B w / B.width x := by
  by_cases hin : blockCoreCoordinate x B w ∈ closedBall Complex.I (1 / 4)
  · obtain ⟨hWpos, hIm⟩ := height_of_coreIndicator hx.monotone hin
    obtain ⟨F', hF, hFb⟩ := blockFreeWeight_hasFDerivAt hx hw
    obtain ⟨E', hE, hEb⟩ := blockExteriorWeight_hasFDerivAt hx B w
    obtain ⟨b', hb, hbb⟩ := blockCoreBump_hasFDerivAt (blockCoreCoordinate x B w)
    have hζ := blockCoreCoordinate_hasFDerivAt x B w
    have hprod := hF.mul ((hE.const_mul s).mul (hb.comp w hζ))
    refine ⟨_, hprod, ?_⟩
    have hFw := blockFreeWeight_mem_Icc x w
    have hEw := blockExteriorWeight_mem_Icc x B w
    have hbw := blockCoreBump_mem_Icc (blockCoreCoordinate x B w)
    have hci : coreIndicator x B w = 1 := by
      unfold coreIndicator; rw [indicator_of_mem hin, Pi.one_apply]
    rw [hci, mul_one]
    -- the three gradients
    have hFb' : ‖F'‖ ≤ Fintype.card (ConsecutiveMarkBlock n) * (4 * maskSlope / B.width x) := by
      refine hFb.trans ?_
      calc ∑ C : ConsecutiveMarkBlock n, maskSlope * blockAnnuli x C w / ‖w - x C.first‖
          ≤ ∑ _C : ConsecutiveMarkBlock n, 4 * maskSlope / B.width x :=
            Finset.sum_le_sum fun C _ ↦ maskGradient_le_of_height x C hWpos hIm
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hEb' : ‖E'‖ ≤ 4 * maskSlope / B.width x :=
      hEb.trans (maskGradient_le_of_height x B hWpos hIm)
    have hbb' : ‖b'‖ ≤ bumpSlope := by
      refine hbb.trans ?_
      rw [indicator_of_mem hin, Pi.one_apply, mul_one]
    have hζn : ‖(B.width x : ℂ)⁻¹ • ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / B.width x := by
      refine (norm_smul_le ((B.width x : ℂ)⁻¹) (ContinuousLinearMap.id ℝ ℂ)).trans ?_
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hWpos, one_div]
      exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
    have hnF : ‖blockFreeWeight x w‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hFw.1]; exact hFw.2
    have hnG : ‖s * blockExteriorWeight x B w * blockCoreBump (blockCoreCoordinate x B w)‖ ≤ s := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hs hEw.1) hbw.1)]
      have h1 : s * blockExteriorWeight x B w ≤ s :=
        (mul_le_mul_of_nonneg_left hEw.2 hs).trans (by rw [mul_one])
      exact (mul_le_of_le_one_right (mul_nonneg hs hEw.1) hbw.2).trans h1
    have hnSE : ‖s * blockExteriorWeight x B w‖ ≤ s := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs hEw.1)]
      calc s * blockExteriorWeight x B w ≤ s * 1 := by gcongr; exact hEw.2
        _ = s := mul_one s
    have hnb : ‖blockCoreBump (blockCoreCoordinate x B w)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hbw.1]; exact hbw.2
    have hG' : ‖(s * blockExteriorWeight x B w) • (b'.comp ((B.width x : ℂ)⁻¹ •
        ContinuousLinearMap.id ℝ ℂ)) + blockCoreBump (blockCoreCoordinate x B w) • (s • E')‖ ≤
        s * (bumpSlope / B.width x) + s * (4 * maskSlope / B.width x) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        refine mul_le_mul hnSE ?_ (norm_nonneg _) hs
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc ‖b'‖ * ‖(B.width x : ℂ)⁻¹ • ContinuousLinearMap.id ℝ ℂ‖ ≤ bumpSlope * (1 / B.width x) :=
              mul_le_mul hbb' hζn (norm_nonneg _) bumpSlope_nonneg
          _ = bumpSlope / B.width x := by ring
      · rw [norm_smul, norm_smul, Real.norm_eq_abs s, abs_of_nonneg hs]
        calc ‖blockCoreBump (blockCoreCoordinate x B w)‖ * (s * ‖E'‖) ≤ 1 * (s * (4 * maskSlope /
              B.width x)) := by gcongr
          _ = s * (4 * maskSlope / B.width x) := one_mul _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have hM := maskSlope_nonneg
    have hB := bumpSlope_nonneg
    have hcard : (0 : ℝ) ≤ Fintype.card (ConsecutiveMarkBlock n) := Nat.cast_nonneg _
    calc ‖blockFreeWeight x w‖ * ‖(s * blockExteriorWeight x B w) • (b'.comp ((B.width x : ℂ)⁻¹ •
          ContinuousLinearMap.id ℝ ℂ)) + blockCoreBump (blockCoreCoordinate x B w) • (s • E')‖ +
          ‖s * blockExteriorWeight x B w * blockCoreBump (blockCoreCoordinate x B w)‖ * ‖F'‖
        ≤ 1 * (s * (bumpSlope / B.width x) + s * (4 * maskSlope / B.width x)) +
          s * (Fintype.card (ConsecutiveMarkBlock n) * (4 * maskSlope / B.width x)) := by
          gcongr
      _ = s * seedSlope n / B.width x := by
          unfold seedSlope
          field_simp
          ring
  · have hcont : Continuous fun v ↦ ‖blockCoreCoordinate x B v - Complex.I‖ := by
      have he : blockCoreCoordinate x B = fun v ↦ (v - x B.first) / (B.width x : ℂ) :=
        funext (blockCoreCoordinate_eq x B)
      rw [he]
      exact (((continuous_id.sub continuous_const).div_const _).sub continuous_const).norm
    have hgt : 1 / 4 < ‖blockCoreCoordinate x B w - Complex.I‖ := by
      by_contra h
      exact hin (by rw [mem_closedBall, dist_eq_norm]; exact le_of_not_gt h)
    have hev : (fun v ↦ blockFreeWeight x v *
        (s * blockExteriorWeight x B v * blockCoreBump (blockCoreCoordinate x B v))) =ᶠ[𝓝 w]
        fun _ ↦ 0 := by
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hgt)] with v hv
      have hb0 : blockCoreBump (blockCoreCoordinate x B v) = 0 := by
        by_contra h
        exact absurd (blockCoreBump_support h) (not_lt.mpr hv.le)
      rw [hb0, mul_zero, mul_zero]
    refine ⟨0, (hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq hev, ?_⟩
    unfold coreIndicator
    rw [indicator_of_notMem hin, norm_zero, mul_zero, zero_div]

end JainFirst.Unconditional.Extraction.EnergyArea
