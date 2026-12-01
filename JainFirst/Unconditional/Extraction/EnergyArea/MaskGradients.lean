module

public import JainFirst.Floer.ConsecutiveBlockCoreMasks
public import JainFirst.Floer.Cards.ClassInvariant3Log
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.OperatorNorm
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import all JainFirst.Floer.ConsecutiveBlockCoreMasks
import all JainFirst.Floer.Cards.ClassInvariant3Log

/-!
# Gradients of the block cutoffs in the half-plane coordinate

Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, §8g and §9i (Lemma 9.5): the curvature of
a consistent perturbation datum is supported where the datum interpolates between strip data, and
its integral is bounded independently of the domain. For the block data of the selected geometry
this rests on the following scale-invariant gradient bounds in the half-plane coordinate `w`
(marks `x_i` on the real line), with one constant `maskSlope` for **all** marks and blocks:

* the mask of a block `B` (centred at `c = x_{first B}`, radius `r = |w − c|`) is a product of three
  radial cutoffs, each of which varies only on an annulus of fixed modulus (`r ∈ [3/2, 15/8]·width`
  and `r ∈ [4/9, 1/2]·gap`), with gradient at most `maskSlope / r` there
  (`blockMask_hasFDerivAt`); the annuli are recorded by `blockAnnuli`;
* the same holds for the exterior weight and, summed over the blocks, for the free weight;
* the core bump has gradient at most `bumpSlope` in its own coordinate, supported in the closed
  disc `|ζ − i| ≤ 1/4` (`blockCoreBump_hasFDerivAt`);
* the transverse time `τ = Im stripLog (w − c)` has gradient at most `1/(π r)` (`neckTimeW_hasFDerivAt`).
-/

public noncomputable section

open Complex Filter Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open JainFirst.NativeInterface.V2 JainFirst.Floer

/-! ### One-dimensional cutoffs -/

/-- The smooth decreasing cutoff `1 − smoothTransition ((t − a)/(b − a))`: equal to `1` for
`t ≤ a` and to `0` for `t ≥ b` (the cutoff of the block masks). -/
@[expose] def radialCut (a b t : ℝ) : ℝ := 1 - Real.smoothTransition ((t - a) / (b - a))

theorem radialCut_contDiff (a b : ℝ) : ContDiff ℝ 1 (radialCut a b) :=
  contDiff_const.sub ((Real.smoothTransition.contDiff (n := 1)).comp
    ((contDiff_id.sub contDiff_const).div_const _))

theorem radialCut_nonneg (a b t : ℝ) : 0 ≤ radialCut a b t :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem radialCut_le_one (a b t : ℝ) : radialCut a b t ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

theorem radialCut_mem_Icc (a b t : ℝ) : radialCut a b t ∈ Icc (0 : ℝ) 1 :=
  ⟨radialCut_nonneg a b t, radialCut_le_one a b t⟩

theorem radialCut_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : radialCut a b t = 1 := by
  unfold radialCut
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le), sub_zero]

theorem radialCut_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : radialCut a b t = 0 := by
  unfold radialCut
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)),
    sub_self]

theorem exists_deriv_radialCut_bound {a b : ℝ} (hab : a < b) :
    ∃ M, 0 ≤ M ∧ ∀ t, |deriv (radialCut a b) t| ≤ M * (Icc a b).indicator 1 t := by
  have hd : Continuous (deriv (radialCut a b)) := (radialCut_contDiff a b).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc a b
  · rw [indicator_of_mem ht, Pi.one_apply, mul_one, ← Real.norm_eq_abs]
    exact (hM t ht).trans (le_max_left _ _)
  · rw [indicator_of_notMem ht, mul_zero]
    have h0 : deriv (radialCut a b) t = 0 := by
      rcases not_and_or.mp ht with h | h
      · have hev : radialCut a b =ᶠ[𝓝 t] fun _ ↦ 1 :=
          (eventually_lt_nhds (lt_of_not_ge h)).mono fun s hs ↦ radialCut_of_le hab hs.le
        rw [hev.deriv_eq, deriv_const]
      · have hev : radialCut a b =ᶠ[𝓝 t] fun _ ↦ 0 :=
          (eventually_gt_nhds (lt_of_not_ge h)).mono fun s hs ↦ radialCut_of_ge hab hs.le
        rw [hev.deriv_eq, deriv_const]
    rw [h0, abs_zero]

/-- A slope constant for `radialCut a b`. -/
def cutOffSlope (a b : ℝ) : ℝ :=
  if h : a < b then Classical.choose (exists_deriv_radialCut_bound h) else 0

theorem cutOffSlope_nonneg (a b : ℝ) : 0 ≤ cutOffSlope a b := by
  unfold cutOffSlope
  split
  · exact (Classical.choose_spec (exists_deriv_radialCut_bound ‹_›)).1
  · exact le_rfl

theorem abs_deriv_radialCut_le {a b : ℝ} (hab : a < b) (t : ℝ) :
    |deriv (radialCut a b) t| ≤ cutOffSlope a b * (Icc a b).indicator 1 t := by
  unfold cutOffSlope
  rw [dite_eq_left hab]
  exact (Classical.choose_spec (exists_deriv_radialCut_bound hab)).2 t

theorem radialCut_comp_hasFDerivAt (a b : ℝ) {q : ℂ → ℝ} {q' : ℂ →L[ℝ] ℝ} {w : ℂ}
    (hq : HasFDerivAt q q' w) :
    HasFDerivAt (fun v ↦ radialCut a b (q v)) (deriv (radialCut a b) (q w) • q') w :=
  (((radialCut_contDiff a b).differentiable (by simp)) (q w)).hasDerivAt.comp_hasFDerivAt w hq

/-! ### Radial ratios -/

/-- The closed annulus `ρ₁ ≤ |w − c| ≤ ρ₂`. -/
@[expose] def annulus (c : ℂ) (ρ₁ ρ₂ : ℝ) : Set ℂ := {w | ρ₁ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ ρ₂}

theorem mem_annulus {c w : ℂ} {ρ₁ ρ₂ : ℝ} :
    w ∈ annulus c ρ₁ ρ₂ ↔ ρ₁ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ ρ₂ := Iff.rfl

theorem measurableSet_annulus (c : ℂ) (ρ₁ ρ₂ : ℝ) : MeasurableSet (annulus c ρ₁ ρ₂) :=
  (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const) |>.measurableSet

theorem hasFDerivAt_normSq_sub (c w : ℂ) :
    ∃ N' : ℂ →L[ℝ] ℝ, HasFDerivAt (fun v ↦ normSq (v - c)) N' w ∧ ‖N'‖ ≤ 2 * ‖w - c‖ := by
  have he : (fun v ↦ normSq (v - c)) = fun v ↦ ‖v - c‖ ^ 2 :=
    funext fun v ↦ normSq_eq_norm_sq _
  have h := ((hasFDerivAt_id w).sub_const c).norm_sq
  refine ⟨_, he ▸ h, ?_⟩
  have h1 : ‖(innerSL ℝ (id w - c)).comp (ContinuousLinearMap.id ℝ ℂ)‖ ≤ ‖w - c‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
  rw [two_nsmul]
  refine (norm_add_le _ _).trans ?_
  linarith

private theorem le_of_sq_le_sq' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt
  have := mul_self_lt_mul_self hb (lt_of_not_ge hlt)
  nlinarith

/-- **Inner cutoff** `cutOff α² β² (s²/|w − c|²)`: its gradient is at most `2β²M/|w − c|`,
supported on the annulus `s/β ≤ |w − c| ≤ s/α`. -/
theorem innerCutOff_hasFDerivAt {α β s : ℝ} (hα : 0 < α) (hαβ : α < β) (hs : 0 ≤ s) (c : ℂ)
    {w : ℂ} (hw : w ≠ c) :
    ∃ f' : ℂ →L[ℝ] ℝ, HasFDerivAt (fun v ↦ radialCut (α ^ 2) (β ^ 2) (s ^ 2 / normSq (v - c))) f' w ∧
      ‖f'‖ ≤ 2 * β ^ 2 * cutOffSlope (α ^ 2) (β ^ 2) *
        (annulus c (s / β) (s / α)).indicator 1 w / ‖w - c‖ := by
  have hR : 0 < ‖w - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  have hN0 : normSq (w - c) ≠ 0 := by rw [normSq_eq_norm_sq]; positivity
  obtain ⟨N', hN, hN'⟩ := hasFDerivAt_normSq_sub c w
  have hinv := (hasDerivAt_inv hN0).comp_hasFDerivAt w hN
  have hq : HasFDerivAt (fun v ↦ s ^ 2 / normSq (v - c))
      (s ^ 2 • (-(normSq (w - c) ^ 2)⁻¹ • N')) w := by
    have := hinv.const_mul (s ^ 2)
    simpa only [div_eq_mul_inv, Function.comp_def] using this
  have hab : α ^ 2 < β ^ 2 := by gcongr
  refine ⟨_, radialCut_comp_hasFDerivAt _ _ hq, ?_⟩
  set q := s ^ 2 / normSq (w - c)
  have hD := abs_deriv_radialCut_le hab q
  have hM := cutOffSlope_nonneg (α ^ 2) (β ^ 2)
  have hnorm : ‖s ^ 2 • (-(normSq (w - c) ^ 2)⁻¹ • N')‖ ≤ 2 * s ^ 2 / ‖w - c‖ ^ 3 := by
    rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
      (by positivity : (0 : ℝ) ≤ s ^ 2), abs_of_nonneg (by positivity), normSq_eq_norm_sq]
    calc s ^ 2 * (((‖w - c‖ ^ 2) ^ 2)⁻¹ * ‖N'‖) ≤ s ^ 2 * (((‖w - c‖ ^ 2) ^ 2)⁻¹ *
          (2 * ‖w - c‖)) := by gcongr
      _ = 2 * s ^ 2 / ‖w - c‖ ^ 3 := by field_simp
  rw [norm_smul, Real.norm_eq_abs]
  by_cases hq0 : q ∈ Icc (α ^ 2) (β ^ 2)
  · have hqb : s ^ 2 ≤ β ^ 2 * ‖w - c‖ ^ 2 := by
      have := hq0.2
      rw [show q = s ^ 2 / ‖w - c‖ ^ 2 by rw [← normSq_eq_norm_sq]] at this
      rwa [div_le_iff₀ (by positivity)] at this
    have hqa : α ^ 2 * ‖w - c‖ ^ 2 ≤ s ^ 2 := by
      have := hq0.1
      rw [show q = s ^ 2 / ‖w - c‖ ^ 2 by rw [← normSq_eq_norm_sq]] at this
      rwa [le_div_iff₀ (by positivity)] at this
    have hmem : w ∈ annulus c (s / β) (s / α) := by
      have hβ : 0 < β := hα.trans hαβ
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ hβ]
        exact le_of_sq_le_sq' (by positivity) (by nlinarith)
      · rw [le_div_iff₀ hα]
        exact le_of_sq_le_sq' hs (by nlinarith)
    rw [indicator_of_mem hmem, Pi.one_apply, mul_one]
    rw [indicator_of_mem hq0, Pi.one_apply, mul_one] at hD
    have hb : 2 * s ^ 2 / ‖w - c‖ ^ 3 ≤ 2 * β ^ 2 / ‖w - c‖ := by
      rw [div_le_div_iff₀ (by positivity) hR]
      nlinarith [hR]
    calc |deriv (radialCut (α ^ 2) (β ^ 2)) q| * ‖s ^ 2 • (-(normSq (w - c) ^ 2)⁻¹ • N')‖
        ≤ cutOffSlope (α ^ 2) (β ^ 2) * (2 * β ^ 2 / ‖w - c‖) :=
          mul_le_mul hD (hnorm.trans hb) (norm_nonneg _) hM
      _ = 2 * β ^ 2 * cutOffSlope (α ^ 2) (β ^ 2) / ‖w - c‖ := by ring
  · rw [indicator_of_notMem hq0, mul_zero] at hD
    have h0 : deriv (radialCut (α ^ 2) (β ^ 2)) q = 0 := abs_nonpos_iff.mp hD
    rw [h0, abs_zero, zero_mul]
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hM)
      (indicator_nonneg (fun _ _ ↦ zero_le_one) _)) (norm_nonneg _)

/-- **Outer cutoff** `cutOff α² β² (|w − c|²/g²)`: its gradient is at most `2β²M/|w − c|`,
supported on the annulus `α|g| ≤ |w − c| ≤ β|g|`. -/
theorem outerCutOff_hasFDerivAt {α β g : ℝ} (hα : 0 < α) (hαβ : α < β) (hg : g ≠ 0) (c : ℂ)
    (w : ℂ) :
    ∃ f' : ℂ →L[ℝ] ℝ, HasFDerivAt (fun v ↦ radialCut (α ^ 2) (β ^ 2) (normSq (v - c) / g ^ 2)) f' w ∧
      ‖f'‖ ≤ 2 * β ^ 2 * cutOffSlope (α ^ 2) (β ^ 2) *
        (annulus c (α * |g|) (β * |g|)).indicator 1 w / ‖w - c‖ := by
  obtain ⟨N', hN, hN'⟩ := hasFDerivAt_normSq_sub c w
  have hq : HasFDerivAt (fun v ↦ normSq (v - c) / g ^ 2) ((g ^ 2)⁻¹ • N') w := by
    have := hN.const_mul (g ^ 2)⁻¹
    simpa only [div_eq_mul_inv, mul_comm] using this
  have hab : α ^ 2 < β ^ 2 := by gcongr
  have hg2 : 0 < g ^ 2 := by positivity
  refine ⟨_, radialCut_comp_hasFDerivAt _ _ hq, ?_⟩
  set q := normSq (w - c) / g ^ 2
  have hD := abs_deriv_radialCut_le hab q
  have hM := cutOffSlope_nonneg (α ^ 2) (β ^ 2)
  rw [norm_smul, Real.norm_eq_abs]
  by_cases hq0 : q ∈ Icc (α ^ 2) (β ^ 2)
  · have hq' : q = ‖w - c‖ ^ 2 / g ^ 2 := by rw [← normSq_eq_norm_sq]
    have hqb : ‖w - c‖ ^ 2 ≤ β ^ 2 * g ^ 2 := by
      have := hq0.2; rw [hq', div_le_iff₀ hg2] at this; exact this
    have hqa : α ^ 2 * g ^ 2 ≤ ‖w - c‖ ^ 2 := by
      have := hq0.1; rw [hq', le_div_iff₀ hg2] at this; exact this
    have hga : 0 < |g| := abs_pos.mpr hg
    have hR : 0 < ‖w - c‖ := by
      have : 0 < ‖w - c‖ ^ 2 := lt_of_lt_of_le (by positivity) hqa
      exact lt_of_le_of_ne (norm_nonneg _) (fun h ↦ by rw [← h] at this; norm_num at this)
    have hgsq : g ^ 2 = |g| ^ 2 := (sq_abs g).symm
    have hmem : w ∈ annulus c (α * |g|) (β * |g|) := by
      have hβ : 0 < β := hα.trans hαβ
      refine ⟨?_, ?_⟩
      · exact le_of_sq_le_sq' hR.le (by rw [mul_pow, ← hgsq]; linarith)
      · exact le_of_sq_le_sq' (by positivity) (by rw [mul_pow, ← hgsq]; linarith)
    rw [indicator_of_mem hmem, Pi.one_apply, mul_one]
    rw [indicator_of_mem hq0, Pi.one_apply, mul_one] at hD
    have hnorm : ‖(g ^ 2)⁻¹ • N'‖ ≤ 2 * β ^ 2 / ‖w - c‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (g ^ 2)⁻¹)]
      calc (g ^ 2)⁻¹ * ‖N'‖ ≤ (g ^ 2)⁻¹ * (2 * ‖w - c‖) := by gcongr
        _ ≤ 2 * β ^ 2 / ‖w - c‖ := by
          rw [inv_mul_le_iff₀ hg2, mul_div_assoc', le_div_iff₀ hR]
          nlinarith
    calc |deriv (radialCut (α ^ 2) (β ^ 2)) q| * ‖(g ^ 2)⁻¹ • N'‖
        ≤ cutOffSlope (α ^ 2) (β ^ 2) * (2 * β ^ 2 / ‖w - c‖) :=
          mul_le_mul hD hnorm (norm_nonneg _) hM
      _ = 2 * β ^ 2 * cutOffSlope (α ^ 2) (β ^ 2) / ‖w - c‖ := by ring
  · rw [indicator_of_notMem hq0, mul_zero] at hD
    have h0 : deriv (radialCut (α ^ 2) (β ^ 2)) q = 0 := abs_nonpos_iff.mp hD
    rw [h0, abs_zero, zero_mul]
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hM)
      (indicator_nonneg (fun _ _ ↦ zero_le_one) _)) (norm_nonneg _)

/-! ### Block masks -/

/-- One slope constant for all block cutoffs. -/
def maskSlope : ℝ :=
  2 * cutOffSlope ((8 / 15 : ℝ) ^ 2) ((2 / 3 : ℝ) ^ 2) + 2 * cutOffSlope ((4 / 9 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 2)

theorem maskSlope_nonneg : 0 ≤ maskSlope := by
  unfold maskSlope
  have := cutOffSlope_nonneg ((8 / 15 : ℝ) ^ 2) ((2 / 3 : ℝ) ^ 2)
  have := cutOffSlope_nonneg ((4 / 9 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 2)
  positivity

variable {n : ℕ}

/-- The width factor of a block mask. -/
@[expose] def blockWidthCut (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) : ℝ :=
  radialCut ((8 / 15 : ℝ) ^ 2) ((2 / 3 : ℝ) ^ 2) (B.width x ^ 2 / B.radiusSq x w)

/-- The neighbour factor of a block mask (one if the neighbour is missing). -/
@[expose] def blockNeighborCut (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (j : Option (Fin n)) (w : ℂ) :
    ℝ :=
  j.elim 1 fun i ↦ radialCut ((4 / 9 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 2)
    (B.radiusSq x w / (x i - x B.first) ^ 2)

/-- The indicator of the transition annulus of the neighbour factor `j`. -/
@[expose] def neighborAnnulus (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (j : Option (Fin n)) (w : ℂ) : ℝ :=
  j.elim 0 fun i ↦ (annulus (x B.first) (4 / 9 * |x i - x B.first|)
    (1 / 2 * |x i - x B.first|)).indicator 1 w

/-- The indicators of the three transition annuli of a block. -/
@[expose] def blockAnnuli (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) : ℝ :=
  (annulus (x B.first) (3 / 2 * B.width x) (15 / 8 * B.width x)).indicator 1 w +
    neighborAnnulus x B B.leftNeighbor w + neighborAnnulus x B B.rightNeighbor w

end JainFirst.Unconditional.Extraction.EnergyArea

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open JainFirst.Unconditional.Extraction.EnergyArea

variable {n : ℕ}

/-- The block mask is the product of its width and neighbour cutoffs. -/
theorem blockMask_eq_cuts (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) :
    blockMask x B w = blockWidthCut x B w * blockNeighborCut x B B.leftNeighbor w *
      blockNeighborCut x B B.rightNeighbor w := by
  unfold blockMask widthFactor neighborFactor blockWidthCut blockNeighborCut cutOff radialCut
  rfl

theorem blockExteriorWeight_eq_cuts (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) :
    blockExteriorWeight x B w =
      blockNeighborCut x B B.leftNeighbor w * blockNeighborCut x B B.rightNeighbor w := by
  unfold blockExteriorWeight neighborFactor blockNeighborCut cutOff radialCut
  rfl

theorem blockCoreBump_eq_radialCut (ζ : ℂ) :
    blockCoreBump ζ = radialCut ((1 / 8 : ℝ) ^ 2) ((1 / 4 : ℝ) ^ 2) (normSq (ζ - Complex.I)) := by
  unfold blockCoreBump cutOff radialCut
  rfl

end JainFirst.NativeInterface.V2

namespace JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open JainFirst.NativeInterface.V2 JainFirst.Floer

variable {n : ℕ}

theorem neighborAnnulus_nonneg (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (j : Option (Fin n))
    (w : ℂ) : 0 ≤ neighborAnnulus x B j w := by
  cases j with
  | none => exact le_rfl
  | some i => exact indicator_nonneg (fun _ _ ↦ zero_le_one) _

theorem neighborAnnulus_le_one (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (j : Option (Fin n))
    (w : ℂ) : neighborAnnulus x B j w ≤ 1 := by
  cases j with
  | none => exact zero_le_one
  | some i =>
    change (annulus _ _ _).indicator 1 w ≤ 1
    by_cases h : w ∈ annulus (x B.first) (4 / 9 * |x i - x B.first|) (1 / 2 * |x i - x B.first|)
    · rw [indicator_of_mem h, Pi.one_apply]
    · rw [indicator_of_notMem h]; exact zero_le_one

theorem blockAnnuli_nonneg (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) :
    0 ≤ blockAnnuli x B w :=
  add_nonneg (add_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (neighborAnnulus_nonneg x B _ w)) (neighborAnnulus_nonneg x B _ w)

theorem blockAnnuli_le_three (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) :
    blockAnnuli x B w ≤ 3 := by
  have h1 : (annulus (x B.first) (3 / 2 * B.width x) (15 / 8 * B.width x)).indicator 1 w ≤
      (1 : ℝ) := by
    by_cases h : w ∈ annulus (x B.first) (3 / 2 * B.width x) (15 / 8 * B.width x)
    · rw [indicator_of_mem h, Pi.one_apply]
    · rw [indicator_of_notMem h]; exact zero_le_one
  have h2 := neighborAnnulus_le_one x B B.leftNeighbor w
  have h3 := neighborAnnulus_le_one x B B.rightNeighbor w
  unfold blockAnnuli
  linarith

theorem blockWidthCut_mem_Icc (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) :
    blockWidthCut x B w ∈ Icc (0 : ℝ) 1 := radialCut_mem_Icc _ _ _

theorem blockNeighborCut_mem_Icc (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n)
    (j : Option (Fin n)) (w : ℂ) : blockNeighborCut x B j w ∈ Icc (0 : ℝ) 1 := by
  cases j with
  | none => exact ⟨zero_le_one, le_rfl⟩
  | some i => exact radialCut_mem_Icc _ _ _

theorem blockWidthCut_hasFDerivAt {x : Fin n → ℝ} (hx : Monotone x) (B : ConsecutiveMarkBlock n)
    {w : ℂ} (hw : w ≠ (x B.first : ℂ)) :
    ∃ f' : ℂ →L[ℝ] ℝ, HasFDerivAt (blockWidthCut x B) f' w ∧
      ‖f'‖ ≤ maskSlope * (annulus (x B.first) (3 / 2 * B.width x)
        (15 / 8 * B.width x)).indicator 1 w / ‖w - x B.first‖ := by
  obtain ⟨f', hf, hb⟩ := innerCutOff_hasFDerivAt (α := 8 / 15) (β := 2 / 3) (s := B.width x)
    (by norm_num) (by norm_num) (B.width_nonneg hx) (x B.first) hw
  refine ⟨f', hf, hb.trans ?_⟩
  have e1 : B.width x / (2 / 3) = 3 / 2 * B.width x := by ring
  have e2 : B.width x / (8 / 15) = 15 / 8 * B.width x := by ring
  rw [e1, e2]
  have hi : 0 ≤ (annulus (x B.first) (3 / 2 * B.width x) (15 / 8 * B.width x)).indicator
      (1 : ℂ → ℝ) w := indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hc := cutOffSlope_nonneg ((4 / 9 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 2)
  have hc' := cutOffSlope_nonneg ((8 / 15 : ℝ) ^ 2) ((2 / 3 : ℝ) ^ 2)
  gcongr
  unfold maskSlope
  nlinarith

theorem blockNeighborCut_hasFDerivAt {x : Fin n → ℝ} (hx : StrictMono x)
    (B : ConsecutiveMarkBlock n) (j : Option (Fin n)) (hj : ∀ i, j = some i → i ≠ B.first)
    (w : ℂ) :
    ∃ f' : ℂ →L[ℝ] ℝ, HasFDerivAt (blockNeighborCut x B j) f' w ∧
      ‖f'‖ ≤ maskSlope * neighborAnnulus x B j w / ‖w - x B.first‖ := by
  cases j with
  | none =>
    refine ⟨0, hasFDerivAt_const 1 w, ?_⟩
    simp [neighborAnnulus]
  | some i =>
    have hg : x i - x B.first ≠ 0 := sub_ne_zero.mpr (hx.injective.ne (hj i rfl))
    obtain ⟨f', hf, hb⟩ := outerCutOff_hasFDerivAt (α := 4 / 9) (β := 1 / 2)
      (g := x i - x B.first) (by norm_num) (by norm_num) hg (x B.first) w
    refine ⟨f', hf, hb.trans ?_⟩
    have hi : 0 ≤ (annulus (x B.first) (4 / 9 * |x i - x B.first|)
        (1 / 2 * |x i - x B.first|)).indicator (1 : ℂ → ℝ) w :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hc := cutOffSlope_nonneg ((4 / 9 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 2)
    have hc' := cutOffSlope_nonneg ((8 / 15 : ℝ) ^ 2) ((2 / 3 : ℝ) ^ 2)
    change _ ≤ maskSlope * (annulus (x B.first) (4 / 9 * |x i - x B.first|)
        (1 / 2 * |x i - x B.first|)).indicator 1 w / ‖w - x B.first‖
    gcongr
    unfold maskSlope
    nlinarith

private theorem norm_le_one_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖t‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2

theorem mul_mem_unit {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    a * b ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_mul_of_nonneg_left hb.2 ha.1).trans (by rw [mul_one]; exact ha.2)⟩

/-- Derivative of a product of two `[0,1]`-valued functions. -/
theorem hasFDerivAt_mul_unit {f g : ℂ → ℝ} {f' g' : ℂ →L[ℝ] ℝ} {w : ℂ}
    (hf : HasFDerivAt f f' w) (hg : HasFDerivAt g g' w)
    (hf1 : f w ∈ Icc (0 : ℝ) 1) (hg1 : g w ∈ Icc (0 : ℝ) 1) :
    ∃ F' : ℂ →L[ℝ] ℝ, HasFDerivAt (fun v ↦ f v * g v) F' w ∧ ‖F'‖ ≤ ‖f'‖ + ‖g'‖ := by
  refine ⟨_, hf.mul hg, ?_⟩
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have a := norm_le_one_of_mem hf1
  have b := norm_le_one_of_mem hg1
  have h1 : ‖f w‖ * ‖g'‖ ≤ ‖g'‖ := mul_le_of_le_one_left (norm_nonneg _) a
  have h2 : ‖g w‖ * ‖f'‖ ≤ ‖f'‖ := mul_le_of_le_one_left (norm_nonneg _) b
  linarith

/-- **Block masks.** At every point off the first mark, the mask of a block has gradient at most
`maskSlope · blockAnnuli / |w − c|`. -/
theorem blockMask_hasFDerivAt {x : Fin n → ℝ} (hx : StrictMono x) (B : ConsecutiveMarkBlock n)
    {w : ℂ} (hw : w ≠ (x B.first : ℂ)) :
    ∃ f' : ℂ →L[ℝ] ℝ, HasFDerivAt (blockMask x B) f' w ∧
      ‖f'‖ ≤ maskSlope * blockAnnuli x B w / ‖w - x B.first‖ := by
  obtain ⟨a', ha, hab⟩ := blockWidthCut_hasFDerivAt hx.monotone B hw
  obtain ⟨b', hb, hbb⟩ := blockNeighborCut_hasFDerivAt hx B B.leftNeighbor
    (fun _ h ↦ B.neighbor_ne_first (Or.inl h)) w
  obtain ⟨c', hc, hcb⟩ := blockNeighborCut_hasFDerivAt hx B B.rightNeighbor
    (fun _ h ↦ B.neighbor_ne_first (Or.inr h)) w
  obtain ⟨F, hF, hFb⟩ := hasFDerivAt_mul_unit ha hb (blockWidthCut_mem_Icc x B w)
    (blockNeighborCut_mem_Icc x B _ w)
  have h1 : blockWidthCut x B w * blockNeighborCut x B B.leftNeighbor w ∈ Icc (0 : ℝ) 1 :=
    mul_mem_unit (blockWidthCut_mem_Icc x B w) (blockNeighborCut_mem_Icc x B _ w)
  obtain ⟨G, hG, hGb⟩ := hasFDerivAt_mul_unit hF hc h1 (blockNeighborCut_mem_Icc x B _ w)
  have he : blockMask x B = fun v ↦ blockWidthCut x B v * blockNeighborCut x B B.leftNeighbor v *
      blockNeighborCut x B B.rightNeighbor v := funext (blockMask_eq_cuts x B)
  refine ⟨G, he ▸ hG, hGb.trans ?_⟩
  have hR : 0 ≤ ‖w - x B.first‖ := norm_nonneg _
  have e : maskSlope * blockAnnuli x B w / ‖w - ↑(x B.first)‖ =
      maskSlope * (annulus (x B.first) (3 / 2 * B.width x)
        (15 / 8 * B.width x)).indicator 1 w / ‖w - x B.first‖ +
      maskSlope * neighborAnnulus x B B.leftNeighbor w / ‖w - x B.first‖ +
      maskSlope * neighborAnnulus x B B.rightNeighbor w / ‖w - x B.first‖ := by
    unfold blockAnnuli; ring
  rw [e]
  linarith

/-- **Exterior weights.** -/
theorem blockExteriorWeight_hasFDerivAt {x : Fin n → ℝ} (hx : StrictMono x)
    (B : ConsecutiveMarkBlock n) (w : ℂ) :
    ∃ f' : ℂ →L[ℝ] ℝ, HasFDerivAt (blockExteriorWeight x B) f' w ∧
      ‖f'‖ ≤ maskSlope * blockAnnuli x B w / ‖w - x B.first‖ := by
  obtain ⟨b', hb, hbb⟩ := blockNeighborCut_hasFDerivAt hx B B.leftNeighbor
    (fun _ h ↦ B.neighbor_ne_first (Or.inl h)) w
  obtain ⟨c', hc, hcb⟩ := blockNeighborCut_hasFDerivAt hx B B.rightNeighbor
    (fun _ h ↦ B.neighbor_ne_first (Or.inr h)) w
  obtain ⟨F, hF, hFb⟩ := hasFDerivAt_mul_unit hb hc (blockNeighborCut_mem_Icc x B _ w)
    (blockNeighborCut_mem_Icc x B _ w)
  have he : blockExteriorWeight x B = fun v ↦ blockNeighborCut x B B.leftNeighbor v *
      blockNeighborCut x B B.rightNeighbor v := funext (blockExteriorWeight_eq_cuts x B)
  refine ⟨F, he ▸ hF, hFb.trans ?_⟩
  have hi : 0 ≤ (annulus (x B.first) (3 / 2 * B.width x) (15 / 8 * B.width x)).indicator
      (1 : ℂ → ℝ) w := indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hR : 0 ≤ ‖w - x B.first‖ := norm_nonneg _
  have hpos : 0 ≤ maskSlope * (annulus (x B.first) (3 / 2 * B.width x)
        (15 / 8 * B.width x)).indicator 1 w / ‖w - x B.first‖ :=
    div_nonneg (mul_nonneg maskSlope_nonneg hi) hR
  have e : maskSlope * blockAnnuli x B w / ‖w - ↑(x B.first)‖ =
      maskSlope * (annulus (x B.first) (3 / 2 * B.width x)
        (15 / 8 * B.width x)).indicator 1 w / ‖w - x B.first‖ +
      maskSlope * neighborAnnulus x B B.leftNeighbor w / ‖w - x B.first‖ +
      maskSlope * neighborAnnulus x B B.rightNeighbor w / ‖w - x B.first‖ := by
    unfold blockAnnuli; ring
  rw [e]
  linarith

theorem blockExteriorWeight_mem_Icc (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) :
    blockExteriorWeight x B w ∈ Icc (0 : ℝ) 1 := by
  rw [blockExteriorWeight_eq_cuts]
  exact mul_mem_unit (blockNeighborCut_mem_Icc x B _ w) (blockNeighborCut_mem_Icc x B _ w)

/-- **Free weights.** Off the marks, the free weight `∏_B (1 − β_B)` has gradient at most the sum
of the mask gradients. -/
theorem blockFreeWeight_hasFDerivAt {x : Fin n → ℝ} (hx : StrictMono x) {w : ℂ}
    (hw : ∀ i, w ≠ (x i : ℂ)) :
    ∃ f' : ℂ →L[ℝ] ℝ, HasFDerivAt (blockFreeWeight x) f' w ∧
      ‖f'‖ ≤ ∑ B : ConsecutiveMarkBlock n, maskSlope * blockAnnuli x B w / ‖w - x B.first‖ := by
  classical
  have hd (B : ConsecutiveMarkBlock n) := blockMask_hasFDerivAt hx B (hw B.first)
  choose f' hf' hb using hd
  have hprod := HasFDerivAt.finsetProd (u := Finset.univ) (g := fun B v ↦ 1 - blockMask x B v)
    (g' := fun B ↦ -f' B) (x := w) (fun B _ ↦ (hf' B).const_sub 1)
  have he : (fun v ↦ ∏ B ∈ (Finset.univ : Finset (ConsecutiveMarkBlock n)),
      (1 - blockMask x B v)) = blockFreeWeight x := rfl
  refine ⟨_, he ▸ hprod, ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ ↦ ?_)
  rw [norm_smul, norm_neg]
  have hp : ‖∏ j ∈ Finset.univ.erase B, (1 - blockMask x j w)‖ ≤ 1 := by
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (blockMask_le_one x j w))]
    linarith [blockMask_nonneg x j w]
  exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans (hb B)

theorem blockFreeWeight_mem_Icc (x : Fin n → ℝ) (w : ℂ) : blockFreeWeight x w ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun B _ ↦ sub_nonneg.mpr (blockMask_le_one x B w),
    Finset.prod_le_one₀ (fun B _ ↦ sub_nonneg.mpr (blockMask_le_one x B w))
      fun B _ ↦ sub_le_self _ (blockMask_nonneg x B w)⟩

/-! ### The core bump -/

/-- A slope constant for the core bump. -/
def bumpSlope : ℝ := cutOffSlope ((1 / 8 : ℝ) ^ 2) ((1 / 4 : ℝ) ^ 2)

theorem bumpSlope_nonneg : 0 ≤ bumpSlope := cutOffSlope_nonneg _ _

theorem blockCoreBump_hasFDerivAt (ζ : ℂ) :
    ∃ b' : ℂ →L[ℝ] ℝ, HasFDerivAt blockCoreBump b' ζ ∧
      ‖b'‖ ≤ bumpSlope * (closedBall Complex.I (1 / 4)).indicator 1 ζ := by
  obtain ⟨f', hf, hb⟩ := outerCutOff_hasFDerivAt (α := 1 / 8) (β := 1 / 4) (g := 1)
    (by norm_num) (by norm_num) one_ne_zero Complex.I ζ
  have he : blockCoreBump = fun v ↦ radialCut ((1 / 8 : ℝ) ^ 2) ((1 / 4 : ℝ) ^ 2)
      (normSq (v - Complex.I) / 1 ^ 2) := by
    funext v
    rw [blockCoreBump_eq_radialCut, one_pow, div_one]
  refine ⟨f', he ▸ hf, hb.trans ?_⟩
  have hM := bumpSlope_nonneg
  by_cases hm : ζ ∈ annulus Complex.I (1 / 8 * |(1 : ℝ)|) (1 / 4 * |(1 : ℝ)|)
  · have hR : 1 / 8 ≤ ‖ζ - Complex.I‖ := by simpa using hm.1
    have hb' : ζ ∈ closedBall Complex.I (1 / 4) := by
      rw [mem_closedBall, dist_eq_norm]; simpa using hm.2
    simp only [indicator_of_mem hm, indicator_of_mem hb', Pi.one_apply, mul_one]
    unfold bumpSlope
    have hM' := cutOffSlope_nonneg ((1 / 8 : ℝ) ^ 2) ((1 / 4 : ℝ) ^ 2)
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hR hM']
  · rw [indicator_of_notMem hm, mul_zero, zero_div]
    exact mul_nonneg hM (indicator_nonneg (fun _ _ ↦ zero_le_one) _)

theorem blockCoreBump_mem_Icc (ζ : ℂ) : blockCoreBump ζ ∈ Icc (0 : ℝ) 1 := by
  rw [blockCoreBump_eq_radialCut]; exact radialCut_mem_Icc _ _ _

theorem blockCoreBump_le_indicator (ζ : ℂ) :
    blockCoreBump ζ ≤ (closedBall Complex.I (1 / 4)).indicator 1 ζ := by
  by_cases h : ζ ∈ closedBall Complex.I (1 / 4)
  · rw [indicator_of_mem h, Pi.one_apply]; exact (blockCoreBump_mem_Icc ζ).2
  · rw [indicator_of_notMem h]
    have hlt : ¬ ‖ζ - Complex.I‖ < 1 / 4 := by
      intro hl; exact h (by rw [mem_closedBall, dist_eq_norm]; exact hl.le)
    by_contra hpos
    exact hlt (blockCoreBump_support (by intro h0; rw [h0] at hpos; exact hpos le_rfl))

/-! ### The transverse time of a block -/

private theorem rotated_mem_slitPlane' {u : ℂ} (hu : 0 ≤ u.im) (hne : u ≠ 0) :
    -Complex.I * u ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  by_cases hi : u.im = 0
  · right
    have hre : u.re ≠ 0 := fun h ↦ hne (Complex.ext h hi)
    simpa using hre
  · left
    simpa using lt_of_le_of_ne hu (Ne.symm hi)

theorem hasDerivAt_stripLog {u : ℂ} (hu : 0 ≤ u.im) (hne : u ≠ 0) :
    HasDerivAt stripLog (-(1 / u) / (Real.pi : ℂ)) u := by
  have hl : HasDerivAt (fun v : ℂ ↦ -Complex.I * v) (-Complex.I) u := by
    simpa using (hasDerivAt_id u).const_mul (-Complex.I)
  have hlog := hl.clog (rotated_mem_slitPlane' hu hne)
  have he : -Complex.I / (-Complex.I * u) = 1 / u := by
    field_simp
  rw [he] at hlog
  exact (hlog.neg.div_const _).add_const _

/-- The transverse time of a block in the half-plane coordinate. -/
@[expose] def neckTimeW (c : ℂ) (w : ℂ) : ℝ := (stripLog (w - c)).im

/-- **Transverse time.** `|dτ| ≤ 1/(π |w − c|)` on the closed upper half-plane off the centre. -/
theorem neckTimeW_hasFDerivAt {c w : ℂ} (hc : c.im = 0) (hw : 0 ≤ w.im) (hne : w ≠ c) :
    ∃ t' : ℂ →L[ℝ] ℝ, HasFDerivAt (neckTimeW c) t' w ∧ ‖t'‖ ≤ 1 / (Real.pi * ‖w - c‖) := by
  have hu : 0 ≤ (w - c).im := by rw [sub_im, hc, sub_zero]; exact hw
  have hu0 : w - c ≠ 0 := sub_ne_zero.mpr hne
  have hs := (hasDerivAt_stripLog hu hu0).comp w ((hasDerivAt_id w).sub_const c)
  have hf := (Complex.imCLM.hasFDerivAt (x := stripLog (w - c))).comp w
    (hs.hasFDerivAt.restrictScalars ℝ)
  refine ⟨_, hf, ?_⟩
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [Complex.imCLM_norm, one_mul]
  have hR : 0 < ‖w - c‖ := norm_pos_iff.mpr hu0
  have hn : ‖-(1 / (w - c)) / (Real.pi : ℂ) * 1‖ = 1 / (Real.pi * ‖w - c‖) := by
    rw [mul_one, norm_div, norm_neg, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    field_simp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, norm_mul, hn]
  rw [mul_comm]

end JainFirst.Unconditional.Extraction.EnergyArea
