module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Continuity of quadratic energy under the original square-integrable jets

The coefficients may vary with the neck and source point.  Their uniform
continuity in the physical position, square-integrable convergence of the
actual longitudinal derivatives, and a bounded reference energy imply
convergence of the integrals.  No equation, class-area formula, or desired
energy conclusion is included among the assumptions of the estimate.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace JainFirst.Unconditional.ContinuationEnergyConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Operator norm control for an ordinary continuous bilinear form. -/
theorem abs_bilinear_apply_le (B : W →L[ℝ] W →L[ℝ] ℝ) (v w : W) :
    |B v w| ≤ ‖B‖ * ‖v‖ * ‖w‖ := by
  rw [← Real.norm_eq_abs]
  exact ((B v).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (B.le_opNorm v) (norm_nonneg w))

/-- A comparison which only needs the reference velocity and the
velocity difference.  In particular no pointwise velocity bound on the
corrected strips is required. -/
theorem abs_quadratic_sub_le
    (B C : W →L[ℝ] W →L[ℝ] ℝ) (v w : W)
    {L η : ℝ} (hL : ‖B‖ ≤ L) (hη : ‖B - C‖ ≤ η) :
    |B v v - C w w| ≤ L * ‖v - w‖ ^ 2 +
      (2 * L) * (‖v - w‖ * ‖w‖) + η * ‖w‖ ^ 2 := by
  have hdecomp : B v v - C w w =
      B (v - w) (v - w) + B (v - w) w + B w (v - w) + (B - C) w w := by
    simp only [map_sub, sub_apply]
    ring
  have h₁ := (abs_bilinear_apply_le B (v - w) (v - w)).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) (norm_nonneg _))
  have h₂ := (abs_bilinear_apply_le B (v - w) w).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) (norm_nonneg _))
  have h₃ := (abs_bilinear_apply_le B w (v - w)).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) (norm_nonneg _))
  have h₄ := (abs_bilinear_apply_le (B - C) w w).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hη (norm_nonneg _)) (norm_nonneg _))
  have htriangle (a b : ℝ) : |a + b| ≤ |a| + |b| := by
    simpa only [Real.norm_eq_abs] using norm_add_le a b
  rw [hdecomp]
  calc
    _ ≤ |B (v - w) (v - w) + B (v - w) w + B w (v - w)| + |(B - C) w w| :=
      htriangle _ _
    _ ≤ (|B (v - w) (v - w) + B (v - w) w| + |B w (v - w)|) +
        |(B - C) w w| := add_le_add (htriangle _ _) le_rfl
    _ ≤ ((|B (v - w) (v - w)| + |B (v - w) w|) + |B w (v - w)|) +
        |(B - C) w w| := add_le_add (add_le_add (htriangle _ _) le_rfl) le_rfl
    _ ≤ ((L * ‖v - w‖ * ‖v - w‖ + L * ‖v - w‖ * ‖w‖) +
        L * ‖w‖ * ‖v - w‖) + η * ‖w‖ * ‖w‖ :=
      add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄
    _ = _ := by ring

section Integral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

omit [NormedSpace ℝ W] in
/-- Cauchy--Schwarz in the squared-integral interface used by the retained
weighted Sobolev correction estimates. -/
theorem integral_norm_mul_le_sqrt
    {f g : X → W} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
    integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (show MemLp f (ENNReal.ofReal (2 : ℝ)) μ by simpa using hf)
      (show MemLp g (ENNReal.ofReal (2 : ℝ)) μ by simpa using hg)

/-- A bounded measurable bilinear coefficient sends a square-integrable
velocity to an integrable quadratic density. -/
theorem integrable_quadratic_of_bound
    (B : X → W →L[ℝ] W →L[ℝ] ℝ) (v : X → W)
    (hB : AEStronglyMeasurable B μ) (hv : MemLp v 2 μ)
    {L : ℝ} (hbound : ∀ᵐ x ∂μ, ‖B x‖ ≤ L) :
    Integrable (fun x ↦ B x (v x) (v x)) μ := by
  have happly : Continuous (fun p : (W →L[ℝ] W →L[ℝ] ℝ) × W ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have happly' : Continuous (fun p : (W →L[ℝ] ℝ) × W ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hmeas : AEStronglyMeasurable (fun x ↦ B x (v x) (v x)) μ :=
    happly'.comp_aestronglyMeasurable
      ((happly.comp_aestronglyMeasurable (hB.prodMk hv.aestronglyMeasurable)).prodMk
        hv.aestronglyMeasurable)
  apply ((hv.integrable_norm_pow (by decide)).const_mul L).mono'
    hmeas
  filter_upwards [hbound] with x hx
  rw [Real.norm_eq_abs]
  have hn : ‖B x‖ * ‖v x‖ * ‖v x‖ ≤ L * ‖v x‖ * ‖v x‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hx (norm_nonneg (v x))) (norm_nonneg (v x))
  exact (abs_bilinear_apply_le (B x) (v x) (v x)).trans
    (by simpa only [pow_two, mul_assoc] using hn)

/-- Quantitative comparison of the two literal quadratic integrals. -/
theorem integral_quadratic_difference_bound
    (B C : X → W →L[ℝ] W →L[ℝ] ℝ) (v w : X → W)
    (hB : AEStronglyMeasurable B μ) (hC : AEStronglyMeasurable C μ)
    (hv : MemLp v 2 μ) (hw : MemLp w 2 μ)
    {L η : ℝ} (hL : 0 ≤ L) (_hη : 0 ≤ η)
    (hbound : ∀ᵐ x ∂μ, ‖B x‖ ≤ L)
    (hclose : ∀ᵐ x ∂μ, ‖B x - C x‖ ≤ η) :
    |(∫ x, B x (v x) (v x) ∂μ) - (∫ x, C x (w x) (w x) ∂μ)| ≤
      L * (∫ x, ‖v x - w x‖ ^ 2 ∂μ) +
      (2 * L) * (Real.sqrt (∫ x, ‖v x - w x‖ ^ 2 ∂μ) *
        Real.sqrt (∫ x, ‖w x‖ ^ 2 ∂μ)) + η * (∫ x, ‖w x‖ ^ 2 ∂μ) := by
  have hCb : ∀ᵐ x ∂μ, ‖C x‖ ≤ L + η := by
    filter_upwards [hbound, hclose] with x hx hd
    calc
      ‖C x‖ = ‖B x + (C x - B x)‖ := by congr 1; abel
      _ ≤ ‖B x‖ + ‖C x - B x‖ := norm_add_le (B x) (C x - B x)
      _ = ‖B x‖ + ‖B x - C x‖ :=
        congrArg (fun t : ℝ ↦ ‖B x‖ + t) (norm_sub_rev (C x) (B x))
      _ ≤ L + η := add_le_add hx hd
  have hiB := integrable_quadratic_of_bound B v hB hv hbound
  have hiC := integrable_quadratic_of_bound C w hC hw hCb
  have hd : MemLp (fun x ↦ v x - w x) 2 μ := hv.sub hw
  have hiD : Integrable (fun x ↦ ‖v x - w x‖ ^ 2) μ :=
    hd.integrable_norm_pow (by decide)
  have hiW : Integrable (fun x ↦ ‖w x‖ ^ 2) μ :=
    hw.integrable_norm_pow (by decide)
  have hiDW : Integrable (fun x ↦ ‖v x - w x‖ * ‖w x‖) μ :=
    hd.norm.integrable_mul hw.norm
  have hiBound : Integrable (fun x ↦ L * ‖v x - w x‖ ^ 2 +
      (2 * L) * (‖v x - w x‖ * ‖w x‖) + η * ‖w x‖ ^ 2) μ :=
    ((hiD.const_mul L).add (hiDW.const_mul (2 * L))).add (hiW.const_mul η)
  rw [← integral_sub hiB hiC, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, ‖B x (v x) (v x) - C x (w x) (w x)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, L * ‖v x - w x‖ ^ 2 +
        (2 * L) * (‖v x - w x‖ * ‖w x‖) + η * ‖w x‖ ^ 2 ∂μ := by
      apply integral_mono_ae (hiB.sub hiC).norm hiBound
      filter_upwards [hbound, hclose] with x hx hxc
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        abs_quadratic_sub_le (B x) (C x) (v x) (w x) hx hxc
    _ = L * (∫ x, ‖v x - w x‖ ^ 2 ∂μ) +
        (2 * L) * (∫ x, ‖v x - w x‖ * ‖w x‖ ∂μ) +
        η * (∫ x, ‖w x‖ ^ 2 ∂μ) := by
      rw [integral_add
        (f := fun x ↦ L * ‖v x - w x‖ ^ 2 + (2 * L) * (‖v x - w x‖ * ‖w x‖))
        (g := fun x ↦ η * ‖w x‖ ^ 2)
        ((hiD.const_mul L).add (hiDW.const_mul (2 * L))) (hiW.const_mul η),
        integral_add
          (f := fun x ↦ L * ‖v x - w x‖ ^ 2)
          (g := fun x ↦ (2 * L) * (‖v x - w x‖ * ‖w x‖))
          (hiD.const_mul L) (hiDW.const_mul (2 * L))]
      simp only [integral_const_mul]
    _ ≤ _ := add_le_add
      (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (integral_norm_mul_le_sqrt hd hw)
          (show (0 : ℝ) ≤ 2 * L by positivity))) le_rfl

/-- Vanishing square-integrable velocity error and uniformly vanishing
coefficient error imply convergence of the original quadratic integrals.
Only the reference velocities need a uniform squared-integral bound. -/
theorem tendsto_integral_quadratic_difference
    {ι : Type*} {p : Filter ι}
    (B C : ι → X → W →L[ℝ] W →L[ℝ] ℝ) (v w : ι → X → W)
    (hB : ∀ᶠ n in p, AEStronglyMeasurable (B n) μ)
    (hC : ∀ᶠ n in p, AEStronglyMeasurable (C n) μ)
    (hv : ∀ᶠ n in p, MemLp (v n) 2 μ)
    (hw : ∀ᶠ n in p, MemLp (w n) 2 μ)
    (hbound : ∃ L ≥ 0, ∀ᶠ n in p, ∀ᵐ x ∂μ, ‖B n x‖ ≤ L)
    (hclose : ∀ ε > 0, ∀ᶠ n in p, ∀ᵐ x ∂μ, ‖B n x - C n x‖ ≤ ε)
    (hbase : ∃ S ≥ 0, ∀ᶠ n in p, (∫ x, ‖w n x‖ ^ 2 ∂μ) ≤ S)
    (hdiff : Tendsto (fun n ↦ ∫ x, ‖v n x - w n x‖ ^ 2 ∂μ) p (𝓝 0)) :
    Tendsto (fun n ↦ (∫ x, B n x (v n x) (v n x) ∂μ) -
      (∫ x, C n x (w n x) (w n x) ∂μ)) p (𝓝 0) := by
  obtain ⟨L, hL, hLb⟩ := hbound
  obtain ⟨S, hS, hSb⟩ := hbase
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hdiff
  have hsmall : Tendsto (fun n ↦ L * (∫ x, ‖v n x - w n x‖ ^ 2 ∂μ) +
      (2 * L) * (Real.sqrt (∫ x, ‖v n x - w n x‖ ^ 2 ∂μ) * Real.sqrt S)) p (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hdiff).add
      (tendsto_const_nhds.mul (hroot.mul tendsto_const_nhds))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / (2 * (S + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηS : η * S ≤ ε / 2 := by
    have hden : 2 * (S + 1) ≠ 0 := by positivity
    have hidentity : η * (S + 1) = ε / 2 := by dsimp [η]; field_simp
    nlinarith
  have hs := hsmall.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hB, hC, hv, hw, hLb, hSb, hclose η hη, hs] with n hnB hnC hnv hnw hnL hnS hnclose hns
  rw [Real.dist_eq, sub_zero]
  have h := integral_quadratic_difference_bound (B n) (C n) (v n) (w n)
    hnB hnC hnv hnw hL hη.le hnL hnclose
  have hsqrt := Real.sqrt_le_sqrt hnS
  have hnonneg : 0 ≤ Real.sqrt (∫ x, ‖v n x - w n x‖ ^ 2 ∂μ) := Real.sqrt_nonneg _
  calc
    _ ≤ L * (∫ x, ‖v n x - w n x‖ ^ 2 ∂μ) +
        (2 * L) * (Real.sqrt (∫ x, ‖v n x - w n x‖ ^ 2 ∂μ) *
          Real.sqrt (∫ x, ‖w n x‖ ^ 2 ∂μ)) + η * (∫ x, ‖w n x‖ ^ 2 ∂μ) := h
    _ ≤ L * (∫ x, ‖v n x - w n x‖ ^ 2 ∂μ) +
        (2 * L) * (Real.sqrt (∫ x, ‖v n x - w n x‖ ^ 2 ∂μ) * Real.sqrt S) + ε / 2 := by
      exact add_le_add
        (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt hnonneg)
            (show (0 : ℝ) ≤ 2 * L by positivity)))
        ((mul_le_mul_of_nonneg_left hnS hη.le).trans hηS)
    _ < ε := by linarith

end Integral

end JainFirst.Unconditional.ContinuationEnergyConvergence
