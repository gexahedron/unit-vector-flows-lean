module

public import JainFirst.DiscRotatingFredholm
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# Rank-one automatic regularity for a rotating line

Let `D = ∂̄ + A` act on disc Sobolev fields with trace on the rotating line of Maslov index `k`,
where `A` is an essentially bounded real-linear zeroth-order term. A kernel element `u` solves
`∂̄u = -b u` for the complex coefficient `b = A u / u`, extended by zero at the zeros of `u`, and
`|b| ≤ |A|`. The rotating operator of Maslov index `0` is onto, so `∂̄σ = b` has a Sobolev
solution `σ` with real boundary values. The weak chain rule shows that `exp σ · u` is weakly
holomorphic, and since `exp σ` is positive on the circle it has the same boundary condition as
`u`. Weyl's lemma and the classical rotating-line computation turn it into a conjugate-reciprocal
polynomial of degree at most `k`.

A kernel element whose trace vanishes at `k + 1` distinct points of the circle therefore vanishes.
Each boundary value lies on a real line, so `k + 1` real conditions suffice, and the real kernel
has dimension at most `max (k + 1) 0`. The index `1 + k` then forces a zero cokernel for
`k ≥ -1`.

## Main results

* `JainFirst.DiscSobolev.finrank_ker_rotatingDbarAddL_le`: the kernel has real dimension at most
  `(k + 1).toNat`.
* `JainFirst.DiscSobolev.rotatingDbarAddL_surjective`: for `-1 ≤ k` the perturbed operator is
  onto `Lᵖ`.
* `JainFirst.DiscSobolev.finrank_ker_rotatingDbarAddL`: for `-1 ≤ k` the kernel has real
  dimension exactly `(k + 1).toNat`.
* `JainFirst.DiscSobolev.rotatingDbarAddL_injective`: for `k ≤ -1` the perturbed operator is
  injective.
-/

public noncomputable section

open Complex MeasureTheory Metric Module Polynomial Set TauCeti
open scoped ComplexConjugate ENNReal NNReal Real

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

private theorem fderiv_exp_mul (a b x y : ℂ) :
    fderiv ℝ (fun w : ℂ × ℂ ↦ cexp w.1 * w.2) (a, b) (x, y) = cexp a * x * b + cexp a * y := by
  have he : HasFDerivAt (fun w : ℂ × ℂ ↦ cexp w.1)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (cexp a)).comp
        (ContinuousLinearMap.fst ℂ ℂ ℂ)) (a, b) :=
    (Complex.hasDerivAt_exp a).hasFDerivAt.comp (a, b) hasFDerivAt_fst
  have h : HasFDerivAt (fun w : ℂ × ℂ ↦ cexp w.1 * w.2) _ (a, b) :=
    (he.mul (hasFDerivAt_snd (p := (a, b)))).restrictScalars ℝ
  rw [h.fderiv]
  simp only [ContinuousLinearMap.coe_restrictScalars', add_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
  ring

private theorem contDiff_exp_mul : ContDiff ℝ 1 (fun w : ℂ × ℂ ↦ cexp w.1 * w.2) := by
  have h : ContDiff ℝ 1 (fun w : ℂ × ℂ ↦ cexp w.1) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp contDiff_fst
  exact h.mul contDiff_snd

private theorem dbarL_ae (u : DiscW1p ℂ p) :
    dbarL u =ᵐ[discMeasure] fun z ↦ (2 : ℂ)⁻¹ * (derivativeL u z 1 + I * derivativeL u z I) := by
  filter_upwards [(hasWeakConjWirtingerDerivOn u).ae_eq
    (hasWeakFDerivOn u).hasWeakConjWirtingerDerivOn] with z hz
  simpa only [smul_eq_mul] using hz

private theorem coeff_norm_le (A : ℂ →L[ℝ] ℂ) (w : ℂ) : ‖A w * w⁻¹‖ ≤ ‖A‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ (norm_pos_iff.2 hw)]
    exact A.le_opNorm w

private theorem coeff_mul_self (A : ℂ →L[ℝ] ℂ) (w : ℂ) : A w * w⁻¹ * w = A w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · field_simp

/-- **Similarity on the closed disc.** A kernel element of the perturbed rotating operator becomes
holomorphic, with the same rotating boundary condition, after multiplication by `exp σ` for a
continuous `σ`. -/
private theorem exists_similarity (hp : 2 < p) {k : ℤ} (A : DiscLp (ℂ →L[ℝ] ℂ) ∞)
    (u : DiscW1p ℂ p) (hub : u ∈ RotatingW1p hp k)
    (hD : ∀ᵐ z ∂discMeasure, dbarL u z + A z (valueL u z) = 0) :
    ∃ g σ : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧ valueL u =ᵐ[discMeasure] g ∧
      (∀ z : closedBall (0 : ℂ) 1, representativeL hp u z = g z) ∧
      DiffContOnCl ℂ (fun z ↦ cexp (σ z) * g z) (ball 0 1) ∧
      ∀ w ∈ sphere (0 : ℂ) 1, cexp (σ w) * g w = w ^ k * conj (cexp (σ w) * g w) := by
  have : IsFiniteMeasure discMeasure := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨g, hg, hga, hgr⟩ := exists_continuousOn_representative hp u
  have hgd : ContinuousOn g (disc : Set ℂ) := hg.mono ball_subset_closedBall
  -- the complex coefficient `b = A g / g`
  have hAg : AEStronglyMeasurable (fun z ↦ A z (g z)) discMeasure :=
    (Lp.aestronglyMeasurable (Lp.operatorMultiplication (p : ℝ≥0∞) A (valueL u))).congr (by
      filter_upwards [Lp.operatorMultiplication_ae A (valueL u), hga] with z h1 h2
      rw [h1, h2])
  have hinv : AEStronglyMeasurable (fun z ↦ (g z)⁻¹) discMeasure :=
    (hgd.aestronglyMeasurable disc.isOpen.measurableSet).aemeasurable.inv.aestronglyMeasurable
  have hb : MemLp (fun z ↦ A z (g z) * (g z)⁻¹) p discMeasure :=
    MemLp.of_le ((Lp.memLp A).mono_exponent le_top) (hAg.mul hinv)
      (Filter.Eventually.of_forall fun z ↦ coeff_norm_le _ _)
  obtain ⟨s, hs⟩ := rotatingDbarL_surjective hp (k := 0) (by norm_num) (hb.toLp _)
  have hs' : dbarL s.1 = hb.toLp _ := hs
  obtain ⟨σ, hσ, hσa, hσr⟩ := exists_continuousOn_representative hp s.1
  -- the boundary values of `σ` are real
  have hσreal (w : Circle) : conj (σ w) = σ w := by
    have h := (mem_boundarySubmodule hp id (rotatingLine 0)).1 s.2 w
    rw [hσr, mem_rotatingLine, zpow_zero, one_mul] at h
    exact h.symm
  -- the weak chain rule for `exp σ * g`
  have hσw : HasWeakFDerivOn volume disc σ (derivativeL s.1) := (hasWeakFDerivOn s.1).congr_ae hσa
  have hgw : HasWeakFDerivOn volume disc g (derivativeL u) := (hasWeakFDerivOn u).congr_ae hga
  have hw := (hσw.prodMk hgw).contDiff_comp
    ((hσ.mono ball_subset_closedBall).prodMk hgd) contDiff_exp_mul
  have hcont : ContinuousOn (fun z ↦ cexp (σ z) * g z) (closedBall 0 1) :=
    (Complex.continuous_exp.comp_continuousOn hσ).mul hg
  have h0 : HasWeakConjWirtingerDerivOn volume disc (fun z ↦ cexp (σ z) * g z) 0 := by
    refine hw.hasWeakConjWirtingerDerivOn.congr_ae_deriv ?_
    filter_upwards [dbarL_ae s.1, dbarL_ae u, hD, hga, hs' ▸ (hb.coeFn_toLp)] with z hs1 hu1 hD1
      hg1 hb1
    have hsb : (2 : ℂ)⁻¹ * (derivativeL s.1 z 1 + I * derivativeL s.1 z I) =
        A z (g z) * (g z)⁻¹ := hs1.symm.trans (hs' ▸ hb1)
    have hub' : (2 : ℂ)⁻¹ * (derivativeL u z 1 + I * derivativeL u z I) = -A z (g z) := by
      rw [← hu1, ← hg1]
      exact eq_neg_of_add_eq_zero_left hD1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderiv_exp_mul,
      smul_eq_mul, Pi.zero_apply]
    have hc := coeff_mul_self (A z) (g z)
    linear_combination (cexp (σ z) * g z) * hsb + cexp (σ z) * hub' + cexp (σ z) * hc
  have hhol : DifferentiableOn ℂ (fun z ↦ cexp (σ z) * g z) (ball 0 1) :=
    h0.differentiableOn (hcont.mono ball_subset_closedBall)
  refine ⟨g, σ, hg, hga, hgr, ⟨hhol, by rwa [closure_ball 0 one_ne_zero]⟩, fun w hw ↦ ?_⟩
  -- the boundary condition is preserved by the positive factor `exp σ`
  let c : Circle := ⟨w, hw⟩
  have hgb := (mem_boundarySubmodule hp id (rotatingLine k)).1 hub c
  rw [hgr, mem_rotatingLine] at hgb
  have hgb' : g w = w ^ k * conj (g w) := hgb
  have hσc : conj (σ w) = σ w := hσreal c
  rw [map_mul, ← Complex.exp_conj, hσc]
  nth_rw 1 [hgb']
  ring

/-! ### Boundary evaluation -/

private def circlePoint (j : ℕ) : Circle := Circle.exp (1 / ((j : ℝ) + 1))

private theorem circlePoint_injective : Function.Injective circlePoint := by
  intro i j h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hpos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hle (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hm0 : m = 0 := by
    by_contra hm0
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have h2 : |(m : ℝ) * (2 * π)| = |(m : ℝ)| * (2 * π) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have h3 : |(m : ℝ) * (2 * π)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hpos i, hpos j, hle i, hle j]
    nlinarith [Real.two_le_pi]
  rw [hm0, Int.cast_zero, zero_mul, add_zero, one_div, one_div, inv_inj, add_left_inj] at hm
  exact_mod_cast hm

/-- A square root of the rotation factor `w ^ k` of the line at `w`. -/
private def lineFactor (k : ℤ) (w : Circle) : ℂ := ((w : ℂ) ^ k) ^ (((2 : ℕ) : ℂ)⁻¹)

private theorem lineFactor_sq (k : ℤ) (w : Circle) : lineFactor k w ^ 2 = (w : ℂ) ^ k :=
  Complex.cpow_nat_inv_pow _ two_ne_zero

private theorem norm_lineFactor (k : ℤ) (w : Circle) : ‖lineFactor k w‖ = 1 := by
  have h : ‖lineFactor k w‖ ^ 2 = 1 := by
    rw [← norm_pow, lineFactor_sq, norm_zpow, Circle.norm_coe, one_zpow]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- A point of a rotating line with vanishing real part against the line factor is zero. -/
private theorem eq_zero_of_mem_rotatingLine {k : ℤ} {w : Circle} {z : ℂ}
    (hz : z ∈ rotatingLine k w) (hre : (z * conj (lineFactor k w)).re = 0) : z = 0 := by
  set a := lineFactor k w
  have ha : a * conj a = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_lineFactor, one_pow, ofReal_one]
  have hz' : z = a ^ 2 * conj z := by rw [lineFactor_sq]; exact mem_rotatingLine.1 hz
  have hreal : conj (z * conj a) = z * conj a := by
    calc
      conj (z * conj a) = a * conj z := by simp [mul_comm]
      _ = a * conj z * (a * conj a) := by rw [ha, mul_one]
      _ = (a ^ 2 * conj z) * conj a := by ring
      _ = z * conj a := by rw [← hz']
  have h0 : z * conj a = 0 := by
    apply Complex.ext
    · simpa using hre
    · simpa using Complex.conj_eq_iff_im.1 hreal
  have ha0 : conj a ≠ 0 := by
    intro h
    have h' := congrArg norm h
    rw [norm_conj, norm_lineFactor, norm_zero] at h'
    exact one_ne_zero h'
  exact (mul_eq_zero.1 h0).resolve_right ha0

variable (hp : 2 < p) (k : ℤ) (A : DiscLp (ℂ →L[ℝ] ℂ) ∞)

set_option synthInstance.maxHeartbeats 100000 in
/-- Real parts of the traces at the points `circlePoint j`, against the line factors. -/
private def boundaryFunctional (n : ℕ) :
    LinearMap.ker (boundaryDbarAddL hp id (rotatingLine k) A).toLinearMap →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi fun j ↦ Complex.reLm.comp <|
    (LinearMap.mulRight ℝ (conj (lineFactor k (circlePoint j)))).comp <|
      ((ContinuousMap.evalCLM ℝ (circleInclusion (circlePoint j))).comp
        (representativeL hp)).toLinearMap.comp <|
        (RotatingW1p hp k).subtype.comp
          (LinearMap.ker (boundaryDbarAddL hp id (rotatingLine k) A).toLinearMap).subtype

set_option synthInstance.maxHeartbeats 100000 in
private theorem boundaryFunctional_apply (n : ℕ)
    (u : LinearMap.ker (boundaryDbarAddL hp id (rotatingLine k) A).toLinearMap) (j : Fin n) :
    boundaryFunctional hp k A n u j = (representativeL hp u.1.1
      (circleInclusion (circlePoint j)) * conj (lineFactor k (circlePoint j))).re :=
  rfl

set_option maxHeartbeats 400000 in
/-- A kernel element whose trace has vanishing real parts at the chosen boundary points is zero. -/
private theorem eq_zero_of_trace (u : DiscW1p ℂ p) (hub : u ∈ RotatingW1p hp k)
    (hD : ∀ᵐ z ∂discMeasure, dbarL u z + A z (valueL u z) = 0)
    (hre : ∀ j : Fin (k + 1).toNat, (representativeL hp u (circleInclusion (circlePoint j)) *
      conj (lineFactor k (circlePoint j))).re = 0) : u = 0 := by
  obtain ⟨g, σ, hg, hga, hgr, hdc, hbd⟩ := exists_similarity hp A u hub hD
  obtain ⟨P, hP, hPe⟩ := hdc.exists_mem_conjReciprocalPolynomials_eqOn hbd
  -- the trace vanishes at the chosen points of the circle
  have htr (j : Fin (k + 1).toNat) : g (circlePoint j) = 0 := by
    have hline := (mem_boundarySubmodule hp id (rotatingLine k)).1 hub (circlePoint j)
    exact (hgr (circleInclusion (circlePoint j))).symm.trans
      (eq_zero_of_mem_rotatingLine hline (hre j))
  have hPz (j : Fin (k + 1).toNat) : P.eval ((circlePoint j : Circle) : ℂ) = 0 := by
    have h : cexp (σ (circlePoint j)) * g (circlePoint j) = P.eval ((circlePoint j : Circle) : ℂ) :=
      hPe (by simp : ((circlePoint j : Circle) : ℂ) ∈ closedBall (0 : ℂ) 1)
    rw [htr, mul_zero] at h
    exact h.symm
  -- the polynomial has too many zeros
  have hP0 : P = 0 := by
    by_contra hne
    have hdeg : (P.natDegree : ℤ) ≤ k := by
      by_contra hlt
      exact hne (leadingCoeff_eq_zero.1 ((mem_conjReciprocalPolynomials_iff.1 hP).1 _
        (by omega)))
    refine hne (P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (f := fun j : Fin (k + 1).toNat ↦ ((circlePoint j : Circle) : ℂ))
      (fun i j hij ↦ Fin.ext (circlePoint_injective (Circle.coe_inj.1 hij))) hPz ?_)
    rw [Fintype.card_fin]
    omega
  -- hence the field vanishes
  have hg0 (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : g z = 0 := by
    have h : cexp (σ z) * g z = P.eval z := hPe hz
    rw [hP0, eval_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (Complex.exp_ne_zero _)
  have hv : valueL u = 0 := by
    apply Lp.ext
    filter_upwards [hga, ae_restrict_mem disc.isOpen.measurableSet,
      Lp.coeFn_zero ℂ (p : ℝ≥0∞) discMeasure] with z hz hzd hz0
    rw [hz, hz0, hg0 z (ball_subset_closedBall hzd)]
    rfl
  exact valueL_injective (hv.trans (map_zero valueL).symm)

/-- Two kernel elements with the same real parts of traces at the chosen points agree. -/
private theorem eq_of_trace {u₁ u₂ : DiscW1p ℂ p} (hb₁ : u₁ ∈ RotatingW1p hp k)
    (hb₂ : u₂ ∈ RotatingW1p hp k)
    (hD₁ : ∀ᵐ z ∂discMeasure, dbarL u₁ z + A z (valueL u₁ z) = 0)
    (hD₂ : ∀ᵐ z ∂discMeasure, dbarL u₂ z + A z (valueL u₂ z) = 0)
    (hre : ∀ j : Fin (k + 1).toNat,
      (representativeL hp u₁ (circleInclusion (circlePoint j)) *
        conj (lineFactor k (circlePoint j))).re =
      (representativeL hp u₂ (circleInclusion (circlePoint j)) *
        conj (lineFactor k (circlePoint j))).re) : u₁ = u₂ := by
  refine sub_eq_zero.1 (eq_zero_of_trace hp k A _ (sub_mem hb₁ hb₂) ?_ fun j ↦ ?_)
  · filter_upwards [hD₁, hD₂, Lp.coeFn_sub (dbarL u₁) (dbarL u₂),
      Lp.coeFn_sub (valueL u₁) (valueL u₂)] with z h1 h2 h3 h4
    rw [map_sub, map_sub, h3, h4, Pi.sub_apply, Pi.sub_apply, map_sub]
    linear_combination h1 - h2
  · rw [map_sub, ContinuousMap.sub_apply, sub_mul, Complex.sub_re, hre j, sub_self]

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem boundaryFunctional_injective :
    Function.Injective (boundaryFunctional hp k A (k + 1).toNat) := by
  intro u₁ u₂ h12
  have hD (u : LinearMap.ker (boundaryDbarAddL hp id (rotatingLine k) A).toLinearMap) :
      ∀ᵐ z ∂discMeasure, dbarL u.1.1 z + A z (valueL u.1.1 z) = 0 := by
    have hu0 : boundaryDbarAddL hp id (rotatingLine k) A u.1 = 0 := u.2
    filter_upwards [boundaryDbarAddL_ae hp id (rotatingLine k) A u.1,
      Lp.coeFn_zero ℂ (p : ℝ≥0∞) discMeasure] with z hz hz0
    rw [← hz, hu0, hz0]
    rfl
  have h (j : Fin (k + 1).toNat) := congrFun h12 j
  simp only [boundaryFunctional_apply] at h
  exact Subtype.ext (Subtype.ext (eq_of_trace hp k A u₁.1.2 u₂.1.2 (hD u₁) (hD u₂) h))

set_option synthInstance.maxHeartbeats 100000 in
/-- **Kernel bound.** For a real-linear essentially bounded zeroth-order term, the kernel of the
rotating-line operator of Maslov index `k` has real dimension at most `max (k + 1) 0`. -/
theorem finrank_ker_rotatingDbarAddL_le :
    finrank ℝ (LinearMap.ker (boundaryDbarAddL hp id (rotatingLine k) A).toLinearMap) ≤
      (k + 1).toNat := by
  simpa using LinearMap.finrank_le_finrank_of_injective (boundaryFunctional_injective hp k A)

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **Automatic regularity in rank one.** For `-1 ≤ k` and a real-linear essentially bounded
zeroth-order term, the perturbed rotating-line operator is onto `Lᵖ`. -/
theorem rotatingDbarAddL_surjective {k : ℤ} (hk : -1 ≤ k) :
    Function.Surjective (boundaryDbarAddL hp id (rotatingLine k) A) := by
  obtain ⟨hF, hi⟩ := rotatingDbarAddL_isFredholm_index hp k A
  have hle := finrank_ker_rotatingDbarAddL_le hp k A
  rw [ContinuousLinearMap.index_eq_finrank_sub] at hi
  have := hF.finite_coker
  have h0 : finrank ℝ (DiscLp ℂ p ⧸
      LinearMap.range (boundaryDbarAddL hp id (rotatingLine k) A).toLinearMap) = 0 := by
    omega
  rw [Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff] at h0
  exact LinearMap.range_eq_top.1 h0

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- For `-1 ≤ k` the kernel has real dimension exactly `k + 1`, rank plus Maslov index. -/
theorem finrank_ker_rotatingDbarAddL {k : ℤ} (hk : -1 ≤ k) :
    finrank ℝ (LinearMap.ker (boundaryDbarAddL hp id (rotatingLine k) A).toLinearMap) =
      (k + 1).toNat := by
  obtain ⟨-, hi⟩ := rotatingDbarAddL_isFredholm_index hp k A
  rw [ContinuousLinearMap.index_eq_finrank_sub] at hi
  have : Subsingleton (DiscLp ℂ p ⧸
      LinearMap.range (boundaryDbarAddL hp id (rotatingLine k) A).toLinearMap) :=
    Submodule.Quotient.subsingleton_iff.2
      (LinearMap.range_eq_top.2 (rotatingDbarAddL_surjective hp A hk))
  have h0 : finrank ℝ (DiscLp ℂ p ⧸
      LinearMap.range (boundaryDbarAddL hp id (rotatingLine k) A).toLinearMap) = 0 :=
    Module.finrank_zero_of_subsingleton
  omega

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- For `k ≤ -1` the perturbed rotating-line operator is injective. -/
theorem rotatingDbarAddL_injective {k : ℤ} (hk : k ≤ -1) :
    Function.Injective (boundaryDbarAddL hp id (rotatingLine k) A) := by
  have h := boundaryFunctional_injective hp k A
  have : Subsingleton (Fin (k + 1).toNat → ℝ) := by
    rw [show (k + 1).toNat = 0 by omega]
    infer_instance
  intro u v huv
  have hsub : boundaryDbarAddL hp id (rotatingLine k) A (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have := h (a₁ := ⟨u - v, hsub⟩) (a₂ := 0) (Subsingleton.elim _ _)
  exact sub_eq_zero.1 (congrArg Subtype.val this)

end JainFirst.DiscSobolev
