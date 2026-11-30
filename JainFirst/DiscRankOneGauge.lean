module

public import JainFirst.DiscRankOneKernel
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# Phase gauges for rank-one disc problems

Let `θ : ℂ → ℝ` be continuously differentiable and put `E = exp (i θ)`. The gauged line at a point
`w` of the circle is `E w · w ^ (k / 2) ℝ`; its loop of real lines differs from the rotating loop
of Maslov index `k` by the phase `E`, which extends over the closed disc.

Multiplication by `E` maps disc Sobolev fields to disc Sobolev fields, by the weak chain rule with
domain dependence, and carries the rotating trace condition to the gauged one. It conjugates
`∂̄ + A` on the gauged problem to `∂̄ + A'` on the rotating problem, where
`A' = (∂̄E / E) + E⁻¹ A E` is again an essentially bounded real-linear zeroth-order term. The
rank-one regularity theorem for the rotating line therefore gives surjectivity of every gauged
operator with `k ≥ -1`. The gauge is invertible, with inverse the gauge of `-θ`, so it identifies
the two kernels, and the gauged kernel has real dimension `k + 1`.

## Main results

* `JainFirst.DiscSobolev.gaugedDbarAddL_surjective`: for `-1 ≤ k`, a `C¹` phase `θ` and an
  essentially bounded real-linear zeroth-order term `A`, the operator `∂̄ + A` with gauged
  boundary condition is onto `Lᵖ`.
* `JainFirst.DiscSobolev.finrank_ker_gaugedDbarAddL_le`: its kernel has real dimension at most
  `(k + 1).toNat`.
* `JainFirst.DiscSobolev.finrank_ker_gaugedDbarAddL`: for `-1 ≤ k` the kernel has real dimension
  exactly `(k + 1).toNat`.
-/

public noncomputable section

open Complex MeasureTheory Metric Module Set TauCeti
open scoped ComplexConjugate ENNReal NNReal

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false

/-- The rotating line of Maslov index `k`, rotated by the phase `exp (i θ w)`. -/
def gaugedLine (θ : ℂ → ℝ) (k : ℤ) (w : Circle) : Submodule ℝ ℂ :=
  (rotatingLine k w).comap (LinearMap.mulLeft ℝ (cexp (-((θ w : ℂ) * I))))

/-- Membership in the gauged line: undoing the phase gives a point of the rotating line. -/
@[simp]
theorem mem_gaugedLine {θ : ℂ → ℝ} {k : ℤ} {w : Circle} {z : ℂ} :
    z ∈ gaugedLine θ k w ↔ cexp (-((θ w : ℂ) * I)) * z ∈ rotatingLine k w :=
  Iff.rfl

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] {θ : ℂ → ℝ}

/-- The phase factor `exp (i θ)`. -/
private def phase (θ : ℂ → ℝ) (z : ℂ) : ℂ := cexp ((θ z : ℂ) * I)

/-- The inverse phase factor `exp (-i θ)`. -/
private def phaseInv (θ : ℂ → ℝ) (z : ℂ) : ℂ := cexp (-((θ z : ℂ) * I))

private theorem phaseInv_mul_phase (z : ℂ) : phaseInv θ z * phase θ z = 1 := by
  rw [phaseInv, phase, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private theorem phase_mul_phaseInv (z : ℂ) : phase θ z * phaseInv θ z = 1 := by
  rw [mul_comm, phaseInv_mul_phase]

private theorem norm_phase (z : ℂ) : ‖phase θ z‖ = 1 := by
  rw [phase, Complex.norm_exp_ofReal_mul_I]

private theorem norm_phaseInv (z : ℂ) : ‖phaseInv θ z‖ = 1 := by
  rw [phaseInv, ← neg_mul, ← ofReal_neg, Complex.norm_exp_ofReal_mul_I]

private theorem contDiff_phase (hθ : ContDiff ℝ 1 θ) : ContDiff ℝ 1 (phase θ) :=
  (Complex.contDiff_exp (𝕜 := ℝ)).comp ((ofRealCLM.contDiff.comp hθ).mul contDiff_const)

private theorem continuous_phaseInv (hθ : ContDiff ℝ 1 θ) : Continuous (phaseInv θ) :=
  Complex.continuous_exp.comp ((continuous_ofReal.comp hθ.continuous).mul
    continuous_const).neg

/-- The coefficient `∂̄E / E` of the gauge. -/
private def phaseCoeff (θ : ℂ → ℝ) (z : ℂ) : ℂ :=
  phaseInv θ z * ((2 : ℂ)⁻¹ * (fderiv ℝ (phase θ) z 1 + I * fderiv ℝ (phase θ) z I))

private theorem continuous_phaseCoeff (hθ : ContDiff ℝ 1 θ) : Continuous (phaseCoeff θ) := by
  have hd := (contDiff_phase hθ).continuous_fderiv one_ne_zero
  have h1 : Continuous fun z ↦ fderiv ℝ (phase θ) z 1 :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp hd
  have hI : Continuous fun z ↦ fderiv ℝ (phase θ) z I :=
    (ContinuousLinearMap.apply ℝ ℂ I).continuous.comp hd
  exact (continuous_phaseInv hθ).mul (continuous_const.mul (h1.add (continuous_const.mul hI)))

private theorem fderiv_phase_mul (hθ : ContDiff ℝ 1 θ) (x y : ℂ) (a b : ℂ) :
    fderiv ℝ (fun w : ℂ × ℂ ↦ phase θ w.1 * w.2) (x, y) (a, b) =
      fderiv ℝ (phase θ) x a * y + phase θ x * b := by
  have hφ : HasFDerivAt (phase θ) (fderiv ℝ (phase θ) x) x :=
    ((contDiff_phase hθ).differentiable one_ne_zero x).hasFDerivAt
  have he := hφ.comp (x, y) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y)))
  have h' := he.mul (hasFDerivAt_snd (p := (x, y)))
  have h : HasFDerivAt (fun w : ℂ × ℂ ↦ phase θ w.1 * w.2) _ (x, y) := h'
  rw [h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Function.comp_apply]
  ring

variable (hp : 2 < p)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **Gauge transport.** Multiplication by the phase `exp (i θ)` preserves disc Sobolev fields and
conjugates `∂̄` to `∂̄ + ∂̄E / E`. -/
private theorem exists_gauge (hθ : ContDiff ℝ 1 θ) (u : DiscW1p ℂ p) :
    ∃ v : DiscW1p ℂ p,
      (∀ z : closedBall (0 : ℂ) 1, representativeL hp v z =
        phase θ z * representativeL hp u z) ∧
      valueL v =ᵐ[discMeasure] (fun z ↦ phase θ z * valueL u z) ∧
      dbarL v =ᵐ[discMeasure] fun z ↦ phase θ z * (dbarL u z + phaseCoeff θ z * valueL u z) := by
  have : IsFiniteMeasure discMeasure := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨g, hg, hga, hgr⟩ := exists_continuousOn_representative hp u
  have hgd : ContinuousOn g (disc : Set ℂ) := hg.mono ball_subset_closedBall
  have hm := disc.isOpen.measurableSet
  have hK := isCompact_closedBall (0 : ℂ) 1
  let G : ℂ × ℂ → ℂ := fun w ↦ phase θ w.1 * w.2
  have hG : ContDiff ℝ 1 G := ((contDiff_phase hθ).comp contDiff_fst).mul contDiff_snd
  have hgw : HasWeakFDerivOn volume disc g (derivativeL u) := (hasWeakFDerivOn u).congr_ae hga
  have hw := hgw.contDiffOn_comp_graph hgd isOpen_univ hG.contDiffOn (fun _ _ ↦ mem_univ _)
  set D : ℂ → ℂ →L[ℝ] ℂ := fun x ↦
    (fderiv ℝ G (x, g x)).comp ((ContinuousLinearMap.id ℝ ℂ).prod (derivativeL u x))
  -- integrability of the value and the derivative
  have hcv : ContinuousOn (fun z ↦ phase θ z * g z) (closedBall 0 1) :=
    (contDiff_phase hθ).continuous.continuousOn.mul hg
  have hv : MemLp (fun z ↦ G (z, g z)) p discMeasure :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hcv hK hm ball_subset_closedBall _
  have hcG : ContinuousOn (fun x ↦ fderiv ℝ G (x, g x)) (closedBall 0 1) :=
    (hG.continuous_fderiv one_ne_zero).comp_continuousOn (continuousOn_id.prodMk hg)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcG
  have hDm : AEStronglyMeasurable D discMeasure := by
    have h1 : AEStronglyMeasurable (fun x ↦ fderiv ℝ G (x, g x)) discMeasure :=
      (hcG.mono ball_subset_closedBall).aestronglyMeasurable hm
    have h2 : AEStronglyMeasurable
        (fun x ↦ (ContinuousLinearMap.id ℝ ℂ).prod (derivativeL u x)) discMeasure :=
      (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.prodMk (Lp.aestronglyMeasurable _))
    exact (ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) ℂ).continuous₂.comp_aestronglyMeasurable₂ h1 h2
  have hD : MemLp D p discMeasure := by
    refine MemLp.of_le (g := fun x ↦ M + M * ‖derivativeL u x‖)
      ((memLp_const M).add ((Lp.memLp (derivativeL u)).norm.const_mul M)) hDm ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    have hMx := hM x (ball_subset_closedBall hx)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hMx
    have hp1 : ‖(ContinuousLinearMap.id ℝ ℂ).prod (derivativeL u x)‖ ≤
        1 + ‖derivativeL u x‖ := by
      rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, max_le_iff]
      exact ⟨ContinuousLinearMap.norm_id_le.trans (le_add_of_nonneg_right (norm_nonneg _)),
        le_add_of_nonneg_left zero_le_one⟩
    calc
      ‖D x‖ ≤ ‖fderiv ℝ G (x, g x)‖ *
          ‖(ContinuousLinearMap.id ℝ ℂ).prod (derivativeL u x)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * (1 + ‖derivativeL u x‖) := mul_le_mul hMx hp1 (norm_nonneg _) hM0
      _ = M + M * ‖derivativeL u x‖ := by ring
      _ ≤ ‖M + M * ‖derivativeL u x‖‖ := Real.le_norm_self _
  obtain ⟨v, hva, hvd⟩ := exists_of_hasWeakFDerivOn hv hD hw
  refine ⟨v, fun z ↦ ?_, ?_, ?_⟩
  · rw [representativeL_eq_of_ae_eq hp v hcv hva z, hgr z]
  · filter_upwards [hva, hga] with z h1 h2
    rw [h1, h2]
  · filter_upwards [(hasWeakConjWirtingerDerivOn v).ae_eq
      ((hasWeakFDerivOn v).hasWeakConjWirtingerDerivOn),
      (hasWeakConjWirtingerDerivOn u).ae_eq ((hasWeakFDerivOn u).hasWeakConjWirtingerDerivOn),
      hvd, hga] with z h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    simp only [D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, G, fderiv_phase_mul hθ, smul_eq_mul, phaseCoeff]
    have hc := phase_mul_phaseInv (θ := θ) z
    linear_combination -(2 : ℂ)⁻¹ * g z *
      (fderiv ℝ (phase θ) z 1 + I * fderiv ℝ (phase θ) z I) * hc

/-- The pointwise conjugation `L ↦ ∂̄E / E + E⁻¹ L E` at `z`. -/
private def gaugeMap (θ : ℂ → ℝ) (q : ℂ × (ℂ →L[ℝ] ℂ)) : ℂ →L[ℝ] ℂ :=
  phaseCoeff θ q.1 • ContinuousLinearMap.id ℝ ℂ +
    phaseInv θ q.1 • q.2.comp (phase θ q.1 • ContinuousLinearMap.id ℝ ℂ)

private theorem continuous_gaugeMap (hθ : ContDiff ℝ 1 θ) : Continuous (gaugeMap θ) :=
  (((continuous_phaseCoeff hθ).comp continuous_fst).smul continuous_const).add
    (((continuous_phaseInv hθ).comp continuous_fst).smul (continuous_snd.clm_comp
      (((contDiff_phase hθ).continuous.comp continuous_fst).smul continuous_const)))

/-- The transformed zeroth-order term `∂̄E / E + E⁻¹ A E`. -/
private def gaugeCoeff (θ : ℂ → ℝ) (A : DiscLp (ℂ →L[ℝ] ℂ) ∞) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  gaugeMap θ (z, A z)

private theorem gaugeCoeff_apply (A : DiscLp (ℂ →L[ℝ] ℂ) ∞) (z x : ℂ) :
    gaugeCoeff θ A z x = phaseCoeff θ z * x + phaseInv θ z * A z (phase θ z * x) := by
  simp only [gaugeCoeff, gaugeMap, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]

set_option maxHeartbeats 400000 in
private theorem memLp_gaugeCoeff (hθ : ContDiff ℝ 1 θ) (A : DiscLp (ℂ →L[ℝ] ℂ) ∞) :
    MemLp (gaugeCoeff θ A) ∞ discMeasure := by
  have : IsFiniteMeasure discMeasure := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (continuous_phaseCoeff hθ).continuousOn
  have hm' : AEStronglyMeasurable (fun z ↦ gaugeMap θ (z, A z)) discMeasure :=
    (continuous_gaugeMap hθ).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk (Lp.aestronglyMeasurable A))
  have hm : AEStronglyMeasurable (gaugeCoeff θ A) discMeasure := hm'
  refine MemLp.of_le (g := fun z ↦ M + ‖A z‖)
    ((memLp_const M).add (Lp.memLp A).norm) hm ?_
  filter_upwards [ae_restrict_mem disc.isOpen.measurableSet] with z hz
  have hMz := hM z (ball_subset_closedBall hz)
  have hid := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℂ)
  have hph : ‖phase θ z • ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := by
    rw [norm_smul, norm_phase, one_mul]
    exact hid
  calc
    ‖gaugeCoeff θ A z‖ = ‖phaseCoeff θ z • ContinuousLinearMap.id ℝ ℂ +
        phaseInv θ z • (A z).comp (phase θ z • ContinuousLinearMap.id ℝ ℂ)‖ := rfl
    _ ≤ ‖phaseCoeff θ z • ContinuousLinearMap.id ℝ ℂ‖ +
        ‖phaseInv θ z • (A z).comp (phase θ z • ContinuousLinearMap.id ℝ ℂ)‖ :=
      norm_add_le _ _
    _ ≤ M + ‖A z‖ := by
      refine add_le_add ?_ ?_
      · rw [norm_smul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hid).trans hMz
      · rw [norm_smul, norm_phaseInv, one_mul]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) hph)
    _ ≤ ‖M + ‖A z‖‖ := Real.le_norm_self _

omit [Fact (1 ≤ (p : ℝ≥0∞))] in
private theorem eq_of_value_ae [Fact (1 ≤ (p : ℝ≥0∞))] {v₁ v₂ : DiscW1p ℂ p} {f : ℂ → ℂ}
    (h₁ : valueL v₁ =ᵐ[discMeasure] f) (h₂ : valueL v₂ =ᵐ[discMeasure] f) : v₁ = v₂ :=
  valueL_injective (Lp.ext (h₁.trans h₂.symm))

private theorem value_add {a b u w : DiscW1p ℂ p}
    (ha : valueL a =ᵐ[discMeasure] fun z ↦ phase θ z * valueL u z)
    (hb : valueL b =ᵐ[discMeasure] fun z ↦ phase θ z * valueL w z) :
    valueL (a + b) =ᵐ[discMeasure] fun z ↦ phase θ z * valueL (u + w) z := by
  filter_upwards [ha, hb, Lp.coeFn_add (valueL a) (valueL b),
    Lp.coeFn_add (valueL u) (valueL w)] with z h1 h2 h3 h4
  rw [map_add, h3, Pi.add_apply, h1, h2, map_add, h4, Pi.add_apply, mul_add]

private theorem value_smul (c : ℝ) {a u : DiscW1p ℂ p}
    (ha : valueL a =ᵐ[discMeasure] fun z ↦ phase θ z * valueL u z) :
    valueL (c • a) =ᵐ[discMeasure] fun z ↦ phase θ z * valueL (c • u) z := by
  filter_upwards [ha, Lp.coeFn_smul c (valueL a), Lp.coeFn_smul c (valueL u)] with z h1 h2 h3
  rw [map_smul, h2, Pi.smul_apply, h1, map_smul, h3, Pi.smul_apply, Complex.real_smul,
    Complex.real_smul]
  ring

/-- Multiplication by the phase `exp (i θ)` as a real-linear map of disc Sobolev spaces. -/
private def gaugeL (hθ : ContDiff ℝ 1 θ) : DiscW1p ℂ p →ₗ[ℝ] DiscW1p ℂ p where
  toFun u := (exists_gauge hp hθ u).choose
  map_add' u w := eq_of_value_ae (exists_gauge hp hθ (u + w)).choose_spec.2.1
    (value_add (exists_gauge hp hθ u).choose_spec.2.1 (exists_gauge hp hθ w).choose_spec.2.1)
  map_smul' c u := eq_of_value_ae (exists_gauge hp hθ (c • u)).choose_spec.2.1
    (value_smul c (exists_gauge hp hθ u).choose_spec.2.1)

private theorem gaugeL_rep (hθ : ContDiff ℝ 1 θ) (u : DiscW1p ℂ p) (z : closedBall (0 : ℂ) 1) :
    representativeL hp (gaugeL hp hθ u) z = phase θ z * representativeL hp u z :=
  (exists_gauge hp hθ u).choose_spec.1 z

private theorem gaugeL_value (hθ : ContDiff ℝ 1 θ) (u : DiscW1p ℂ p) :
    valueL (gaugeL hp hθ u) =ᵐ[discMeasure] fun z ↦ phase θ z * valueL u z :=
  (exists_gauge hp hθ u).choose_spec.2.1

/-- The gauge conjugates `∂̄ + A` to `∂̄ + A'`, with `A' = ∂̄E / E + E⁻¹ A E`. -/
private theorem gaugeL_dbarAdd (hθ : ContDiff ℝ 1 θ) (A : DiscLp (ℂ →L[ℝ] ℂ) ∞)
    (u : DiscW1p ℂ p) :
    ∀ᵐ z ∂discMeasure, dbarL (gaugeL hp hθ u) z + A z (valueL (gaugeL hp hθ u) z) =
      phase θ z * (dbarL u z + gaugeCoeff θ A z (valueL u z)) := by
  filter_upwards [gaugeL_value hp hθ u, (exists_gauge hp hθ u).choose_spec.2.2] with z h1 h2
  change dbarL (exists_gauge hp hθ u).choose z + _ = _
  rw [h2, h1, gaugeCoeff_apply]
  have hc := phase_mul_phaseInv (θ := θ) z
  linear_combination -(A z (phase θ z * valueL u z)) * hc

/-- The gauge carries the rotating trace condition to the gauged one. -/
private theorem gaugeL_mem (hθ : ContDiff ℝ 1 θ) {k : ℤ} {u : DiscW1p ℂ p}
    (hu : u ∈ RotatingW1p hp k) : gaugeL hp hθ u ∈ boundarySubmodule hp id (gaugedLine θ k) := by
  refine (mem_boundarySubmodule hp id (gaugedLine θ k)).2 fun w ↦ ?_
  have h := (mem_boundarySubmodule hp id (rotatingLine k)).1 hu w
  rw [gaugeL_rep, mem_gaugedLine]
  convert h using 1
  change phaseInv θ (w : ℂ) * (phase θ (w : ℂ) * _) = _
  rw [← mul_assoc, phaseInv_mul_phase, one_mul]

private theorem phase_neg (z : ℂ) : phase (fun x ↦ -θ x) z = phaseInv θ z := by
  simp only [phase, phaseInv, ofReal_neg, neg_mul]

/-- The inverse gauge carries the gauged trace condition back to the rotating one. -/
private theorem gaugeL_neg_mem (hθ : ContDiff ℝ 1 θ) {k : ℤ} {v : DiscW1p ℂ p}
    (hv : v ∈ boundarySubmodule hp id (gaugedLine θ k)) :
    gaugeL hp hθ.neg v ∈ RotatingW1p hp k := by
  refine (mem_boundarySubmodule hp id (rotatingLine k)).2 fun w ↦ ?_
  have h := (mem_boundarySubmodule hp id (gaugedLine θ k)).1 hv w
  rw [mem_gaugedLine] at h
  rw [gaugeL_rep, phase_neg]
  exact h

/-- The two gauges are inverse to each other. -/
private theorem gaugeL_gaugeL_neg (hθ : ContDiff ℝ 1 θ) (v : DiscW1p ℂ p) :
    gaugeL hp hθ (gaugeL hp hθ.neg v) = v := by
  apply valueL_injective
  apply Lp.ext
  filter_upwards [gaugeL_value hp hθ (gaugeL hp hθ.neg v), gaugeL_value hp hθ.neg v]
    with z h1 h2
  rw [h1, h2, phase_neg, ← mul_assoc, phase_mul_phaseInv, one_mul]

private theorem eq_zero_of_gaugeL_eq_zero (hθ : ContDiff ℝ 1 θ) {u : DiscW1p ℂ p}
    (hu : gaugeL hp hθ u = 0) : u = 0 := by
  have h := gaugeL_value hp hθ u
  rw [hu, map_zero] at h
  refine valueL_injective (Lp.ext ?_)
  rw [map_zero]
  filter_upwards [h, Lp.coeFn_zero ℂ (p : ℝ≥0∞) discMeasure] with z h1 h2
  rw [h2, Pi.zero_apply] at h1 ⊢
  exact (mul_eq_zero.1 h1.symm).resolve_left (Complex.exp_ne_zero _)

/-- Kernel elements solve the equation almost everywhere. -/
private theorem ae_eq_zero_of_dbarAdd {Λ : Circle → Submodule ℝ ℂ} {A : DiscLp (ℂ →L[ℝ] ℂ) ∞}
    (u : boundarySubmodule hp id Λ) (hu : boundaryDbarAddL hp id Λ A u = 0) :
    ∀ᵐ z ∂discMeasure, dbarL u.1 z + A z (valueL u.1 z) = 0 := by
  filter_upwards [boundaryDbarAddL_ae hp id Λ A u,
    Lp.coeFn_zero ℂ (p : ℝ≥0∞) discMeasure] with z hz hz0
  rw [← hz, hu, hz0]
  rfl

/-- Solutions of the equation almost everywhere are kernel elements. -/
private theorem dbarAdd_eq_zero_of_ae {Λ : Circle → Submodule ℝ ℂ} {A : DiscLp (ℂ →L[ℝ] ℂ) ∞}
    (u : boundarySubmodule hp id Λ)
    (hu : ∀ᵐ z ∂discMeasure, dbarL u.1 z + A z (valueL u.1 z) = 0) :
    boundaryDbarAddL hp id Λ A u = 0 := by
  apply Lp.ext
  filter_upwards [boundaryDbarAddL_ae hp id Λ A u, Lp.coeFn_zero ℂ (p : ℝ≥0∞) discMeasure, hu]
    with z hz hz0 hu
  rw [hz, hz0, hu]
  rfl

/-- The gauge maps solutions of the conjugated rotating problem to gauged kernel elements. -/
private theorem gaugeL_mem_ker (hθ : ContDiff ℝ 1 θ) {k : ℤ} (A : DiscLp (ℂ →L[ℝ] ℂ) ∞)
    {u : DiscW1p ℂ p} (hub : u ∈ RotatingW1p hp k)
    (hu : ∀ᵐ z ∂discMeasure, dbarL u z + gaugeCoeff θ A z (valueL u z) = 0) :
    boundaryDbarAddL hp id (gaugedLine θ k) A ⟨gaugeL hp hθ u, gaugeL_mem hp hθ hub⟩ = 0 := by
  refine dbarAdd_eq_zero_of_ae hp _ ?_
  filter_upwards [gaugeL_dbarAdd hp hθ A u, hu] with z h1 h2
  rw [h1, h2, mul_zero]

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **Gauge reduction of rank-one regularity.** Let `θ` be a `C¹` phase on the plane and
`-1 ≤ k`. For every essentially bounded real-linear zeroth-order term `A`, the disc
Cauchy–Riemann operator `∂̄ + A` with boundary values on the gauged lines
`exp (i θ w) · w ^ (k / 2) ℝ` is onto `Lᵖ`. -/
theorem gaugedDbarAddL_surjective (hθ : ContDiff ℝ 1 θ) {k : ℤ} (hk : -1 ≤ k)
    (A : DiscLp (ℂ →L[ℝ] ℂ) ∞) :
    Function.Surjective (boundaryDbarAddL hp id (gaugedLine θ k) A) := by
  intro f
  have : IsFiniteMeasure discMeasure := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hA' := memLp_gaugeCoeff hθ A
  have hf : MemLp (fun z ↦ phaseInv θ z * f z) p discMeasure :=
    MemLp.of_le (Lp.memLp f)
      ((continuous_phaseInv hθ).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (Filter.Eventually.of_forall fun z ↦ by rw [norm_mul, norm_phaseInv, one_mul])
  obtain ⟨u, hu⟩ := rotatingDbarAddL_surjective hp (hA'.toLp _) hk (hf.toLp _)
  refine ⟨⟨gaugeL hp hθ u.1, gaugeL_mem hp hθ u.2⟩, Lp.ext ?_⟩
  filter_upwards [boundaryDbarAddL_ae hp id (gaugedLine θ k) A ⟨_, gaugeL_mem hp hθ u.2⟩,
    boundaryDbarAddL_ae hp id (rotatingLine k) (hA'.toLp _) u, hA'.coeFn_toLp, hf.coeFn_toLp,
    gaugeL_dbarAdd hp hθ A u.1] with z h1 h2 h3 h4 h5
  have hu' : dbarL u.1 z + gaugeCoeff θ A z (valueL u.1 z) = phaseInv θ z * f z := by
    have h := h2.symm.trans ((congrArg (fun F : DiscLp ℂ p ↦ F z) hu).trans h4)
    rwa [h3] at h
  rw [h1]
  change dbarL (gaugeL hp hθ u.1) z + A z (valueL (gaugeL hp hθ u.1) z) = f z
  rw [h5, hu', ← mul_assoc, phase_mul_phaseInv, one_mul]

private theorem ae_gaugeCoeff {A A' : DiscLp (ℂ →L[ℝ] ℂ) ∞}
    (hA' : A' =ᵐ[discMeasure] gaugeCoeff θ A) {u : DiscW1p ℂ p}
    (hu : ∀ᵐ z ∂discMeasure, dbarL u z + A' z (valueL u z) = 0) :
    ∀ᵐ z ∂discMeasure, dbarL u z + gaugeCoeff θ A z (valueL u z) = 0 := by
  filter_upwards [hu, hA'] with z h1 h2
  rwa [h2] at h1

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The gauge identifies the kernel of the conjugated rotating operator with the kernel of the
gauged operator. -/
private theorem exists_kernelEquiv (hθ : ContDiff ℝ 1 θ) (k : ℤ) (A : DiscLp (ℂ →L[ℝ] ℂ) ∞) :
    ∃ A' : DiscLp (ℂ →L[ℝ] ℂ) ∞,
      Nonempty (LinearMap.ker (boundaryDbarAddL hp id (rotatingLine k) A').toLinearMap ≃ₗ[ℝ]
        LinearMap.ker (boundaryDbarAddL hp id (gaugedLine θ k) A).toLinearMap) := by
  obtain ⟨A', hA'⟩ : ∃ A' : DiscLp (ℂ →L[ℝ] ℂ) ∞, A' =ᵐ[discMeasure] gaugeCoeff θ A :=
    ⟨_, (memLp_gaugeCoeff hθ A).coeFn_toLp⟩
  -- kernel elements of the conjugated rotating operator solve the equation with `gaugeCoeff`
  have hsol (u : LinearMap.ker (boundaryDbarAddL hp id (rotatingLine k) A').toLinearMap) :
      ∀ᵐ z ∂discMeasure, dbarL u.1.1 z + gaugeCoeff θ A z (valueL u.1.1 z) = 0 := by
    have hu0 : boundaryDbarAddL hp id (rotatingLine k) A' u.1 = 0 := u.2
    exact ae_gaugeCoeff hA' (ae_eq_zero_of_dbarAdd hp u.1 hu0)
  let Φ : LinearMap.ker (boundaryDbarAddL hp id (rotatingLine k) A').toLinearMap →ₗ[ℝ]
      LinearMap.ker (boundaryDbarAddL hp id (gaugedLine θ k) A).toLinearMap :=
    { toFun u := ⟨⟨gaugeL hp hθ u.1.1, gaugeL_mem hp hθ u.1.2⟩,
        gaugeL_mem_ker hp hθ A u.1.2 (hsol u)⟩
      map_add' u w := Subtype.ext (Subtype.ext (map_add (gaugeL hp hθ) u.1.1 w.1.1))
      map_smul' c u := Subtype.ext (Subtype.ext (map_smul (gaugeL hp hθ) c u.1.1)) }
  refine ⟨A', ⟨LinearEquiv.ofBijective Φ ⟨fun u₁ u₂ h ↦ ?_, fun v ↦ ?_⟩⟩⟩
  · have h' : gaugeL hp hθ (u₁.1.1 - u₂.1.1) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 (congrArg (fun x ↦ x.1.1) h)
    exact Subtype.ext (Subtype.ext (sub_eq_zero.1 (eq_zero_of_gaugeL_eq_zero hp hθ h')))
  · have hv0' : boundaryDbarAddL hp id (gaugedLine θ k) A v.1 = 0 := v.2
    have hv0 := ae_eq_zero_of_dbarAdd hp v.1 hv0'
    let u := gaugeL hp hθ.neg v.1.1
    have hub : u ∈ RotatingW1p hp k := gaugeL_neg_mem hp hθ v.1.2
    have hgu : gaugeL hp hθ u = v.1.1 := gaugeL_gaugeL_neg hp hθ v.1.1
    have hker : boundaryDbarAddL hp id (rotatingLine k) A' ⟨u, hub⟩ = 0 := by
      refine dbarAdd_eq_zero_of_ae hp _ ?_
      filter_upwards [hv0, hA', gaugeL_dbarAdd hp hθ A u] with z h1 h2 h3
      rw [h2]
      rw [hgu, h1] at h3
      have hc := phase_mul_phaseInv (θ := θ) z
      linear_combination -(phaseInv θ z) * h3 - (dbarL u z + gaugeCoeff θ A z (valueL u z)) * hc
    exact ⟨⟨⟨u, hub⟩, hker⟩, Subtype.ext (Subtype.ext hgu)⟩

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **Kernel bound for gauged lines.** The kernel of `∂̄ + A` with gauged boundary condition of
twist `k` has real dimension at most `max (k + 1) 0`. -/
theorem finrank_ker_gaugedDbarAddL_le (hθ : ContDiff ℝ 1 θ) (k : ℤ)
    (A : DiscLp (ℂ →L[ℝ] ℂ) ∞) :
    finrank ℝ (LinearMap.ker (boundaryDbarAddL hp id (gaugedLine θ k) A).toLinearMap) ≤
      (k + 1).toNat := by
  obtain ⟨A', ⟨e⟩⟩ := exists_kernelEquiv hp hθ k A
  rw [← e.finrank_eq]
  exact finrank_ker_rotatingDbarAddL_le hp k A'

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **Kernel dimension for gauged lines.** For `-1 ≤ k` the kernel of `∂̄ + A` with gauged
boundary condition has real dimension exactly `k + 1`. -/
theorem finrank_ker_gaugedDbarAddL (hθ : ContDiff ℝ 1 θ) {k : ℤ} (hk : -1 ≤ k)
    (A : DiscLp (ℂ →L[ℝ] ℂ) ∞) :
    finrank ℝ (LinearMap.ker (boundaryDbarAddL hp id (gaugedLine θ k) A).toLinearMap) =
      (k + 1).toNat := by
  obtain ⟨A', ⟨e⟩⟩ := exists_kernelEquiv hp hθ k A
  rw [← e.finrank_eq]
  exact finrank_ker_rotatingDbarAddL hp A' hk

end JainFirst.DiscSobolev
