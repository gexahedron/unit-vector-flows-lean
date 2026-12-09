module

public import JainFirst.DiscSplit
public import JainFirst.EquatorTorusDisc
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# The split disc operator at an equator hemisphere

The tangent to the unit circle is the real span of its counterclockwise
velocity. Multiplying the fibre by a constant sends the boundary lines
of the standard hemisphere to the rotating line of index two. The same
normalization gives the constant line of index zero in every constant
factor. The rotating-line Fredholm theorem gives surjectivity of the
split operator.
-/

public noncomputable section

open Complex Set TauCeti
open scoped ComplexConjugate ENNReal Manifold NNReal

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

/-- The tangent to the unit circle in its complex coordinate. -/
def equatorTangentLine (w : Circle) : Submodule ℝ ℂ := ℝ ∙ (Complex.I * (w : ℂ))

/-- The real derivative of the circle embedding has the stated tangent image. -/
theorem range_mfderiv_circleVal (w : Circle) :
    (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun c : Circle ↦ (c : ℂ)) w).toLinearMap.range =
      equatorTangentLine w := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp [Complex.finrank_real_complex]⟩
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 (fun c : Circle ↦ (c : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  have hd := hcoe.mdifferentiableAt one_ne_zero (x := Circle.exp t)
  have h := toSpanSingleton_deriv_comp_circleExp
    (f := fun c : Circle ↦ (c : ℂ)) hd
  have h' := congrArg (fun A : ℝ →L[ℝ] ℂ ↦ A.toLinearMap.range) h
  change (LinearMap.toSpanSingleton ℝ ℂ _).range =
    ((mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun c : Circle ↦ (c : ℂ)) (Circle.exp t)).toLinearMap.comp
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t).toLinearMap).range at h'
  have htop : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t).toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.2 (surjective_mfderiv_circleExp t)
  rw [LinearMap.range_comp_of_range_eq_top _ htop] at h'
  have hvel : deriv ((fun c : Circle ↦ (c : ℂ)) ∘ Circle.exp) t = Complex.I * (Circle.exp t : ℂ) :=
    (hasDerivAt_coe_circleExp t).deriv
  rw [hvel] at h'
  exact h'.symm.trans (LinearMap.range_toSpanSingleton _)

namespace DiscSobolev

private theorem span_unit_eq_twisted_reality (w : Circle) (v : ℂ) :
    v ∈ (ℝ ∙ (w : ℂ)) ↔ v = (w : ℂ)^2 * conj v := by
  have hw : (w : ℂ) * conj (w : ℂ) = 1 := by
    simp [Complex.mul_conj']
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    rw [Complex.real_smul, map_mul, conj_ofReal, pow_two]
    calc
      (r : ℂ) * (w : ℂ) = (r : ℂ) * (w : ℂ) * ((w : ℂ) * conj (w : ℂ)) := by
        rw [hw, mul_one]
      _ = _ := by ring
  · intro h
    let a := v * conj (w : ℂ)
    have ha : conj a = a := by
      simp only [a, map_mul, starRingEnd_self_apply]
      calc
        conj v * (w : ℂ) = (conj v * (w : ℂ)) * ((w : ℂ) * conj (w : ℂ)) := by rw [hw, mul_one]
        _ = ((w : ℂ)^2 * conj v) * conj (w : ℂ) := by ring
        _ = a := by rw [← h]
    refine ⟨a.re, ?_⟩
    rw [Complex.real_smul, Complex.conj_eq_iff_re.1 ha]
    change (v * conj (w : ℂ)) * (w : ℂ) = v
    rw [mul_assoc, mul_comm (conj (w : ℂ)) (w : ℂ), hw, mul_one]

/-- The real radial lines at boundary points are the rotating lines of partial index two. -/
theorem rotatingLine_two_eq_span (w : Circle) : rotatingLine 2 w = ℝ ∙ (w : ℂ) := by
  ext v
  simpa only [mem_rotatingLine, zpow_ofNat] using (span_unit_eq_twisted_reality w v).symm

/-- The constant real line has partial index zero. -/
theorem rotatingLine_zero_eq_span (w : Circle) : rotatingLine 0 w = ℝ ∙ (1 : ℂ) := by
  ext v
  simpa only [mem_rotatingLine, zpow_zero, one_mul, Circle.coe_one, one_pow] using
    (span_unit_eq_twisted_reality (1 : Circle) v).symm

/-- Rotate a circle tangent frame by the inverse of its constant phase. -/
def undoCirclePhase (c : Circle) : ℂ →ₗ[ℝ] ℂ :=
  (LinearMap.lsmul ℂ ℂ (Complex.I * (c : ℂ))⁻¹).restrictScalars ℝ

/-- A standard hemisphere's boundary tangent line, in the chart frame with its constant
phase removed, is the rotating line of index two. -/
theorem equatorTangentLine_standard_normalized (c w : Circle) :
    (equatorTangentLine (c * w)).map (undoCirclePhase c) = rotatingLine 2 w := by
  rw [equatorTangentLine, Submodule.map_span, image_singleton, rotatingLine_two_eq_span]
  apply congrArg (fun z : ℂ ↦ ℝ ∙ z)
  change (Complex.I * (c : ℂ))⁻¹ * (Complex.I * ((c * w : Circle) : ℂ)) = (w : ℂ)
  rw [Circle.coe_mul, ← mul_assoc (Complex.I) (c : ℂ), ← mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero c)), one_mul]

/-- A constant factor gives the real line of index zero in the phase-normalized chart. -/
theorem equatorTangentLine_const_normalized (c w : Circle) :
    (equatorTangentLine c).map (undoCirclePhase c) = rotatingLine 0 w := by
  rw [equatorTangentLine, Submodule.map_span, image_singleton, rotatingLine_zero_eq_span]
  apply congrArg (fun z : ℂ ↦ ℝ ∙ z)
  change (Complex.I * (c : ℂ))⁻¹ * (Complex.I * (c : ℂ)) = 1
  exact inv_mul_cancel₀ (mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero c))

/-- The holomorphic multiplier normalizing a Blaschke boundary line is nonzero on
the closed disc. -/
theorem blaschkeBoundaryMultiplier_ne_zero (a : Complex.UnitDisc) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : (1 - conj (a : ℂ) * z)^2 ≠ 0 :=
  pow_ne_zero _ (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz a.norm_lt_one)

/-- After removing the constant phase, multiplication by the square of the Blaschke
denominator takes the varying boundary line to the index-two rotating line. -/
theorem map_blaschkeBoundaryLine (a : Complex.UnitDisc) (w : Circle) :
    (ℝ ∙ blaschkeFactor (a : ℂ) (w : ℂ)).map
      ((LinearMap.lsmul ℂ ℂ ((1 - conj (a : ℂ) * (w : ℂ))^2)).restrictScalars ℝ) =
      rotatingLine 2 w := by
  rw [Submodule.map_span, image_singleton, rotatingLine_two_eq_span]
  let d := 1 - conj (a : ℂ) * (w : ℂ)
  change (ℝ ∙ (d^2 * blaschkeFactor (a : ℂ) (w : ℂ))) = ℝ ∙ (w : ℂ)
  have hd : d ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one w.norm_coe.le a.norm_lt_one
  have hw : (w : ℂ) * conj (w : ℂ) = 1 := by
    simp [Complex.mul_conj', w.norm_coe]
  have h : (w : ℂ) * conj d = (w : ℂ) - (a : ℂ) := by
    dsimp only [d]
    rw [map_sub, map_one, map_mul, starRingEnd_self_apply]
    linear_combination -(a : ℂ) * hw
  rw [blaschkeFactor_eq_div a.norm_lt_one.le hd, ← h]
  have he : d ^ 2 * ((w : ℂ) * conj d / d) = ‖d‖ ^ 2 • (w : ℂ) := by
    rw [Complex.real_smul, Complex.ofReal_pow, ← Complex.mul_conj']
    field_simp
  rw [he]
  exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 (pow_ne_zero _
    (norm_ne_zero_iff.2 hd))) (w : ℂ)

/-- The partial index of each factor in a hemisphere representative. -/
def hemispherePartialIndex {n : ℕ} (i j : Fin n) : ℤ := if j = i then 2 else 0

/-- Every factor has partial index in the surjective range. -/
theorem neg_one_le_hemispherePartialIndex {n : ℕ} (i j : Fin n) :
    -1 ≤ hemispherePartialIndex i j := by
  unfold hemispherePartialIndex
  split_ifs <;> norm_num

/-- The sum of the partial indices is the Maslov index two. -/
theorem sum_hemispherePartialIndex {n : ℕ} (i : Fin n) :
    ∑ j : Fin n, hemispherePartialIndex i j = 2 := by
  rw [Finset.sum_eq_single i]
  · simp [hemispherePartialIndex]
  · intro j _ hj
    simp [hemispherePartialIndex, hj]
  · simp

/-- In each standard-disc coordinate chart, the actual tangent is the indicated
rotating line after removing the constant phase. -/
theorem standardThrough_normalized_tangent {n : ℕ} (v : Fin n × Bool) (p : Fin n → Circle)
    (j : Fin n) (w : Circle) :
    let c : Circle := if j = v.1 ∧ v.2 = true then (p j)⁻¹ else p j
    let t : Circle := if j = v.1 then c * w else c
    ∃ b : Bool,
      hemisphereChart b (EquatorTorusDisc.standardThrough v p j (w : ℂ)) = (t : ℂ) ∧
      ((mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun x : Circle ↦ (x : ℂ)) t).toLinearMap.range).map
        (undoCirclePhase c) = rotatingLine (hemispherePartialIndex v.1 j) w := by
  dsimp only
  by_cases h : j = v.1
  · refine ⟨v.2, ?_, ?_⟩
    · simp only [EquatorTorusDisc.standardThrough, h, ite_true, true_and, Circle.coe_mul,
        EquatorDisc.standard_apply, hemisphereChart_apply_symm]
    · simp only [h, ite_true, true_and, hemispherePartialIndex, range_mfderiv_circleVal]
      exact equatorTangentLine_standard_normalized _ w
  · refine ⟨false, ?_, ?_⟩
    · simp [EquatorTorusDisc.standardThrough, h, EquatorDisc.const, hemisphereChart]
    · simp only [h, ite_false, false_and, hemispherePartialIndex, range_mfderiv_circleVal]
      exact equatorTangentLine_const_normalized _ w

/-- Every parametrized hemisphere disc admits holomorphic factor frames in which
its boundary tangent lines are the specified rotating lines. The frame is read
in a hemisphere chart and multiplied by a nonvanishing holomorphic scalar. -/
theorem exists_rotatingBoundaryFrame {n : ℕ} (u : EquatorTorusDisc n) (v : Fin n × Bool)
    (hu : u.relClass = hemisphereClass v) (j : Fin n) :
    ∃ (b : Bool) (g : ℂ → ℂ), Differentiable ℂ g ∧
      (∀ z ∈ Metric.closedBall 0 1, g z ≠ 0) ∧
      (∀ z ∈ Metric.closedBall 0 1, u j z ∈ (hemisphereChart b).source) ∧
      ∀ w : Circle, ∃ c : Circle, hemisphereChart b (u j (w : ℂ)) = (c : ℂ) ∧
        (equatorTangentLine c).map ((LinearMap.lsmul ℂ ℂ (g w)).restrictScalars ℝ) =
          rotatingLine (hemispherePartialIndex v.1 j) w := by
  obtain ⟨ha, hc⟩ := u.exists_coordinate_normalForm v hu
  by_cases hj : j = v.1
  · subst j
    obtain ⟨c, a, ha⟩ := ha
    let D (z : ℂ) := (1 - conj (a : ℂ) * z)^2
    let g (z : ℂ) := D z * (Complex.I * (c : ℂ))⁻¹
    have hg : Differentiable ℂ g := by
      dsimp only [g, D]
      fun_prop
    refine ⟨v.2, g, hg, ?_, ?_, ?_⟩
    · intro z hz
      exact mul_ne_zero (blaschkeBoundaryMultiplier_ne_zero a (mem_closedBall_zero_iff.1 hz))
        (inv_ne_zero (mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero c)))
    · intro z hz
      rw [ha hz, Function.comp_apply, EquatorDisc.standard_apply, hemisphereChart_source,
        mem_compl_iff, mem_singleton_iff]
      exact hemisphereChart_symm_ne_opposite _ _
    · intro w
      let t : Circle := ⟨blaschkeFactor (a : ℂ) (w : ℂ), mem_sphere_zero_iff_norm.2
        (norm_blaschkeFactor_eq_one a.norm_lt_one.le w.norm_coe)⟩
      refine ⟨c * t, ?_, ?_⟩
      · rw [ha (Metric.sphere_subset_closedBall w.property), Function.comp_apply,
          EquatorDisc.standard_apply, hemisphereChart_apply_symm]
        exact (Circle.coe_mul c t).symm
      · let m := (LinearMap.lsmul ℂ ℂ (D w)).restrictScalars ℝ
        have hm : (LinearMap.lsmul ℂ ℂ (g w)).restrictScalars ℝ =
            m.comp (undoCirclePhase c) := by
          apply LinearMap.ext
          intro z
          exact mul_assoc _ _ _
        rw [hm, Submodule.map_comp, equatorTangentLine_standard_normalized,
          rotatingLine_two_eq_span, hemispherePartialIndex, ite_eq_left rfl]
        exact map_blaschkeBoundaryLine a w
  · obtain ⟨c, hc⟩ := hc j hj
    refine ⟨false, fun _ ↦ (Complex.I * (c : ℂ))⁻¹, differentiable_const _, ?_, ?_, ?_⟩
    · exact fun _ _ ↦ inv_ne_zero (mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero c))
    · intro z hz
      rw [hc hz, hemisphereChart_source, mem_compl_iff, mem_singleton_iff]
      exact OnePoint.coe_ne_infty (c : ℂ)
    · intro w
      refine ⟨c, ?_, ?_⟩
      · rw [hc (Metric.sphere_subset_closedBall w.property)]
        exact OnePoint.affineChart_coe _
      · rw [hemispherePartialIndex, ite_eq_right hj]
        exact equatorTangentLine_const_normalized c w

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)

/-- Each scalar kernel has real dimension three in the active factor and one otherwise. -/
theorem finrank_hemisphereFactorKernel {n : ℕ} (i j : Fin n) :
    Module.finrank ℝ (LinearMap.ker
      (rotatingDbarL hp (hemispherePartialIndex i j)).toLinearMap) =
      if j = i then 3 else 1 := by
  rw [finrank_rotatingDbarKernel, hemispherePartialIndex]
  split_ifs <;> rfl

/-- Each scalar factor is Fredholm, with real index its partial index plus one. -/
theorem hemisphereFactor_fredholm {n : ℕ} (i j : Fin n) :
    (rotatingDbarL hp (hemispherePartialIndex i j)).IsFredholm ∧
      (rotatingDbarL hp (hemispherePartialIndex i j)).index = hemispherePartialIndex i j + 1 :=
  rotatingDbarL_isFredholm_index_of_neg_one_le hp (neg_one_le_hemispherePartialIndex i j)

/-- The split linearized Cauchy–Riemann operator in the phase-normalized hemisphere charts. -/
def hemisphereSplitDbar {n : ℕ} (i : Fin n) :
    (∀ j : Fin n, RotatingW1p hp (hemispherePartialIndex i j)) →L[ℝ] (Fin n → DiscLp ℂ p) :=
  splitRotatingDbarL hp (hemispherePartialIndex i)

/-- The split linearized hemisphere operator is onto for every Sobolev exponent greater than two. -/
theorem hemisphereSplitDbar_surjective {n : ℕ} (i : Fin n) :
    Function.Surjective (hemisphereSplitDbar hp i) :=
  splitRotatingDbarL_surjective hp (hemispherePartialIndex i) (neg_one_le_hemispherePartialIndex i)

/-- In the vector-valued Sobolev graph the normalized hemisphere operator is
surjective and Fredholm, of real index `n + 2`. -/
theorem hemisphereBoundaryDbar_regular {n : ℕ} (i : Fin n) :
    Function.Surjective (splitBoundaryDbarL hp (hemispherePartialIndex i)) ∧
      (splitBoundaryDbarL hp (hemispherePartialIndex i)).IsFredholm ∧
      (splitBoundaryDbarL hp (hemispherePartialIndex i)).index = (n : ℤ) + 2 := by
  obtain ⟨hf, hi⟩ := splitBoundaryDbarL_isFredholm_index hp (hemispherePartialIndex i)
  exact ⟨splitBoundaryDbarL_surjective hp (hemispherePartialIndex i)
    (neg_one_le_hemispherePartialIndex i), hf,
    by simpa only [Fintype.card_fin, sum_hemispherePartialIndex] using hi⟩

end DiscSobolev

end JainFirst
