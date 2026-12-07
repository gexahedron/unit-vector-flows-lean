module

public import JainFirst.Unconditional.Extraction.StripGauge

/-!
# Native strip convergence, G2: Möbius analysis of the gauges

Blueprint action `collar-coverage--native-strip-convergence`.

The gauges of native convergence are Möbius maps (`Diffeomorph.exists_coe_eq_smul`). In the
upper half-plane coordinates of the unary domains (`upperGL`), a gauge `h` that sends three
distinct real points to real points is real (`exists_real_normalForm`: after division by `h 0 0`
its entries are real, by comparison with its complex conjugate, which agrees with it on three
points: `eq_scalar_of_fixes_three`). If moreover it sends `I` into the closed upper half plane,
its determinant is positive, and if its inverse sends `0` and `∞` to points converging to `0` and
`∞`, then (`exists_nearIdentity`) there are lengths `c m` and real `p m, q m → 0` with

  `(h m)⁻¹ * shiftGL (c m)` acting as `w ↦ (w + p m) / (q m * w + 1)`,

i.e. the gauge is the strip translation by `c m` followed by a Möbius map converging to the
identity. `nearId` collects the analysis of these maps (`tendstoUniformlyOn_nearId`,
`nearId_im_nonneg`).
-/

@[expose] public noncomputable section

open Complex Filter Function Matrix Metric Set Topology
open JainFirst.Floer JainFirst.Unconditional.Extraction

namespace JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### Three fixed points -/

/-- A Möbius matrix fixing three distinct finite points is scalar. -/
theorem eq_scalar_of_fixes_three {M : GL (Fin 2) ℂ} {x₁ x₂ x₃ : ℂ}
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (hf₁ : M • (x₁ : OnePoint ℂ) = x₁) (hf₂ : M • (x₂ : OnePoint ℂ) = x₂)
    (hf₃ : M • (x₃ : OnePoint ℂ) = x₃) :
    M 1 0 = 0 ∧ M 0 1 = 0 ∧ M 1 1 = M 0 0 := by
  have key : ∀ x : ℂ, M • (x : OnePoint ℂ) = x →
      M 1 0 * x ^ 2 + (M 1 1 - M 0 0) * x - M 0 1 = 0 := by
    intro x h
    rw [OnePoint.smul_some_eq_ite] at h
    split_ifs at h with hd
    · exact absurd h (OnePoint.infty_ne_coe x)
    · have h' := OnePoint.coe_injective h
      rw [div_eq_iff hd] at h'
      linear_combination -h'
  have e₁ := key x₁ hf₁
  have e₂ := key x₂ hf₂
  have e₃ := key x₃ hf₃
  have f₁ : M 1 0 * (x₁ + x₂) + (M 1 1 - M 0 0) = 0 := by
    have h := sub_ne_zero.2 h₁₂
    have : (x₁ - x₂) * (M 1 0 * (x₁ + x₂) + (M 1 1 - M 0 0)) = (x₁ - x₂) * 0 := by
      linear_combination e₁ - e₂
    exact mul_left_cancel₀ h this
  have f₂ : M 1 0 * (x₁ + x₃) + (M 1 1 - M 0 0) = 0 := by
    have h := sub_ne_zero.2 h₁₃
    have : (x₁ - x₃) * (M 1 0 * (x₁ + x₃) + (M 1 1 - M 0 0)) = (x₁ - x₃) * 0 := by
      linear_combination e₁ - e₃
    exact mul_left_cancel₀ h this
  have hc : M 1 0 = 0 := by
    have h := sub_ne_zero.2 h₂₃
    have : (x₂ - x₃) * M 1 0 = (x₂ - x₃) * 0 := by linear_combination f₁ - f₂
    exact mul_left_cancel₀ h this
  have hd : M 1 1 = M 0 0 := by
    have := f₁
    rw [hc, zero_mul, zero_add, sub_eq_zero] at this
    exact this
  refine ⟨hc, ?_, hd⟩
  have := e₁
  rw [hc, hd, sub_self, zero_mul, zero_mul, zero_add, zero_sub, neg_eq_zero] at this
  exact this

/-- A Möbius matrix sending three distinct real points to real points agrees with its complex
conjugate up to a scalar. -/
theorem exists_conj_eq_mul {h : GL (Fin 2) ℂ} {x₁ x₂ x₃ : ℝ}
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (hr₁ : ∃ y : ℝ, h • ((x₁ : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ))
    (hr₂ : ∃ y : ℝ, h • ((x₂ : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ))
    (hr₃ : ∃ y : ℝ, h • ((x₃ : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ)) :
    ∃ μ : ℂ, ∀ i j, starRingEnd ℂ (h i j) = μ * h i j := by
  set hb := Matrix.GeneralLinearGroup.map (starRingEnd ℂ) h with hbdef
  have hconj : ∀ x : ℝ, (∃ y : ℝ, h • ((x : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ)) →
      (h⁻¹ * hb) • ((x : ℂ) : OnePoint ℂ) = ((x : ℂ) : OnePoint ℂ) := by
    rintro x ⟨y, hy⟩
    have hm := OnePoint.map_smul (starRingEnd ℂ) h ((x : ℂ) : OnePoint ℂ)
    rw [hy, OnePoint.map_some, OnePoint.map_some, Complex.conj_ofReal, Complex.conj_ofReal] at hm
    rw [mul_smul, ← hm, ← hy, inv_smul_smul]
  have hM := eq_scalar_of_fixes_three (M := h⁻¹ * hb)
    (fun e ↦ h₁₂ (Complex.ofReal_injective e)) (fun e ↦ h₁₃ (Complex.ofReal_injective e))
    (fun e ↦ h₂₃ (Complex.ofReal_injective e)) (hconj x₁ hr₁) (hconj x₂ hr₂) (hconj x₃ hr₃)
  refine ⟨(h⁻¹ * hb) 0 0, fun i j ↦ ?_⟩
  have hprod : hb = h * (h⁻¹ * hb) := by group
  have hij : hb i j = ∑ k, h i k * (h⁻¹ * hb) k j := by
    conv_lhs => rw [hprod]
    rfl
  have hmap : hb i j = starRingEnd ℂ (h i j) := Matrix.GeneralLinearGroup.map_apply _ _ _ _
  rw [← hmap, hij, Fin.sum_univ_two]
  obtain ⟨h10, h01, h11⟩ := hM
  fin_cases j
  · simp [h10, mul_comm]
  · simp [h01, h11, mul_comm]

/-- **Realness.** A Möbius matrix sending three distinct real points to real points has real
ratios `h i j / h k l` to any nonzero entry. -/
theorem real_ratio {h : GL (Fin 2) ℂ} {k l : Fin 2} (hkl : h k l ≠ 0) {x₁ x₂ x₃ : ℝ}
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (hr₁ : ∃ y : ℝ, h • ((x₁ : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ))
    (hr₂ : ∃ y : ℝ, h • ((x₂ : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ))
    (hr₃ : ∃ y : ℝ, h • ((x₃ : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ)) (i j : Fin 2) :
    (((h i j / h k l).re : ℝ) : ℂ) = h i j / h k l := by
  obtain ⟨μ, hμ⟩ := exists_conj_eq_mul h₁₂ h₁₃ h₂₃ hr₁ hr₂ hr₃
  have hμ0 : μ ≠ 0 := by
    intro h0
    have := hμ k l
    rw [h0, zero_mul, map_eq_zero] at this
    exact hkl this
  rw [← Complex.conj_eq_iff_re, map_div₀, hμ, hμ]
  field_simp

/-- Some entry of an invertible matrix is nonzero. -/
theorem exists_entry_ne_zero (h : GL (Fin 2) ℂ) : ∃ k l : Fin 2, h k l ≠ 0 := by
  by_contra hall
  apply h.det_ne_zero
  have h' : ∀ k l : Fin 2, h k l = 0 := fun k l ↦ by
    by_contra hkl
    exact hall ⟨k, l, hkl⟩
  rw [Matrix.det_fin_two, h' 0 0, h' 0 1]
  ring

/-- **Realness, matrix form.** A Möbius matrix sending three distinct real points to real points
is a nonzero multiple of a real matrix. -/
theorem exists_real_matrix {h : GL (Fin 2) ℂ} {x₁ x₂ x₃ : ℝ}
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (hr₁ : ∃ y : ℝ, h • ((x₁ : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ))
    (hr₂ : ∃ y : ℝ, h • ((x₂ : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ))
    (hr₃ : ∃ y : ℝ, h • ((x₃ : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ)) :
    ∃ (e : ℂ) (R : Fin 2 → Fin 2 → ℝ), e ≠ 0 ∧ ∀ i j, h i j = R i j * e := by
  obtain ⟨k, l, hkl⟩ := exists_entry_ne_zero h
  refine ⟨h k l, fun i j ↦ (h i j / h k l).re, hkl, fun i j ↦ ?_⟩
  rw [real_ratio hkl h₁₂ h₁₃ h₂₃ hr₁ hr₂ hr₃ i j, div_mul_cancel₀ _ hkl]

/-- The action of a multiple of a real matrix. -/
theorem smul_coe_real {h : GL (Fin 2) ℂ} {e : ℂ} {R : Fin 2 → Fin 2 → ℝ} (he : e ≠ 0)
    (hR : ∀ i j, h i j = R i j * e) (ζ : ℂ) :
    h • (ζ : OnePoint ℂ) = if (R 1 0 : ℂ) * ζ + R 1 1 = 0 then OnePoint.infty else
      ((((R 0 0 : ℂ) * ζ + R 0 1) / ((R 1 0 : ℂ) * ζ + R 1 1) : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite, hR 0 0, hR 0 1, hR 1 0, hR 1 1]
  have hden : (R 1 0 : ℂ) * e * ζ + R 1 1 * e = e * ((R 1 0 : ℂ) * ζ + R 1 1) := by ring
  have hnum : (R 0 0 : ℂ) * e * ζ + R 0 1 * e = e * ((R 0 0 : ℂ) * ζ + R 0 1) := by ring
  rw [hden, hnum]
  by_cases hz : (R 1 0 : ℂ) * ζ + R 1 1 = 0
  · rw [ite_eq_left (by rw [hz, mul_zero]), ite_eq_left hz]
  · rw [ite_eq_right (mul_ne_zero he hz), ite_eq_right hz, mul_div_mul_left _ _ he]

theorem smul_infty_real {h : GL (Fin 2) ℂ} {e : ℂ} {R : Fin 2 → Fin 2 → ℝ} (he : e ≠ 0)
    (hR : ∀ i j, h i j = R i j * e) :
    h • (OnePoint.infty : OnePoint ℂ) = if (R 1 0 : ℂ) = 0 then OnePoint.infty else
      (((R 0 0 : ℂ) / R 1 0 : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_infty_eq_ite, hR 0 0, hR 1 0]
  by_cases hc : (R 1 0 : ℂ) = 0
  · rw [ite_eq_left (by rw [hc, zero_mul]), ite_eq_left hc]
  · rw [ite_eq_right (mul_ne_zero hc he), ite_eq_right hc, mul_div_mul_right _ _ he]

theorem real_det_ne_zero {h : GL (Fin 2) ℂ} {e : ℂ} {R : Fin 2 → Fin 2 → ℝ}
    (hR : ∀ i j, h i j = R i j * e) : R 0 0 * R 1 1 - R 0 1 * R 1 0 ≠ 0 := by
  intro h0
  apply h.det_ne_zero
  rw [Matrix.det_fin_two, hR 0 0, hR 0 1, hR 1 0, hR 1 1]
  have : ((R 0 0 * R 1 1 - R 0 1 * R 1 0 : ℝ) : ℂ) = 0 := by rw [h0]; simp
  push_cast at this
  linear_combination e ^ 2 * this

/-- **Orientation.** A multiple of a real matrix sending `I` into the closed upper half plane has
positive determinant. -/
theorem real_det_pos {h : GL (Fin 2) ℂ} {e : ℂ} {R : Fin 2 → Fin 2 → ℝ} (he : e ≠ 0)
    (hR : ∀ i j, h i j = R i j * e) {ζ : ℂ} (hI : h • ((I : ℂ) : OnePoint ℂ) = (ζ : OnePoint ℂ))
    (hζ : 0 ≤ ζ.im) : 0 < R 0 0 * R 1 1 - R 0 1 * R 1 0 := by
  rw [smul_coe_real he hR] at hI
  split_ifs at hI with hd
  · exact absurd hI (OnePoint.infty_ne_coe ζ)
  have hq := OnePoint.coe_injective hI
  rw [div_eq_iff hd] at hq
  have him := congrArg Complex.im hq
  have hre := congrArg Complex.re hq
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at him hre
  have key : ζ.im * (R 1 0 ^ 2 + R 1 1 ^ 2) = R 0 0 * R 1 1 - R 0 1 * R 1 0 := by
    linear_combination (-R 1 1) * him + R 1 0 * hre
  have hne := real_det_ne_zero hR
  rcases (key ▸ mul_nonneg hζ (by positivity : (0 : ℝ) ≤ R 1 0 ^ 2 + R 1 1 ^ 2)).lt_or_eq with
    hlt | heq
  · exact hlt
  · exact absurd heq.symm hne

/-! ### Normal form at `h 0 0` -/

/-- The action of a matrix in real normal form `h ∝ [[1, B], [C, A]]`. -/
theorem smul_coe_normalForm {h : GL (Fin 2) ℂ} {A B C : ℝ} (h00 : h 0 0 ≠ 0)
    (hB : h 0 1 = B * h 0 0) (hC : h 1 0 = C * h 0 0) (hA : h 1 1 = A * h 0 0) (ζ : ℂ) :
    h • (ζ : OnePoint ℂ) = if (C : ℂ) * ζ + A = 0 then OnePoint.infty else
      (((ζ + B) / (C * ζ + A) : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite, hB, hC, hA]
  have hden : (C : ℂ) * h 0 0 * ζ + A * h 0 0 = h 0 0 * (C * ζ + A) := by ring
  have hnum : h 0 0 * ζ + B * h 0 0 = h 0 0 * (ζ + B) := by ring
  rw [hden, hnum]
  by_cases hz : (C : ℂ) * ζ + A = 0
  · rw [ite_eq_left (by rw [hz, mul_zero]), ite_eq_left hz]
  · rw [ite_eq_right (mul_ne_zero h00 hz), ite_eq_right hz, mul_div_mul_left _ _ h00]

theorem smul_infty_normalForm {h : GL (Fin 2) ℂ} {C : ℝ} (h00 : h 0 0 ≠ 0)
    (hC : h 1 0 = C * h 0 0) :
    h • (OnePoint.infty : OnePoint ℂ) =
      if (C : ℂ) = 0 then OnePoint.infty else ((1 / (C : ℂ) : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_infty_eq_ite, hC]
  by_cases hc : (C : ℂ) = 0
  · rw [ite_eq_left (by rw [hc, zero_mul]), ite_eq_left hc]
  · rw [ite_eq_right (mul_ne_zero hc h00), ite_eq_right hc, div_mul_cancel_right₀ h00, one_div]

theorem normalForm_det_ne_zero {h : GL (Fin 2) ℂ} {A B C : ℝ}
    (hB : h 0 1 = B * h 0 0) (hC : h 1 0 = C * h 0 0) (hA : h 1 1 = A * h 0 0) :
    A - B * C ≠ 0 := by
  intro h0
  apply h.det_ne_zero
  rw [Matrix.det_fin_two, hB, hC, hA]
  have : ((A - B * C : ℝ) : ℂ) = 0 := by rw [h0]; simp
  push_cast at this
  linear_combination h 0 0 ^ 2 * this

/-! ### Convergence to the punctures -/

/-- Neighbourhoods of `∞` contain all finite points of large norm. -/
theorem eventually_norm_gt_of_tendsto_infty {α : Type*} {l : Filter α} {f : α → OnePoint ℂ}
    (h : Tendsto f l (𝓝 OnePoint.infty)) (R : ℝ) :
    ∀ᶠ x in l, ∀ z : ℂ, f x = (z : OnePoint ℂ) → R < ‖z‖ := by
  have hmem : {w : OnePoint ℂ | ∀ z : ℂ, w = (z : OnePoint ℂ) → R < ‖z‖} ∈
      𝓝 (OnePoint.infty : OnePoint ℂ) := by
    rw [OnePoint.hasBasis_nhds_infty.mem_iff]
    refine ⟨closedBall 0 R, ⟨isClosed_closedBall, isCompact_closedBall _ _⟩, ?_⟩
    rintro w (⟨z', hz', rfl⟩ | hw) z hz
    · obtain rfl := OnePoint.coe_injective hz
      simpa [not_le] using hz'
    · rw [Set.mem_singleton_iff] at hw
      subst hw
      exact absurd hz (OnePoint.infty_ne_coe z)
  exact h hmem

/-- A sequence of finite points converging to a finite point in the sphere converges in `ℂ`. -/
theorem tendsto_of_coe {α : Type*} {l : Filter α} {f : α → ℂ} {a : ℂ}
    (h : Tendsto (fun x ↦ (f x : OnePoint ℂ)) l (𝓝 (a : OnePoint ℂ))) : Tendsto f l (𝓝 a) :=
  OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 h

/-! ### The near-translation decomposition -/

/-- **Near-translation decomposition of the gauges.** Let `h m` be Möbius matrices that eventually
send three distinct real points to real points and `I` into the closed upper half plane, and whose
inverses send `0` and `∞` to points converging to `0` and `∞`. Then, for lengths `c m`,
`(h m)⁻¹ * shiftGL (c m)` acts as `w ↦ (w + p m) / (q m * w + 1)` with real `p m, q m → 0`. -/
theorem exists_nearIdentity (h : ℕ → GL (Fin 2) ℂ) {x₁ x₂ x₃ : ℝ}
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (hreal : ∀ᶠ m in atTop,
      (∃ y : ℝ, h m • ((x₁ : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ)) ∧
      (∃ y : ℝ, h m • ((x₂ : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ)) ∧
      (∃ y : ℝ, h m • ((x₃ : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ)))
    (hint : ∀ᶠ m in atTop, ∃ ζ : ℂ, h m • ((I : ℂ) : OnePoint ℂ) = (ζ : OnePoint ℂ) ∧ 0 ≤ ζ.im)
    (h0 : Tendsto (fun m ↦ (h m)⁻¹ • ((0 : ℂ) : OnePoint ℂ)) atTop (𝓝 ((0 : ℂ) : OnePoint ℂ)))
    (hinf : Tendsto (fun m ↦ (h m)⁻¹ • (OnePoint.infty : OnePoint ℂ)) atTop
      (𝓝 OnePoint.infty)) :
    ∃ c p q : ℕ → ℝ, Tendsto p atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 0) ∧
      ∀ᶠ m in atTop, ∀ w : ℂ, ((h m)⁻¹ * shiftGL (c m)) • (w : OnePoint ℂ) =
        if (q m : ℂ) * w + 1 = 0 then OnePoint.infty else
          (((w + p m) / (q m * w + 1) : ℂ) : OnePoint ℂ) := by
  -- Step 1: the entry `h 0 0` is eventually nonzero.
  have hfin : ∀ᶠ m in atTop, (h m)⁻¹ • ((0 : ℂ) : OnePoint ℂ) ≠ OnePoint.infty :=
    h0 (isOpen_compl_singleton.mem_nhds (OnePoint.coe_ne_infty 0))
  have h00 : ∀ᶠ m in atTop, h m 0 0 ≠ 0 := by
    filter_upwards [hfin] with m hm h00
    apply hm
    have h10 : h m 1 0 ≠ 0 := by
      intro h10
      apply (h m).det_ne_zero
      rw [Matrix.det_fin_two, h00, h10]
      ring
    have : h m • (OnePoint.infty : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
      rw [OnePoint.smul_infty_eq_ite, ite_eq_right h10, h00, zero_div]
    rw [← this, inv_smul_smul]
  -- Step 2: the real normal form.
  set A : ℕ → ℝ := fun m ↦ (h m 1 1 / h m 0 0).re with hAdef
  set B : ℕ → ℝ := fun m ↦ (h m 0 1 / h m 0 0).re with hBdef
  set C : ℕ → ℝ := fun m ↦ (h m 1 0 / h m 0 0).re with hCdef
  have hnf : ∀ᶠ m in atTop, h m 0 0 ≠ 0 ∧ h m 0 1 = B m * h m 0 0 ∧
      h m 1 0 = C m * h m 0 0 ∧ h m 1 1 = A m * h m 0 0 := by
    filter_upwards [h00, hreal] with m hm ⟨r₁, r₂, r₃⟩
    have key := fun i j ↦ real_ratio hm h₁₂ h₁₃ h₂₃ r₁ r₂ r₃ (h := h m) i j
    refine ⟨hm, ?_, ?_, ?_⟩
    · rw [hBdef]; dsimp only; rw [key 0 1, div_mul_cancel₀ _ hm]
    · rw [hCdef]; dsimp only; rw [key 1 0, div_mul_cancel₀ _ hm]
    · rw [hAdef]; dsimp only; rw [key 1 1, div_mul_cancel₀ _ hm]
  have hdet : ∀ᶠ m in atTop, A m - B m * C m ≠ 0 := by
    filter_upwards [hnf] with m ⟨_, hB, hC, hA⟩
    exact normalForm_det_ne_zero hB hC hA
  -- Step 3: the image of `0`.
  have hzero : ∀ᶠ m in atTop, (h m)⁻¹ • ((0 : ℂ) : OnePoint ℂ) = (((-B m : ℝ) : ℂ) : OnePoint ℂ) := by
    filter_upwards [hnf, hdet] with m ⟨h00, hB, hC, hA⟩ hd
    rw [inv_smul_eq_iff, smul_coe_normalForm h00 hB hC hA]
    have hden : (C m : ℂ) * ((-B m : ℝ) : ℂ) + A m ≠ 0 := by
      have : (C m : ℂ) * ((-B m : ℝ) : ℂ) + A m = ((A m - B m * C m : ℝ) : ℂ) := by
        push_cast; ring
      rw [this]
      exact_mod_cast hd
    rw [ite_eq_right hden]
    congr 1
    push_cast
    rw [neg_add_cancel, zero_div]
  have hB0 : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ (((-B m : ℝ) : ℂ) : OnePoint ℂ)) atTop
        (𝓝 ((0 : ℂ) : OnePoint ℂ)) := h0.congr' hzero
    have h2 := (Complex.continuous_re.tendsto _).comp (tendsto_of_coe h1)
    simp only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] at h2
    simpa using h2.neg
  -- Step 4: the image of `∞`.
  have hinfty : ∀ᶠ m in atTop, C m ≠ 0 →
      (h m)⁻¹ • (OnePoint.infty : OnePoint ℂ) = (((-(A m / C m) : ℝ) : ℂ) : OnePoint ℂ) := by
    filter_upwards [hnf] with m ⟨h00, hB, hC, hA⟩ hc
    rw [inv_smul_eq_iff, smul_coe_normalForm h00 hB hC hA]
    have hc' : (C m : ℂ) ≠ 0 := by exact_mod_cast hc
    rw [ite_eq_left]
    push_cast
    field_simp
    ring
  have hlarge : ∀ R : ℝ, ∀ᶠ m in atTop, C m ≠ 0 → R < |A m / C m| := by
    intro R
    filter_upwards [hinfty, eventually_norm_gt_of_tendsto_infty hinf R] with m hm hR hc
    have := hR _ (hm hc)
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_neg] at this
  have hA0 : ∀ᶠ m in atTop, A m ≠ 0 := by
    filter_upwards [hlarge 1, hdet] with m hm hd hA
    have hc : C m ≠ 0 := by
      intro hc
      apply hd
      rw [hA, hc]
      ring
    have := hm hc
    rw [hA, zero_div, abs_zero] at this
    linarith
  set q : ℕ → ℝ := fun m ↦ -C m / A m with hqdef
  have hq0 : Tendsto q atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (eventually_atTop.1 ((hlarge (1 / ε)).and hA0))
    refine ⟨N, fun m hm ↦ ?_⟩
    obtain ⟨hl, hA⟩ := hN m hm
    rw [Real.dist_eq, sub_zero, hqdef]
    dsimp only
    by_cases hc : C m = 0
    · rw [hc, neg_zero, zero_div, abs_zero]
      exact hε
    · have h1 := hl hc
      rw [abs_div] at h1 ⊢
      rw [abs_neg]
      have hCpos : 0 < |C m| := abs_pos.2 hc
      have hApos : 0 < |A m| := abs_pos.2 hA
      rw [div_lt_iff₀ hApos]
      rw [lt_div_iff₀ hCpos, div_mul_eq_mul_div, one_mul, div_lt_iff₀ hε] at h1
      linarith
  -- Step 5: positivity of the determinant and of `A`.
  have hdetpos : ∀ᶠ m in atTop, 0 < A m - B m * C m := by
    filter_upwards [hnf, hint, hdet] with m ⟨h00, hB, hC, hA⟩ ⟨ζ, hζ, hζim⟩ hd
    rw [smul_coe_normalForm h00 hB hC hA] at hζ
    split_ifs at hζ with hden
    · exact absurd hζ (OnePoint.infty_ne_coe ζ)
    have hq := OnePoint.coe_injective hζ
    rw [div_eq_iff hden] at hq
    have him := congrArg Complex.im hq
    have hre := congrArg Complex.re hq
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] at him hre
    have key : ζ.im * (C m ^ 2 + A m ^ 2) = A m - B m * C m := by
      linear_combination (-A m) * him + C m * hre
    rcases (key ▸ mul_nonneg hζim (by positivity : (0 : ℝ) ≤ C m ^ 2 + A m ^ 2)).lt_or_eq with
      hlt | heq
    · exact hlt
    · exact absurd heq.symm hd
  have hBq : Tendsto (fun m ↦ 1 + B m * q m) atTop (𝓝 1) := by
    simpa using (hB0.mul hq0).const_add 1
  have hApos : ∀ᶠ m in atTop, 0 < A m := by
    filter_upwards [hdetpos, hA0, hBq.eventually (lt_mem_nhds one_pos)] with m hd hA hb
    have heq : A m - B m * C m = A m * (1 + B m * q m) := by
      rw [hqdef]
      dsimp only
      field_simp
      ring
    rw [heq] at hd
    exact pos_of_mul_pos_left hd hb.le
  -- Step 6: the lengths and the action.
  refine ⟨fun m ↦ Real.log (A m) / Real.pi, fun m ↦ -B m, q, by simpa using hB0.neg, hq0, ?_⟩
  filter_upwards [hnf, hdetpos, hApos] with m ⟨h00, hB, hC, hA⟩ hd hApos w
  have hexp : Real.exp (-Real.pi * (Real.log (A m) / Real.pi)) = (A m)⁻¹ := by
    rw [show -Real.pi * (Real.log (A m) / Real.pi) = -Real.log (A m) by
      field_simp [Real.pi_ne_zero]]
    rw [Real.exp_neg, Real.exp_log hApos]
  have hA' : (A m : ℂ) ≠ 0 := by exact_mod_cast hApos.ne'
  have hd' : ((A m : ℂ) - B m * C m) ≠ 0 := by exact_mod_cast hd.ne'
  rw [mul_smul, inv_smul_eq_iff, shiftGL_smul_coe, hexp, Complex.ofReal_inv]
  have hqc : (q m : ℂ) = -(C m : ℂ) / A m := by rw [hqdef]; push_cast; ring
  split_ifs with hqw
  · rw [hqc] at hqw
    have e1 : (C m : ℂ) * w = A m := by
      have h2 : (A m : ℂ) * (-(C m : ℂ) / A m * w + 1) = 0 := by rw [hqw, mul_zero]
      field_simp at h2
      linear_combination -h2
    have hc : (C m : ℂ) ≠ 0 := by
      intro hc
      rw [hc, zero_mul] at e1
      exact hA' e1.symm
    rw [smul_infty_normalForm h00 hC, ite_eq_right hc]
    congr 1
    field_simp
    linear_combination e1
  · rw [smul_coe_normalForm h00 hB hC hA]
    set D := (q m : ℂ) * w + 1 with hD
    have hDA : (A m : ℂ) * D = A m - C m * w := by rw [hD, hqc]; field_simp; ring
    have e2 : (C m : ℂ) * ((w + ((-B m : ℝ) : ℂ)) / D) + A m = (A m - B m * C m) / D := by
      rw [eq_div_iff hqw]
      field_simp
      push_cast
      linear_combination hDA
    have e3 : (w + ((-B m : ℝ) : ℂ)) / D + B m = w * (A m - B m * C m) / (A m * D) := by
      rw [eq_div_iff (mul_ne_zero hA' hqw)]
      field_simp
      push_cast
      linear_combination (B m : ℂ) * hDA
    rw [e2, ite_eq_right (div_ne_zero hd' hqw), e3]
    congr 1
    field_simp

/-! ### The near-identity maps -/

/-- The near-identity Möbius maps `w ↦ (w + p) / (q * w + 1)` converge to the identity uniformly
on bounded sets, and have no pole there eventually. -/
theorem tendstoUniformlyOn_nearId {p q : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 0))
    (hq : Tendsto q atTop (𝓝 0)) {S : Set ℂ} (hS : Bornology.IsBounded S) :
    (∀ᶠ m in atTop, ∀ w ∈ S, (q m : ℂ) * w + 1 ≠ 0) ∧
      TendstoUniformlyOn (fun m w ↦ (w + p m) / ((q m : ℂ) * w + 1)) id atTop S := by
  obtain ⟨R, hR⟩ := hS.exists_norm_le
  set R' := |R| + 1 with hR'def
  have hR'pos : 0 < R' := by positivity
  have hR' : ∀ w ∈ S, ‖w‖ ≤ R' := fun w hw ↦ (hR w hw).trans ((le_abs_self R).trans (by linarith))
  have hqsmall : ∀ᶠ m in atTop, |q m| * R' ≤ 1 / 2 := by
    have : Tendsto (fun m ↦ |q m| * R') atTop (𝓝 0) := by simpa using hq.abs.mul_const R'
    exact (this.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hden : ∀ᶠ m in atTop, ∀ w ∈ S, 1 / 2 ≤ ‖(q m : ℂ) * w + 1‖ := by
    filter_upwards [hqsmall] with m hm w hw
    have h1 := norm_add_le ((q m : ℂ) * w + 1) (-((q m : ℂ) * w))
    rw [add_neg_cancel_comm, norm_one, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_eq_abs] at h1
    have h2 : |q m| * ‖w‖ ≤ |q m| * R' := mul_le_mul_of_nonneg_left (hR' w hw) (abs_nonneg _)
    linarith
  refine ⟨hden.mono fun m hm w hw h0 ↦ ?_, ?_⟩
  · have := hm w hw
    rw [h0, norm_zero] at this
    linarith
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hsmall : ∀ᶠ m in atTop, |p m| + |q m| * R' ^ 2 < ε / 2 := by
    have : Tendsto (fun m ↦ |p m| + |q m| * R' ^ 2) atTop (𝓝 0) := by
      simpa using hp.abs.add (hq.abs.mul_const (R' ^ 2))
    exact this.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hden, hsmall] with m hm hs w hw
  have hd := hm w hw
  have hne : (q m : ℂ) * w + 1 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hd; linarith
  have heq : w - (w + p m) / ((q m : ℂ) * w + 1) = ((q m : ℂ) * w ^ 2 - p m) / (q m * w + 1) := by
    rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
    ring
  rw [dist_eq_norm, id, heq, norm_div, div_lt_iff₀ (by linarith)]
  have hnum : ‖(q m : ℂ) * w ^ 2 - p m‖ ≤ |q m| * R' ^ 2 + |p m| := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have : ‖w‖ ^ 2 ≤ R' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR' w hw) 2
    nlinarith [abs_nonneg (q m)]
  nlinarith

/-- The near-identity maps preserve the closed upper half plane. -/
theorem nearId_im_nonneg {p q : ℝ} (hpq : p * q ≤ 1) {w : ℂ} (hw : 0 ≤ w.im) :
    0 ≤ ((w + p) / ((q : ℂ) * w + 1)).im := by
  have h1 : ((w + p) / ((q : ℂ) * w + 1)).im =
      w.im * (1 - p * q) / Complex.normSq ((q : ℂ) * w + 1) := by
    rw [Complex.div_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im]
    ring
  rw [h1]
  exact div_nonneg (mul_nonneg hw (by linarith)) (Complex.normSq_nonneg _)

/-! ### Orientation of the sides -/

/-- **No swap.** A multiple of a real matrix sending `1` to a positive real, `-1` to a negative
real, a third real point to a real point and `I` into the closed upper half plane cannot send a
point of norm `> 1` (or `∞`) to `0`. -/
theorem not_far_zero {h : GL (Fin 2) ℂ} {y₁ y₂ y₃ x₃ : ℝ} (hy₁ : 0 < y₁) (hy₂ : y₂ < 0)
    (hx₁ : x₃ ≠ 1) (hx₂ : x₃ ≠ -1)
    (h₁ : h • (((1 : ℝ) : ℂ) : OnePoint ℂ) = ((y₁ : ℂ) : OnePoint ℂ))
    (h₂ : h • (((-1 : ℝ) : ℂ) : OnePoint ℂ) = ((y₂ : ℂ) : OnePoint ℂ))
    (h₃ : h • ((x₃ : ℂ) : OnePoint ℂ) = ((y₃ : ℂ) : OnePoint ℂ))
    {ζ : ℂ} (hI : h • ((I : ℂ) : OnePoint ℂ) = (ζ : OnePoint ℂ)) (hζ : 0 ≤ ζ.im)
    (hfar : ∀ z : ℂ, h⁻¹ • ((0 : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ) → 1 < ‖z‖) : False := by
  obtain ⟨e, R, he, hR⟩ := exists_real_matrix (by norm_num : (1 : ℝ) ≠ -1) hx₁.symm hx₂.symm
    ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ ⟨y₃, h₃⟩
  have hdet := real_det_pos he hR hI hζ
  set α := R 0 0
  set β := R 0 1
  set γ := R 1 0
  set δ := R 1 1
  -- values at `1` and `-1`
  have hv : ∀ (x y : ℝ), h • ((x : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ) →
      α * x + β = y * (γ * x + δ) ∧ γ * x + δ ≠ 0 := by
    intro x y hxy
    rw [smul_coe_real he hR] at hxy
    split_ifs at hxy with hd
    · exact absurd hxy (OnePoint.infty_ne_coe _)
    have hq := OnePoint.coe_injective hxy
    rw [div_eq_iff hd] at hq
    refine ⟨by exact_mod_cast hq, fun h0 ↦ hd (by exact_mod_cast h0)⟩
  obtain ⟨e₁, n₁⟩ := hv 1 y₁ h₁
  obtain ⟨e₂, n₂⟩ := hv (-1) y₂ h₂
  have hsS : 0 < (α + β) * (γ + δ) := by
    have : (α + β) * (γ + δ) = y₁ * (γ * 1 + δ) ^ 2 := by rw [show α + β = α * 1 + β by ring, e₁]; ring
    rw [this]
    exact mul_pos hy₁ (by positivity)
  have hdD : (β - α) * (δ - γ) < 0 := by
    have : (β - α) * (δ - γ) = y₂ * (γ * (-1) + δ) ^ 2 := by
      rw [show β - α = α * (-1) + β by ring, e₂]; ring
    rw [this]
    exact mul_neg_of_neg_of_pos hy₂ (by positivity)
  -- the preimage of `0`
  have hsd : 0 < (α + β) * (β - α) := by
    by_cases hα : α = 0
    · have hβ : β ≠ 0 := by
        intro hβ
        have := hdet
        rw [hα, hβ] at this
        simp at this
      rw [hα]
      nlinarith [sq_pos_of_ne_zero hβ]
    · have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα
      have hden : (γ : ℂ) * ((-β / α : ℝ) : ℂ) + δ ≠ 0 := by
        have : (γ : ℂ) * ((-β / α : ℝ) : ℂ) + δ = (((α * δ - β * γ) / α : ℝ) : ℂ) := by
          push_cast
          field_simp
          ring
        rw [this]
        exact_mod_cast div_ne_zero hdet.ne' hα
      have hz : h⁻¹ • ((0 : ℂ) : OnePoint ℂ) = (((-β / α : ℝ) : ℂ) : OnePoint ℂ) := by
        rw [inv_smul_eq_iff, smul_coe_real he hR, ite_eq_right hden]
        congr 1
        push_cast
        field_simp
        ring
      have h1 := hfar _ hz
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, lt_div_iff₀ (abs_pos.2 hα),
        one_mul] at h1
      nlinarith [abs_mul_abs_self α, abs_mul_abs_self β, abs_nonneg α]
  have k1 : ((α + β) * (δ - γ) - (β - α) * (γ + δ)) * ((α + β) * (β - α)) =
      (α + β) ^ 2 * ((β - α) * (δ - γ)) - (β - α) ^ 2 * ((α + β) * (γ + δ)) := by ring
  have hd' : 0 < (α + β) * (δ - γ) - (β - α) * (γ + δ) := by nlinarith
  have hdne : β - α ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hsd; exact lt_irrefl 0 hsd
  have k2 : (α + β) ^ 2 * ((β - α) * (δ - γ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hdD.le
  have k3 : 0 < (β - α) ^ 2 * ((α + β) * (γ + δ)) := mul_pos (by positivity) hsS
  have k4 := mul_pos hd' hsd
  linarith

end JainFirst.Unconditional.NativeStripConvergence
