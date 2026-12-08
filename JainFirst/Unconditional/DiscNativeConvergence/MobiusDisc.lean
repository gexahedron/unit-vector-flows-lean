module

public import JainFirst.Unconditional.NativeStripConvergence.HalfPlane

/-!
# Disc native convergence, M: Möbius analysis of the disc gauge

Blueprint action `collar-coverage--disc-native-convergence`.

* `smul_coe_normalForm₁₁`, `smul_infty_normalForm₁₁`: a Möbius matrix whose entries are real multiples
  `A, B, C, 1` of its entry `h 1 1` acts as `ξ ↦ (A ξ + B) / (C ξ + 1)`.
* `tendsto_sub_mul_of_inv_tendsto_infty`: if moreover `h⁻¹ • w → ∞` for a real `w` and `B` stays bounded,
  then `A - w C → 0`.
* `exists_discNormalForm` **(the disc normal form)**: Möbius matrices `h m` sending three distinct real
  points to real points and `I` into the closed upper half-plane, with `h m • 0 → κ ≠ 0` and
  `(h m)⁻¹ • 0 → ∞`, `(h m)⁻¹ • 2κ → ∞`, are eventually of the form
  `ξ ↦ B m + λ m · ξ / (ν m ξ + 1)` with `B → κ`, `λ > 0`, `λ → 0`, `ν → 0`. This is the shape of the
  disc gauge of a minimal-disc building read in the upper half-plane coordinates of the disc
  (`cayleyGL`) and of the strip domains (`upperGL`), after the root translation: the disc is squeezed
  onto the node `κ` (`= ±1`, the boundary point of strip coordinate `(0, t₀)`), at the scale `λ`.
* `not_far_zero_shift`: the published `NativeStripConvergence.not_far_zero` with its test points moved
  to strip length `1` and `2` (the points of strip length `0` contain the node of a disc face).
-/

@[expose] public noncomputable section

open Complex Filter Function Matrix Metric Set Topology
open JainFirst.Floer JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence

namespace JainFirst.Unconditional.DiscNativeConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### Normal form at the entry `h 1 1` -/

/-- The action of a matrix in real normal form `h ∝ [[A, B], [C, 1]]`. -/
theorem smul_coe_normalForm₁₁ {h : GL (Fin 2) ℂ} {A B C : ℝ} (h11 : h 1 1 ≠ 0)
    (hA : h 0 0 = A * h 1 1) (hB : h 0 1 = B * h 1 1) (hC : h 1 0 = C * h 1 1) (ζ : ℂ) :
    h • (ζ : OnePoint ℂ) = if (C : ℂ) * ζ + 1 = 0 then OnePoint.infty else
      ((((A : ℂ) * ζ + B) / (C * ζ + 1) : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite, hA, hB, hC]
  have hden : (C : ℂ) * h 1 1 * ζ + h 1 1 = h 1 1 * (C * ζ + 1) := by ring
  have hnum : (A : ℂ) * h 1 1 * ζ + B * h 1 1 = h 1 1 * (A * ζ + B) := by ring
  rw [hden, hnum]
  by_cases hz : (C : ℂ) * ζ + 1 = 0
  · rw [ite_eq_left (by rw [hz, mul_zero]), ite_eq_left hz]
  · rw [ite_eq_right (mul_ne_zero h11 hz), ite_eq_right hz, mul_div_mul_left _ _ h11]

/-- The value at `∞` of a matrix in real normal form `h ∝ [[A, B], [C, 1]]`. -/
theorem smul_infty_normalForm₁₁ {h : GL (Fin 2) ℂ} {A C : ℝ} (h11 : h 1 1 ≠ 0)
    (hA : h 0 0 = A * h 1 1) (hC : h 1 0 = C * h 1 1) :
    h • (OnePoint.infty : OnePoint ℂ) =
      if (C : ℂ) = 0 then OnePoint.infty else (((A : ℂ) / C : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_infty_eq_ite, hA, hC]
  by_cases hc : (C : ℂ) = 0
  · rw [ite_eq_left (by rw [hc, zero_mul]), ite_eq_left hc]
  · rw [ite_eq_right (mul_ne_zero hc h11), ite_eq_right hc, mul_div_mul_right _ _ h11]

/-- The determinant of a matrix in real normal form at `h 1 1`. -/
theorem normalForm₁₁_det_ne_zero {h : GL (Fin 2) ℂ} {A B C : ℝ}
    (hA : h 0 0 = A * h 1 1) (hB : h 0 1 = B * h 1 1) (hC : h 1 0 = C * h 1 1) :
    A - B * C ≠ 0 := by
  intro h0
  apply h.det_ne_zero
  rw [Matrix.det_fin_two, hA, hB, hC]
  have : ((A - B * C : ℝ) : ℂ) = 0 := by rw [h0]; simp
  push_cast at this
  linear_combination h 1 1 ^ 2 * this

/-- **The preimage of a real point.** If `h • p = w` for a matrix in real normal form at `h 1 1` and a
real `w`, then `p = ∞` forces `A - w C = 0`, and a finite `p = ζ` gives `|A - w C| ‖ζ‖ = |w - B|`. -/
theorem abs_sub_mul_le_of_far {h : GL (Fin 2) ℂ} {A B C : ℝ} (h11 : h 1 1 ≠ 0)
    (hA : h 0 0 = A * h 1 1) (hB : h 0 1 = B * h 1 1) (hC : h 1 0 = C * h 1 1) (w : ℝ) {R : ℝ}
    (hR : 0 < R)
    (hfar : ∀ ζ : ℂ, h⁻¹ • ((w : ℂ) : OnePoint ℂ) = (ζ : OnePoint ℂ) → R < ‖ζ‖) :
    |A - w * C| ≤ |w - B| / R := by
  cases hp : h⁻¹ • ((w : ℂ) : OnePoint ℂ) with
  | infty =>
    have h1 : h • (OnePoint.infty : OnePoint ℂ) = ((w : ℂ) : OnePoint ℂ) := by
      rw [← hp, smul_inv_smul]
    rw [smul_infty_normalForm₁₁ h11 hA hC] at h1
    split_ifs at h1 with hc
    · exact absurd h1.symm (OnePoint.coe_ne_infty _)
    have h2 := OnePoint.coe_injective h1
    rw [div_eq_iff hc] at h2
    have h3 : A - w * C = 0 := by exact_mod_cast (sub_eq_zero.2 h2 : (A : ℂ) - w * C = 0)
    rw [h3, abs_zero]
    exact div_nonneg (abs_nonneg _) hR.le
  | coe ζ =>
    have hfz := hfar ζ hp
    have h1 : h • (ζ : OnePoint ℂ) = ((w : ℂ) : OnePoint ℂ) := by
      rw [← hp, smul_inv_smul]
    rw [smul_coe_normalForm₁₁ h11 hA hB hC] at h1
    split_ifs at h1 with hd
    · exact absurd h1 (OnePoint.infty_ne_coe _)
    have h2 := OnePoint.coe_injective h1
    rw [div_eq_iff hd] at h2
    have h3 : ((A - w * C : ℝ) : ℂ) * ζ = ((w - B : ℝ) : ℂ) := by
      push_cast
      linear_combination h2
    have h4 := congrArg norm h3
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h4
    rw [le_div_iff₀ hR]
    calc |A - w * C| * R ≤ |A - w * C| * ‖ζ‖ :=
          mul_le_mul_of_nonneg_left hfz.le (abs_nonneg _)
      _ = |w - B| := h4

/-- **Far preimages of a real point.** For matrices eventually in real normal form at `h 1 1` with
bounded `B`, if `(h m)⁻¹ • w → ∞` then `A m - w C m → 0`. -/
theorem tendsto_sub_mul_of_inv_tendsto_infty (h : ℕ → GL (Fin 2) ℂ) (A B C : ℕ → ℝ)
    (hnf : ∀ᶠ m in atTop, h m 1 1 ≠ 0 ∧ h m 0 0 = A m * h m 1 1 ∧ h m 0 1 = B m * h m 1 1 ∧
      h m 1 0 = C m * h m 1 1)
    {κ : ℝ} (hB : Tendsto B atTop (𝓝 κ)) (w : ℝ)
    (hinv : Tendsto (fun m ↦ (h m)⁻¹ • ((w : ℂ) : OnePoint ℂ)) atTop (𝓝 OnePoint.infty)) :
    Tendsto (fun m ↦ A m - w * C m) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set R : ℝ := (|w - κ| + 1) / ε + 1 with hRdef
  have hR : 0 < R := by positivity
  have hBnear : ∀ᶠ m in atTop, |B m - κ| < 1 := by
    have := Metric.tendsto_nhds.1 hB 1 one_pos
    simpa [Real.dist_eq] using this
  filter_upwards [hnf, eventually_norm_gt_of_tendsto_infty hinv R, hBnear] with m hm hfar hBm
  obtain ⟨h11, hA, hBe, hC⟩ := hm
  have hle := abs_sub_mul_le_of_far h11 hA hBe hC w hR hfar
  rw [Real.dist_eq, sub_zero]
  have hwB : |w - B m| ≤ |w - κ| + 1 := by
    have h1 : |w - B m| ≤ |w - κ| + |κ - B m| := abs_sub_le w κ (B m)
    have h2 : |κ - B m| = |B m - κ| := abs_sub_comm _ _
    linarith
  calc |A m - w * C m| ≤ |w - B m| / R := hle
    _ ≤ (|w - κ| + 1) / R := by gcongr
    _ < ε := by
      rw [div_lt_iff₀ hR, hRdef]
      have h1 : (|w - κ| + 1) / ε * ε = |w - κ| + 1 := div_mul_cancel₀ _ hε.ne'
      nlinarith

/-! ### The disc normal form -/

/-- **The disc normal form.** Let `h m` be Möbius matrices that eventually send three distinct real
points to real points and `I` into the closed upper half-plane, with `h m • 0 → κ` (`κ ≠ 0` real) and
`(h m)⁻¹ • 0 → ∞`, `(h m)⁻¹ • 2κ → ∞`. Then there are real `B m → κ`, `λ m → 0` with `λ m > 0`
eventually, and `ν m → 0` such that eventually `h m` acts as `ξ ↦ B m + λ m · ξ / (ν m ξ + 1)`. -/
theorem exists_discNormalForm (h : ℕ → GL (Fin 2) ℂ) {x₁ x₂ x₃ : ℝ}
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (hreal : ∀ᶠ m in atTop,
      (∃ y : ℝ, h m • ((x₁ : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ)) ∧
      (∃ y : ℝ, h m • ((x₂ : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ)) ∧
      (∃ y : ℝ, h m • ((x₃ : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ)))
    (hint : ∀ᶠ m in atTop, ∃ ζ : ℂ, h m • ((I : ℂ) : OnePoint ℂ) = (ζ : OnePoint ℂ) ∧ 0 ≤ ζ.im)
    {κ : ℝ} (hκ : κ ≠ 0)
    (h0 : Tendsto (fun m ↦ h m • ((0 : ℂ) : OnePoint ℂ)) atTop (𝓝 ((κ : ℂ) : OnePoint ℂ)))
    (hinv0 : Tendsto (fun m ↦ (h m)⁻¹ • (((0 : ℝ) : ℂ) : OnePoint ℂ)) atTop (𝓝 OnePoint.infty))
    (hinv2 : Tendsto (fun m ↦ (h m)⁻¹ • (((2 * κ : ℝ) : ℂ) : OnePoint ℂ)) atTop
      (𝓝 OnePoint.infty)) :
    ∃ B lam ν : ℕ → ℝ, Tendsto B atTop (𝓝 κ) ∧ Tendsto lam atTop (𝓝 0) ∧
      Tendsto ν atTop (𝓝 0) ∧ (∀ᶠ m in atTop, 0 < lam m) ∧
      ∀ᶠ m in atTop, ∀ ξ : ℂ, h m • (ξ : OnePoint ℂ) =
        if (ν m : ℂ) * ξ + 1 = 0 then OnePoint.infty else
          ((((B m : ℂ) + lam m * (ξ / (ν m * ξ + 1))) : ℂ) : OnePoint ℂ) := by
  -- Step 1: the entry `h 1 1` is eventually nonzero.
  have hfin : ∀ᶠ m in atTop, h m • ((0 : ℂ) : OnePoint ℂ) ≠ OnePoint.infty :=
    h0 (isOpen_compl_singleton.mem_nhds (OnePoint.coe_ne_infty _))
  have h11 : ∀ᶠ m in atTop, h m 1 1 ≠ 0 := by
    filter_upwards [hfin] with m hm h11
    apply hm
    rw [OnePoint.smul_some_eq_ite, ite_eq_left (by rw [h11, mul_zero, add_zero])]
  -- Step 2: the real normal form.
  set A : ℕ → ℝ := fun m ↦ (h m 0 0 / h m 1 1).re with hAdef
  set B : ℕ → ℝ := fun m ↦ (h m 0 1 / h m 1 1).re with hBdef
  set C : ℕ → ℝ := fun m ↦ (h m 1 0 / h m 1 1).re with hCdef
  have hnf : ∀ᶠ m in atTop, h m 1 1 ≠ 0 ∧ h m 0 0 = A m * h m 1 1 ∧ h m 0 1 = B m * h m 1 1 ∧
      h m 1 0 = C m * h m 1 1 := by
    filter_upwards [h11, hreal] with m hm ⟨r₁, r₂, r₃⟩
    have key := fun i j ↦ real_ratio hm h₁₂ h₁₃ h₂₃ r₁ r₂ r₃ (h := h m) i j
    refine ⟨hm, ?_, ?_, ?_⟩
    · rw [hAdef]; dsimp only; rw [key 0 0, div_mul_cancel₀ _ hm]
    · rw [hBdef]; dsimp only; rw [key 0 1, div_mul_cancel₀ _ hm]
    · rw [hCdef]; dsimp only; rw [key 1 0, div_mul_cancel₀ _ hm]
  -- Step 3: `B → κ`.
  have hzero : ∀ᶠ m in atTop, h m • ((0 : ℂ) : OnePoint ℂ) = (((B m : ℝ) : ℂ) : OnePoint ℂ) := by
    filter_upwards [hnf] with m ⟨h11, hA, hB, hC⟩
    rw [smul_coe_normalForm₁₁ h11 hA hB hC, ite_eq_right (by simp)]
    congr 1
    simp
  have hBκ : Tendsto B atTop (𝓝 κ) := by
    have h1 : Tendsto (fun m ↦ (((B m : ℝ) : ℂ) : OnePoint ℂ)) atTop (𝓝 ((κ : ℂ) : OnePoint ℂ)) :=
      h0.congr' hzero
    have h2 := (Complex.continuous_re.tendsto _).comp (tendsto_of_coe h1)
    simpa only [Function.comp_def, Complex.ofReal_re] using h2
  -- Step 4: `A → 0` and `C → 0`.
  have hA0 : Tendsto A atTop (𝓝 0) := by
    have h := tendsto_sub_mul_of_inv_tendsto_infty h A B C hnf hBκ 0 hinv0
    simpa using h
  have hA2 := tendsto_sub_mul_of_inv_tendsto_infty h A B C hnf hBκ (2 * κ) hinv2
  have hC0 : Tendsto C atTop (𝓝 0) := by
    have h := (hA0.sub hA2).div_const (2 * κ)
    have hk : (2 * κ) ≠ 0 := mul_ne_zero two_ne_zero hκ
    refine (h.congr fun m ↦ ?_).trans (by simp)
    field_simp
    ring
  -- Step 5: the determinant is positive.
  have hdet : ∀ᶠ m in atTop, 0 < A m - B m * C m := by
    filter_upwards [hnf, hint] with m ⟨h11, hA, hB, hC⟩ ⟨ζ, hζ, hζim⟩
    have hne := normalForm₁₁_det_ne_zero hA hB hC
    rw [smul_coe_normalForm₁₁ h11 hA hB hC] at hζ
    split_ifs at hζ with hden
    · exact absurd hζ (OnePoint.infty_ne_coe ζ)
    have hq := OnePoint.coe_injective hζ
    rw [div_eq_iff hden] at hq
    have him := congrArg Complex.im hq
    have hre := congrArg Complex.re hq
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im] at him hre
    have key : A m - B m * C m = ζ.im * (1 + C m ^ 2) := by
      linear_combination him + (-(C m)) * hre
    rcases (key ▸ mul_nonneg hζim (by positivity : (0 : ℝ) ≤ 1 + C m ^ 2)).lt_or_eq with
      hlt | heq
    · exact hlt
    · exact absurd heq.symm hne
  -- Step 6: the form.
  refine ⟨B, fun m ↦ A m - B m * C m, C, hBκ, ?_, hC0, hdet, ?_⟩
  · simpa using hA0.sub (hBκ.mul hC0)
  · filter_upwards [hnf] with m ⟨h11, hA, hB, hC⟩ ξ
    rw [smul_coe_normalForm₁₁ h11 hA hB hC]
    split_ifs with hd
    · rfl
    · congr 1
      have hd' : (C m : ℂ) * ξ + 1 ≠ 0 := hd
      rw [div_eq_iff hd', add_mul, mul_assoc, div_mul_cancel₀ _ hd']
      push_cast
      ring

/-! ### No swap, with test points off the node -/

theorem stripExp_one_one : stripExp 1 1 = ((Real.exp (-Real.pi) : ℝ) : ℂ) := by
  rw [stripExp_one, mul_one]

theorem stripExp_one_zero : stripExp 1 0 = -((Real.exp (-Real.pi) : ℝ) : ℂ) := by
  rw [stripExp_zero, mul_one]

theorem stripExp_two_one : stripExp 2 1 = ((Real.exp (-Real.pi) : ℝ) : ℂ) *
    ((Real.exp (-Real.pi) : ℝ) : ℂ) := by
  rw [stripExp_one, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

theorem stripExp_one_half : stripExp 1 (1 / 2) = ((Real.exp (-Real.pi) : ℝ) : ℂ) * I := by
  have h := stripExp_add 0 1 (1 / 2)
  rw [zero_add, stripExp_zero_half, mul_one] at h
  exact h

/-- **No swap, shifted.** A Möbius matrix sending the strip points `(1, 1)`, `(1, 0)` (exponential
coordinates `e^{-π}`, `-e^{-π}`) to a positive and a negative real, `(2, 1)` to a real and `(1, 1/2)` into
the closed upper half-plane cannot send a point of norm `> 1` (or `∞`) to `0`. -/
theorem not_far_zero_shift {h : GL (Fin 2) ℂ} {y₁ y₂ y₃ : ℝ} (hy₁ : 0 < y₁) (hy₂ : y₂ < 0)
    (h₁ : h • ((stripExp 1 1 : ℂ) : OnePoint ℂ) = ((y₁ : ℂ) : OnePoint ℂ))
    (h₂ : h • ((stripExp 1 0 : ℂ) : OnePoint ℂ) = ((y₂ : ℂ) : OnePoint ℂ))
    (h₃ : h • ((stripExp 2 1 : ℂ) : OnePoint ℂ) = ((y₃ : ℂ) : OnePoint ℂ))
    {ζ : ℂ} (hI : h • ((stripExp 1 (1 / 2) : ℂ) : OnePoint ℂ) = (ζ : OnePoint ℂ)) (hζ : 0 ≤ ζ.im)
    (hfar : ∀ z : ℂ, h⁻¹ • ((0 : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ) → 1 < ‖z‖) : False := by
  set e : ℝ := Real.exp (-Real.pi) with he
  have hepos : 0 < e := Real.exp_pos _
  have helt : e < 1 := by
    have h : Real.exp (-Real.pi) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith [Real.pi_pos])
    rwa [Real.exp_zero] at h
  have hs : ∀ w : ℂ, (h * shiftGL 1) • (w : OnePoint ℂ) = h • (((e : ℂ) * w : ℂ) : OnePoint ℂ) := by
    intro w
    rw [mul_smul, shiftGL_smul_coe, mul_one]
  refine not_far_zero (h := h * shiftGL 1) (y₃ := y₃) (x₃ := e) hy₁ hy₂ helt.ne
    (by linarith) ?_ ?_ ?_ (ζ := ζ) ?_ hζ ?_
  · rw [hs]; push_cast; rw [mul_one, ← stripExp_one_one]; exact h₁
  · rw [hs]; push_cast; rw [mul_neg_one, ← stripExp_one_zero]; exact h₂
  · rw [hs, ← stripExp_two_one]; exact h₃
  · rw [hs, ← stripExp_one_half]; exact hI
  · intro z hz
    have hz' : h⁻¹ • ((0 : ℂ) : OnePoint ℂ) = ((((e : ℂ) * z : ℂ)) : OnePoint ℂ) := by
      have h1 : h⁻¹ • ((0 : ℂ) : OnePoint ℂ) = shiftGL 1 • (z : OnePoint ℂ) := by
        rw [← hz, _root_.mul_inv_rev, mul_smul, smul_inv_smul]
      rw [h1, shiftGL_smul_coe, mul_one]
    have h1 := hfar _ hz'
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hepos] at h1
    nlinarith [norm_nonneg z]
