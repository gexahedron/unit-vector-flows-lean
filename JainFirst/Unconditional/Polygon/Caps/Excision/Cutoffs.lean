module

public import JainFirst.Unconditional.Polygon.Caps.Excision.Parameters
public import JainFirst.Unconditional.Polygon.Caps.NeckCore

/-!
# The rotation cutoffs of the excision (node `linear-excision`)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, proof of the linear gluing formula (11.9):
the excision rotates the two broken pieces into the two glued pieces by `cos θ` and `sin θ` of the neck
coordinate, `θ` running from `0` to `π/2` across a unit window.

For a cut `ρ`:

* `excisionAngle ρ`: smooth, `0` on `(−∞, ρ]`, `π/2` on `[ρ + 1, ∞)`, values in `[0, π/2]`;
* `excisionCos ρ = cos ∘ θ`, `excisionSin ρ = sin ∘ θ`, `excisionCos_sq_add_sin_sq`;
* supports: `tsupport (excisionSin ρ) ⊆ Ici ρ`, `tsupport (excisionCos ρ) ⊆ Iic (ρ + 1)`, the derivatives
  of both are supported in `[ρ, ρ + 1]`;
* `excisionCosSin ρ = cos θ · sin θ` with `tsupport ⊆ Icc ρ (ρ + 1) ⊆ Ioo a₁ b₁` for every window
  `a₁ < ρ`, `ρ + 1 < b₁` (the window hypotheses of the neck maps of `Caps/SelectedCapNeck.lean`);
* `exists_bounded_tailFrame`: for a smooth bounded cutoff `χ` of the depth with bounded derivative and
  support beyond `a > start`, the frame `q ↦ χ (depth q) • A q` of a deep frame `A` is smooth on the
  closed strip and bounded with its first derivative (the unbounded-support analogue of
  `exists_bounded_windowFrame`).
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Centre
  JainFirst.Unconditional.Polygon.Caps

local notation "Point" => (ℝ × ℝ)

/-! ### The angle and its cosine and sine -/

/-- **The rotation angle** `θ(s) = (π/2) · smoothTransition (s − ρ)`. -/
@[expose] def excisionAngle (ρ s : ℝ) : ℝ := Real.pi / 2 * Real.smoothTransition (s - ρ)

/-- `cos θ`. -/
@[expose] def excisionCos (ρ s : ℝ) : ℝ := Real.cos (excisionAngle ρ s)

/-- `sin θ`. -/
@[expose] def excisionSin (ρ s : ℝ) : ℝ := Real.sin (excisionAngle ρ s)

/-- `cos θ · sin θ`, the cutoff of the two cross routes. -/
@[expose] def excisionCosSin (ρ s : ℝ) : ℝ := excisionCos ρ s * excisionSin ρ s

variable (ρ : ℝ)

theorem contDiff_excisionAngle : ContDiff ℝ ∞ (excisionAngle ρ) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem contDiff_excisionCos : ContDiff ℝ ∞ (excisionCos ρ) :=
  Real.contDiff_cos.comp (contDiff_excisionAngle ρ)

theorem contDiff_excisionSin : ContDiff ℝ ∞ (excisionSin ρ) :=
  Real.contDiff_sin.comp (contDiff_excisionAngle ρ)

theorem contDiff_excisionCosSin : ContDiff ℝ ∞ (excisionCosSin ρ) :=
  (contDiff_excisionCos ρ).mul (contDiff_excisionSin ρ)

variable {ρ}

theorem excisionAngle_of_le {s : ℝ} (hs : s ≤ ρ) : excisionAngle ρ s = 0 := by
  rw [excisionAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem excisionAngle_of_ge {s : ℝ} (hs : ρ + 1 ≤ s) : excisionAngle ρ s = Real.pi / 2 := by
  rw [excisionAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem excisionAngle_mem (s : ℝ) : excisionAngle ρ s ∈ Icc 0 (Real.pi / 2) := by
  have h0 := Real.smoothTransition.nonneg (s - ρ)
  have h1 := Real.smoothTransition.le_one (s - ρ)
  have hπ := Real.pi_pos
  refine ⟨by unfold excisionAngle; positivity, ?_⟩
  unfold excisionAngle
  nlinarith

theorem excisionCos_of_le {s : ℝ} (hs : s ≤ ρ) : excisionCos ρ s = 1 := by
  rw [excisionCos, excisionAngle_of_le hs, Real.cos_zero]

theorem excisionSin_of_le {s : ℝ} (hs : s ≤ ρ) : excisionSin ρ s = 0 := by
  rw [excisionSin, excisionAngle_of_le hs, Real.sin_zero]

theorem excisionCos_of_ge {s : ℝ} (hs : ρ + 1 ≤ s) : excisionCos ρ s = 0 := by
  rw [excisionCos, excisionAngle_of_ge hs, Real.cos_pi_div_two]

theorem excisionSin_of_ge {s : ℝ} (hs : ρ + 1 ≤ s) : excisionSin ρ s = 1 := by
  rw [excisionSin, excisionAngle_of_ge hs, Real.sin_pi_div_two]

/-- **`cos² θ + sin² θ = 1`.** -/
theorem excisionCos_sq_add_sin_sq (s : ℝ) : excisionCos ρ s ^ 2 + excisionSin ρ s ^ 2 = 1 := by
  rw [excisionCos, excisionSin, add_comm]
  exact Real.sin_sq_add_cos_sq _

theorem excisionCos_nonneg (s : ℝ) : 0 ≤ excisionCos ρ s := by
  obtain ⟨h0, h1⟩ := excisionAngle_mem (ρ := ρ) s
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩

theorem excisionSin_nonneg (s : ℝ) : 0 ≤ excisionSin ρ s := by
  obtain ⟨h0, h1⟩ := excisionAngle_mem (ρ := ρ) s
  exact Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])

theorem abs_excisionCos_le_one (s : ℝ) : |excisionCos ρ s| ≤ 1 := Real.abs_cos_le_one _

theorem abs_excisionSin_le_one (s : ℝ) : |excisionSin ρ s| ≤ 1 := Real.abs_sin_le_one _

/-! ### Supports -/

theorem tsupport_excisionSin_subset : tsupport (excisionSin ρ) ⊆ Ici ρ := by
  refine closure_minimal (fun s hs ↦ ?_) isClosed_Ici
  by_contra h
  exact hs (excisionSin_of_le (le_of_lt (not_le.1 h)))

theorem tsupport_excisionCos_subset : tsupport (excisionCos ρ) ⊆ Iic (ρ + 1) := by
  refine closure_minimal (fun s hs ↦ ?_) isClosed_Iic
  by_contra h
  exact hs (excisionCos_of_ge (le_of_lt (not_le.1 h)))

/-- `cos θ · sin θ` vanishes off the rotation window `[ρ, ρ + 1]`. -/
theorem tsupport_excisionCosSin_subset : tsupport (excisionCosSin ρ) ⊆ Icc ρ (ρ + 1) := by
  refine closure_minimal (fun s hs ↦ ⟨?_, ?_⟩) isClosed_Icc
  · by_contra h
    exact hs (by rw [excisionCosSin, excisionSin_of_le (le_of_lt (not_le.1 h)), mul_zero])
  · by_contra h
    exact hs (by rw [excisionCosSin, excisionCos_of_ge (le_of_lt (not_le.1 h)), zero_mul])

/-- **The window hypothesis of the neck maps** for the cross cutoff. -/
theorem tsupport_excisionCosSin_subset_Ioo {a₁ b₁ : ℝ} (ha : a₁ < ρ) (hb : ρ + 1 < b₁) :
    tsupport (excisionCosSin ρ) ⊆ Ioo a₁ b₁ :=
  tsupport_excisionCosSin_subset.trans fun _ hs ↦ ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩

/-- A function constant near `s` has zero derivative at `s`. -/
private theorem fderiv_eq_zero_of_eventually_const {f : ℝ → ℝ} {s c : ℝ}
    (h : f =ᶠ[𝓝 s] fun _ ↦ c) : fderiv ℝ f s = 0 := by
  rw [h.fderiv_eq]
  exact fderiv_const_apply c

theorem fderiv_excisionCos_eq_zero {s : ℝ} (hs : s ∉ Icc ρ (ρ + 1)) :
    fderiv ℝ (excisionCos ρ) s = 0 := by
  rcases not_and_or.1 hs with h | h
  · exact fderiv_eq_zero_of_eventually_const (c := 1)
      (by filter_upwards [Iio_mem_nhds (not_le.1 h)] with t ht using excisionCos_of_le ht.le)
  · exact fderiv_eq_zero_of_eventually_const (c := 0)
      (by filter_upwards [Ioi_mem_nhds (not_le.1 h)] with t ht using excisionCos_of_ge ht.le)

theorem fderiv_excisionSin_eq_zero {s : ℝ} (hs : s ∉ Icc ρ (ρ + 1)) :
    fderiv ℝ (excisionSin ρ) s = 0 := by
  rcases not_and_or.1 hs with h | h
  · exact fderiv_eq_zero_of_eventually_const (c := 0)
      (by filter_upwards [Iio_mem_nhds (not_le.1 h)] with t ht using excisionSin_of_le ht.le)
  · exact fderiv_eq_zero_of_eventually_const (c := 1)
      (by filter_upwards [Ioi_mem_nhds (not_le.1 h)] with t ht using excisionSin_of_ge ht.le)

theorem tsupport_fderiv_excisionCos_subset :
    tsupport (fderiv ℝ (excisionCos ρ)) ⊆ Icc ρ (ρ + 1) :=
  closure_minimal (fun _ hs ↦ by_contra fun h ↦ hs (fderiv_excisionCos_eq_zero h)) isClosed_Icc

theorem tsupport_fderiv_excisionSin_subset :
    tsupport (fderiv ℝ (excisionSin ρ)) ⊆ Icc ρ (ρ + 1) :=
  closure_minimal (fun _ hs ↦ by_contra fun h ↦ hs (fderiv_excisionSin_eq_zero h)) isClosed_Icc

variable (ρ)

/-- The derivatives of `cos θ` and `sin θ` are bounded. -/
theorem exists_bound_fderiv_excision :
    ∃ K ≥ (0 : ℝ), ∀ s, ‖fderiv ℝ (excisionCos ρ) s‖ ≤ K ∧ ‖fderiv ℝ (excisionSin ρ) s‖ ≤ K := by
  have hc : HasCompactSupport (fderiv ℝ (excisionCos ρ)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport _).trans tsupport_fderiv_excisionCos_subset)
  have hs : HasCompactSupport (fderiv ℝ (excisionSin ρ)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport _).trans tsupport_fderiv_excisionSin_subset)
  obtain ⟨K₁, hK₁⟩ := hc.exists_bound_of_continuous
    ((contDiff_excisionCos ρ).continuous_fderiv (by simp))
  obtain ⟨K₂, hK₂⟩ := hs.exists_bound_of_continuous
    ((contDiff_excisionSin ρ).continuous_fderiv (by simp))
  refine ⟨max K₁ K₂, (norm_nonneg _).trans ((hK₁ 0).trans (le_max_left _ _)),
    fun s ↦ ⟨(hK₁ s).trans (le_max_left _ _), (hK₂ s).trans (le_max_right _ _)⟩⟩

/-- The derivative of `cos θ · sin θ` is bounded. -/
theorem exists_bound_fderiv_excisionCosSin :
    ∃ K ≥ (0 : ℝ), ∀ s, ‖fderiv ℝ (excisionCosSin ρ) s‖ ≤ K := by
  have hc : HasCompactSupport (excisionCosSin ρ) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport _).trans tsupport_excisionCosSin_subset)
  obtain ⟨K, hK⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((contDiff_excisionCosSin ρ).continuous_fderiv (by simp))
  exact ⟨K, (norm_nonneg _).trans (hK 0), hK⟩

/-! ### Cutoff frames with unbounded support -/

section TailFrame

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem norm_fderiv_signedStripTailLength_le (out : Bool) (q : Point) :
    ‖fderiv ℝ (signedStripTailLength out) q‖ ≤ 1 := by
  have hFst : ‖(ContinuousLinearMap.fst ℝ ℝ ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun v ↦ by change ‖v.1‖ ≤ 1 * ‖v‖; simpa only [one_mul] using norm_fst_le v)
  have hf : HasFDerivAt (Prod.fst : Point → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst
  cases out
  · change ‖fderiv ℝ (Prod.fst : Point → ℝ) q‖ ≤ 1
    rwa [hf.fderiv]
  · change ‖fderiv ℝ (fun z : Point ↦ -z.1) q‖ ≤ 1
    have hg : HasFDerivAt (fun z : Point ↦ -z.1) (-(ContinuousLinearMap.fst ℝ ℝ ℝ)) q := hf.neg
    rw [hg.fderiv, norm_neg]
    exact hFst

private theorem norm_fderiv_smul_le' (χ : Point → ℝ) (A : Point → V →L[ℝ] V)
    {z : Point} (hχ : DifferentiableAt ℝ χ z) (hA : DifferentiableAt ℝ A z) :
    ‖fderiv ℝ (fun w ↦ χ w • A w) z‖ ≤
      |χ z| * ‖fderiv ℝ A z‖ + ‖fderiv ℝ χ z‖ * ‖A z‖ := by
  have hF := (hχ.hasFDerivAt.smul hA.hasFDerivAt).fderiv
  change fderiv ℝ (fun w ↦ χ w • A w) z = _ at hF
  rw [hF]
  have hs : ‖χ z • fderiv ℝ A z‖ ≤ |χ z| * ‖fderiv ℝ A z‖ := by
    simpa only [Real.norm_eq_abs] using ContinuousLinearMap.opNorm_smul_le (χ z) (fderiv ℝ A z)
  have hr : ‖(fderiv ℝ χ z).smulRight (A z)‖ ≤ ‖fderiv ℝ χ z‖ * ‖A z‖ :=
    (ContinuousLinearMap.norm_smulRight_apply (fderiv ℝ χ z) (A z)).le
  exact (norm_add_le (χ z • fderiv ℝ A z) ((fderiv ℝ χ z).smulRight (A z))).trans
    (add_le_add hs hr)

/-- **Tail frames.** For a smooth cutoff `χ` of the signed depth, bounded with bounded derivative and
supported beyond `a > start`, the frame `q ↦ χ (depth q) • A q` of a deep frame `A` (smooth on the deep
collar `endDeep out start`, bounded with its derivative there) is smooth on the closed strip, bounded
with its derivative on the open strip, and zero where the depth is at most `a`. -/
theorem exists_bounded_tailFrame (out : Bool) {start a : ℝ} (hsa : start < a) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Ioi a) {c₀ c₁ : ℝ}
    (hc₀ : ∀ s, |χ s| ≤ c₀) (hc₁ : ∀ s, ‖fderiv ℝ χ s‖ ≤ c₁) (A : Point → V →L[ℝ] V)
    (hA : ContDiffOn ℝ ∞ A (endDeep out start))
    {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ q ∈ openStrip, start < signedStripTailLength out q → ‖A q‖ + ‖fderiv ℝ A q‖ ≤ B) :
    ContDiffOn ℝ ∞ (windowFrame out χ A) closedStrip ∧
      (∃ c ≥ (0 : ℝ), ∀ q ∈ openStrip,
        ‖windowFrame out χ A q‖ + ‖fderiv ℝ (windowFrame out χ A) q‖ ≤ c) ∧
      (∀ q, signedStripTailLength out q ≤ a → windowFrame out χ A q = 0) := by
  let dep := signedStripTailLength out
  have hdep : ContDiff ℝ ∞ dep := contDiff_signedStripTailLength out
  let χ' : Point → ℝ := fun q ↦ χ (dep q)
  have hχ' : ContDiff ℝ ∞ χ' := hχ.comp hdep
  let U := {q : Point | start < dep q}
  have hU : IsOpen U := isOpen_lt continuous_const hdep.continuous
  have hc₀' : 0 ≤ c₀ := (abs_nonneg _).trans (hc₀ 0)
  have hc₁' : 0 ≤ c₁ := (norm_nonneg _).trans (hc₁ 0)
  have hχU : tsupport χ' ⊆ U := by
    refine (closure_minimal ?_ ((isClosed_tsupport χ).preimage hdep.continuous)).trans ?_
    · intro q hq
      exact subset_tsupport χ hq
    · intro q hq
      exact hsa.trans (hsupp hq)
  have hχ'D : ∀ q, ‖fderiv ℝ χ' q‖ ≤ c₁ := by
    intro q
    have h := (hχ.differentiable (by simp) (dep q)).hasFDerivAt.comp q
      ((hdep.differentiable (by simp)) q).hasFDerivAt
    change ‖fderiv ℝ (χ ∘ dep) q‖ ≤ c₁
    rw [h.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hc₁ _) (norm_fderiv_signedStripTailLength_le out q) (norm_nonneg _)
        hc₁').trans_eq (mul_one c₁))
  have hzero : ∀ q, dep q ∉ tsupport χ → windowFrame out χ A =ᶠ[𝓝 q] fun _ ↦ 0 :=
    fun q hq ↦ windowFrame_eventually_zero out A hq
  have hsmooth : ContDiffOn ℝ ∞ (windowFrame out χ A) closedStrip := by
    intro q hq
    by_cases hqU : q ∈ U
    · have hN : endDeep out start ∈ 𝓝[closedStrip] q :=
        inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hqU)) self_mem_nhdsWithin
      have hAq : ContDiffWithinAt ℝ ∞ A closedStrip q :=
        (hA q ⟨hqU, hq⟩).mono_of_mem_nhdsWithin hN
      exact hχ'.contDiffWithinAt.smul hAq
    · have hq' : dep q ∉ tsupport χ := fun h' ↦ hqU (hsa.trans (hsupp h'))
      exact (contDiffAt_const.congr_of_eventuallyEq (hzero q hq')).contDiffWithinAt
  refine ⟨hsmooth, ⟨c₀ * B + (c₀ * B + c₁ * B), by positivity, fun q hq ↦ ?_⟩, fun q hq ↦ ?_⟩
  · by_cases hqU : dep q ∈ tsupport χ
    · have hqd : start < dep q := hsa.trans (hsupp hqU)
      have hb := hBound q hq hqd
      have hAn : ‖A q‖ ≤ B := (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ A q))).trans hb
      have hADn : ‖fderiv ℝ A q‖ ≤ B := (le_add_of_nonneg_left (norm_nonneg (A q))).trans hb
      have hN : endDeep out start ∈ 𝓝 q := endDeep_mem_nhds hq hqd
      have hAd := (hA.contDiffAt hN).differentiableAt (by simp)
      have hF : ‖windowFrame out χ A q‖ ≤ c₀ * B := by
        change ‖χ' q • A q‖ ≤ c₀ * B
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hc₀ _) hAn (by positivity) hc₀'
      have hFD : ‖fderiv ℝ (windowFrame out χ A) q‖ ≤ c₀ * B + c₁ * B :=
        (norm_fderiv_smul_le' χ' A (hχ'.differentiable (by simp) q) hAd).trans
          (add_le_add (mul_le_mul (hc₀ _) hADn (by positivity) hc₀')
            (mul_le_mul (hχ'D q) hAn (by positivity) hc₁'))
      exact add_le_add hF hFD
    · have h0 := hzero q hqU
      have hv : windowFrame out χ A q = 0 := h0.self_of_nhds
      have hd : fderiv ℝ (windowFrame out χ A) q = 0 := by
        rw [h0.fderiv_eq]
        exact fderiv_const_apply 0
      have hpos : (0 : ℝ) ≤ c₀ * B + (c₀ * B + c₁ * B) := by positivity
      have h₀ : ‖(0 : V →L[ℝ] V)‖ = 0 := ContinuousLinearMap.opNorm_zero
      have h₁ : ‖(0 : Point →L[ℝ] V →L[ℝ] V)‖ = 0 := ContinuousLinearMap.opNorm_zero
      rw [hv, hd, h₀, h₁, add_zero]
      exact hpos
  · have h0 : χ (dep q) = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦
      (not_lt.2 hq) (hsupp h')
    change χ (dep q) • A q = 0
    rw [h0, zero_smul]

end TailFrame

end JainFirst.Unconditional.Polygon.Caps.Excision
