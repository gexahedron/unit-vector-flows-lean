module

public import JainFirst.Unconditional.Polygon.Caps.Excision.StripIdentities
public import JainFirst.Native.BlockF2FibreFieldBounds

/-!
# The cutoffs of GZ on the strip body (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9): the rotation by
`θ = excisionAngle 1` on the two necks of the strip body `Z` (coordinates `s` of `R.strip i₁`, shift `τ ≥ 0`
of the output chart):

* input neck `s ∈ [1, 2]`: `gzCosIn s = cos θ(s)`, `gzSinIn s = sin θ(s)`;
* output neck `−s − τ ∈ [1, 2]`: `gzCosOut τ s = cos θ(−s − τ)`, `gzSinOut τ s = sin θ(−s − τ)`;
* body `gzBody τ s = gzCosIn s · gzCosOut τ s` (zero for `s ≥ 2` and `s ≤ −2 − τ`);
* `gzBody_sq_add`: `gzBody² + gzSinIn² + gzSinOut² = 1`, and the products on the necks
  (`gzBody_mul_sinIn`, `gzBody_mul_sinOut`, `gzSinIn_mul_sinOut`);
* the scalar strip frames `sframe f q = f q.1 • 1` (`windowFrame false`), their jet algebra
  (`sframe_jet_mul`, `sframe_jet_add`, `sframe_jet_one`), and the shifted body frame `capBodyFrame σ τ`
  (`p ↦ gzBody τ (p.1 + σ) • 1`) of the input cap end shifted by `σ`, with the tail-frame properties needed by
  `readEndW1p` / `writeEndW1pInv`.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Excision JainFirst.Unconditional.Polygon.Centre
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

/-! ### The cutoffs -/

/-- `cos θ` of the input neck. -/
@[expose] def gzCosIn (s : ℝ) : ℝ := excisionCos 1 s

/-- `sin θ` of the input neck. -/
@[expose] def gzSinIn (s : ℝ) : ℝ := excisionSin 1 s

/-- `cos θ` of the output neck (output depth `−s − τ`). -/
@[expose] def gzCosOut (τ s : ℝ) : ℝ := excisionCos 1 (-s - τ)

/-- `sin θ` of the output neck. -/
@[expose] def gzSinOut (τ s : ℝ) : ℝ := excisionSin 1 (-s - τ)

/-- **The body cutoff** `gzCosIn · gzCosOut`. -/
@[expose] def gzBody (τ s : ℝ) : ℝ := gzCosIn s * gzCosOut τ s

variable {τ : ℝ}

theorem contDiff_gzCosIn : ContDiff ℝ ∞ gzCosIn := contDiff_excisionCos 1

theorem contDiff_gzSinIn : ContDiff ℝ ∞ gzSinIn := contDiff_excisionSin 1

theorem contDiff_gzCosOut (τ : ℝ) : ContDiff ℝ ∞ (gzCosOut τ) :=
  (contDiff_excisionCos 1).comp (contDiff_id.neg.sub contDiff_const)

theorem contDiff_gzSinOut (τ : ℝ) : ContDiff ℝ ∞ (gzSinOut τ) :=
  (contDiff_excisionSin 1).comp (contDiff_id.neg.sub contDiff_const)

theorem contDiff_gzBody (τ : ℝ) : ContDiff ℝ ∞ (gzBody τ) :=
  contDiff_gzCosIn.mul (contDiff_gzCosOut τ)

theorem gzSinIn_of_le {s : ℝ} (hs : s ≤ 1) : gzSinIn s = 0 := excisionSin_of_le (ρ := 1) hs

theorem gzCosIn_of_le {s : ℝ} (hs : s ≤ 1) : gzCosIn s = 1 := excisionCos_of_le (ρ := 1) hs

theorem gzCosIn_of_ge {s : ℝ} (hs : 2 ≤ s) : gzCosIn s = 0 :=
  excisionCos_of_ge (ρ := 1) (by linarith)

theorem gzSinIn_of_ge {s : ℝ} (hs : 2 ≤ s) : gzSinIn s = 1 :=
  excisionSin_of_ge (ρ := 1) (by linarith)

theorem gzSinOut_of_ge {s : ℝ} (hs : -1 - τ ≤ s) : gzSinOut τ s = 0 :=
  excisionSin_of_le (ρ := 1) (by linarith)

theorem gzCosOut_of_ge {s : ℝ} (hs : -1 - τ ≤ s) : gzCosOut τ s = 1 :=
  excisionCos_of_le (ρ := 1) (by linarith)

theorem gzCosOut_of_le {s : ℝ} (hs : s ≤ -2 - τ) : gzCosOut τ s = 0 :=
  excisionCos_of_ge (ρ := 1) (by linarith)

theorem gzSinOut_of_le {s : ℝ} (hs : s ≤ -2 - τ) : gzSinOut τ s = 1 :=
  excisionSin_of_ge (ρ := 1) (by linarith)

theorem gzBody_of_ge {s : ℝ} (hs : 2 ≤ s) : gzBody τ s = 0 := by
  rw [gzBody, gzCosIn_of_ge hs, zero_mul]

theorem gzBody_of_le {s : ℝ} (hs : s ≤ -2 - τ) : gzBody τ s = 0 := by
  rw [gzBody, gzCosOut_of_le hs, mul_zero]

theorem abs_gzBody_le (s : ℝ) : |gzBody τ s| ≤ 1 := by
  rw [gzBody, abs_mul]
  have h1 := abs_excisionCos_le_one (ρ := 1) s
  have h2 := abs_excisionCos_le_one (ρ := 1) (-s - τ)
  simp only [gzCosIn, gzCosOut]
  nlinarith [abs_nonneg (excisionCos 1 s), abs_nonneg (excisionCos 1 (-s - τ))]

/-- **The partition of unity on the strip body.** -/
theorem gzBody_sq_add (hτ : 0 ≤ τ) (s : ℝ) :
    gzBody τ s ^ 2 + gzSinIn s ^ 2 + gzSinOut τ s ^ 2 = 1 := by
  by_cases hs : s ≤ 1
  · rw [gzBody, gzCosIn_of_le hs, gzSinIn_of_le hs, one_mul]
    have := excisionCos_sq_add_sin_sq (ρ := 1) (-s - τ)
    simp only [gzCosOut, gzSinOut]
    linarith
  · rw [gzBody, gzSinOut_of_ge (show -1 - τ ≤ s by linarith), gzCosOut_of_ge (show -1 - τ ≤ s by linarith),
      mul_one]
    have := excisionCos_sq_add_sin_sq (ρ := 1) s
    simp only [gzCosIn, gzSinIn]
    linarith

theorem gzBody_mul_sinIn (hτ : 0 ≤ τ) (s : ℝ) : gzBody τ s * gzSinIn s = gzCosIn s * gzSinIn s := by
  by_cases hs : s ≤ 1
  · rw [gzSinIn_of_le hs, mul_zero, mul_zero]
  · rw [gzBody, gzCosOut_of_ge (show -1 - τ ≤ s by linarith), mul_one]

theorem gzBody_mul_sinOut (hτ : 0 ≤ τ) (s : ℝ) :
    gzBody τ s * gzSinOut τ s = gzCosOut τ s * gzSinOut τ s := by
  by_cases hs : -1 - τ ≤ s
  · rw [gzSinOut_of_ge hs, mul_zero, mul_zero]
  · rw [gzBody, gzCosIn_of_le (show s ≤ 1 by linarith), one_mul]

theorem gzSinIn_mul_sinOut (hτ : 0 ≤ τ) (s : ℝ) : gzSinIn s * gzSinOut τ s = 0 := by
  by_cases hs : s ≤ 1
  · rw [gzSinIn_of_le hs, zero_mul]
  · rw [gzSinOut_of_ge (show -1 - τ ≤ s by linarith), mul_zero]

/-! ### Scalar strip frames and their jets -/

section Frames

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The scalar strip frame** `q ↦ f q.1 • 1`. -/
abbrev sframe (f : ℝ → ℝ) : Point → V →L[ℝ] V :=
  windowFrame false f (fun _ ↦ ContinuousLinearMap.id ℝ V)

theorem sframe_apply (f : ℝ → ℝ) (q : Point) (v : V) : sframe f q v = f q.1 • v := rfl

theorem differentiable_sframe {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Differentiable ℝ (sframe (V := V) f) := differentiable_windowFrame_id false hf

theorem contDiff_sframe {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (sframe (V := V) f) :=
  (hf.comp (contDiff_signedStripTailLength false)).smul contDiff_const

/-- The jet of a scalar frame: `(f a, f b + f' a, f c)`. -/
theorem sframe_jet {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (q : Point) (j : V × V × V) :
    stripFibreJetField (sframe f) q j =
      (f q.1 • j.1, f q.1 • j.2.1 + deriv f q.1 • j.1, f q.1 • j.2.2) := by
  have hd : HasFDerivAt (sframe (V := V) f)
      ((fderiv ℝ f q.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) |>.smulRight
        (ContinuousLinearMap.id ℝ V)) q := by
    have h1 : HasFDerivAt (fun r : Point ↦ f r.1) ((fderiv ℝ f q.1).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
      ((hf.differentiable (by simp)) q.1).hasFDerivAt.comp q (hasFDerivAt_fst)
    exact h1.smul_const (ContinuousLinearMap.id ℝ V)
  rw [stripFibreJetField_apply, hd.fderiv]
  simp only [sframe_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.id_apply, smul_apply]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · rfl
  · simp

/-- **Products of scalar frames on jets.** -/
theorem sframe_jet_mul {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (q : Point)
    (j : V × V × V) :
    stripFibreJetField (sframe f) q (stripFibreJetField (sframe g) q j) =
      stripFibreJetField (sframe (fun s ↦ f s * g s)) q j := by
  rw [stripFibreJetField_comp _ _ (differentiable_sframe hf q) (differentiable_sframe hg q)]
  have h : (fun r ↦ (sframe (V := V) f r).comp (sframe g r)) = sframe (fun s ↦ f s * g s) := by
    funext r
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, sframe_apply, smul_smul]
  rw [h]

/-- **Sums of scalar frames on jets.** -/
theorem sframe_jet_add {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (q : Point)
    (j : V × V × V) :
    stripFibreJetField (sframe f) q j + stripFibreJetField (sframe g) q j =
      stripFibreJetField (sframe (fun s ↦ f s + g s)) q j := by
  rw [sframe_jet hf, sframe_jet hg, sframe_jet (hf.add hg)]
  have hd : deriv (fun s ↦ f s + g s) q.1 = deriv f q.1 + deriv g q.1 :=
    deriv_add ((hf.differentiable (by simp)) q.1) ((hg.differentiable (by simp)) q.1)
  rw [hd]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, add_smul]
  · simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  · simp only [Prod.snd_add, add_smul]

/-- **The constant frame `1` is the identity on jets.** -/
theorem sframe_jet_one (q : Point) (j : V × V × V) :
    stripFibreJetField (sframe (V := V) (fun _ ↦ (1 : ℝ))) q j = j := by
  rw [sframe_jet contDiff_const]
  simp

/-- Scalar frames with the same germ have the same jets. -/
theorem sframe_jet_congr {f g : ℝ → ℝ} {q : Point} (h : f =ᶠ[𝓝 q.1] g) :
    stripFibreJetField (sframe (V := V) f) q = stripFibreJetField (sframe g) q := by
  apply stripFibreJetField_congr
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds h] with r hr
  simp only [mem_preimage] at hr
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [sframe_apply, sframe_apply, hr]

/-- A scalar frame which is constant near `q.1` acts on jets by the constant. -/
theorem sframe_jet_of_eventually_const {f : ℝ → ℝ} {q : Point} {c : ℝ} (h : f =ᶠ[𝓝 q.1] fun _ ↦ c)
    (j : V × V × V) : stripFibreJetField (sframe f) q j = c • j := by
  rw [sframe_jet_congr h, sframe_jet contDiff_const]
  simp only [deriv_const', zero_smul, add_zero]
  rfl

/-- The frame bound `‖f q.1 • 1‖ + ‖D(f q.1 • 1)‖ ≤ c₀ + c₁`. -/
theorem sframe_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {c₀ c₁ : ℝ} (hc₀ : ∀ s, |f s| ≤ c₀)
    (hc₁ : ∀ s, ‖fderiv ℝ f s‖ ≤ c₁) (q : Point) :
    ‖sframe (V := V) f q‖ + ‖fderiv ℝ (sframe (V := V) f) q‖ ≤ c₀ + c₁ := by
  have hd : HasFDerivAt (sframe (V := V) f)
      (((fderiv ℝ f q.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight
        (ContinuousLinearMap.id ℝ V)) q := by
    have h1 : HasFDerivAt (fun r : Point ↦ f r.1) ((fderiv ℝ f q.1).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
      ((hf.differentiable (by simp)) q.1).hasFDerivAt.comp q (hasFDerivAt_fst)
    exact h1.smul_const (ContinuousLinearMap.id ℝ V)
  rw [hd.fderiv]
  refine add_le_add ?_ ?_
  · calc ‖sframe (V := V) f q‖ = ‖f q.1 • ContinuousLinearMap.id ℝ V‖ := rfl
      _ ≤ |f q.1| * 1 := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
      _ ≤ c₀ := by rw [mul_one]; exact hc₀ _
  · calc ‖((fderiv ℝ f q.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight
          (ContinuousLinearMap.id ℝ V)‖
        ≤ ‖(fderiv ℝ f q.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)‖ *
            ‖ContinuousLinearMap.id ℝ V‖ := (ContinuousLinearMap.norm_smulRight_apply _ _).le
      _ ≤ (‖fderiv ℝ f q.1‖ * 1) * 1 := by
          refine mul_le_mul ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (norm_nonneg _)))
            ContinuousLinearMap.norm_id_le (norm_nonneg _) (by positivity)
      _ ≤ c₁ := by rw [mul_one, mul_one]; exact hc₁ _

/-- **The essential bound of a scalar frame** with bounded value and derivative. -/
theorem memLp_top_sframe {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {c₀ c₁ : ℝ} (hc₀ : ∀ s, |f s| ≤ c₀)
    (hc₁ : ∀ s, ‖fderiv ℝ f s‖ ≤ c₁) :
    MemLp (stripFibreJetField (sframe (V := V) f)) ∞ μ :=
  JainFirst.Native.Slice.Block.memLp_top_stripFibreJetField_of_bound _ ((contDiff_sframe hf).contDiffOn.of_le (by simp)) _
    fun q _ ↦ sframe_bound hf hc₀ hc₁ q

end Frames

end JainFirst.Unconditional.Polygon.Caps.Degree
