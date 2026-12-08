module

public import JainFirst.Unconditional.DiscVertexMapClauses.Analytic
public import JainFirst.Unconditional.DiscWindowData.BoundaryWindows
public import JainFirst.NativeInterface.V2.UnaryConfigurationStripTopology
public import JainFirst.NativeStripShiftMass
public import JainFirst.HamiltonianFirstBubbleData
import all JainFirst.Floer.Cards.ClassInvariant3Log

/-!
# Disc-vertex map clauses (B): the boundary window read through the witness chart

Blueprint action `ordinary-low-dimensional-compactification--disc-vertex-map-clauses`.

Write `κ = 2t₀ - 1` (`t₀ ∈ {0, 1}`), `ζ = discToUpper z = i(1 + z)/(1 - z)` and
`stripLog w = -log(-i w)/π + i/2`.

* `stripLog_exp_mul`: `stripLog (exp(-πσ) v) = σ + stripLog v` (the translation `shiftGL σ`).
* `stripLog_windowKappa_mul`: `stripLog (κ (1 + x)) = i t₀ - log(1 + x)/π` for `‖x‖ < 1`; with
  `κ + π s ζ = κ (1 + κπsζ)` and `κπs · Θ(s, ζ) = log(1 + κπsζ)` (`mul_coordChange`) this is
  `i t₀ - κ s Θ(s, ζ)`.
* `boundaryWindowGauge_eq_chart`: the boundary window `boundaryWindowGauge d σ κ (π s)` sends a point
  `z ≠ 1` of the closed disc with `π s ‖ζ‖ < 1` to the point of strip coordinates
  `σ + i t₀ - κ s Θ(s, ζ)` of `d` (the computation of `boundaryWindow_regular`, with the value kept).
* `discToUpper_cayley`: the published Cayley readout `(ζ - i)/(ζ + i)` of
  `PhysicalFirstBubbleComponent.read` inverts `discToUpper`.
* `chart_inr`: the affine chart of a disc witness is `ζ ↦ c - κ s ζ` (lower side `+`, upper side the
  published minus sign).
* `solution_boundaryWindow_eq` (**identification B**): for a native unary configuration `u` with
  converted strip `S = unaryConfigurationStrip … u`, the original solution read through
  `boundaryWindowGauge u.domain (c + Re center) κ (π s)` at `z` equals
  `(S.longitudinalShift c).complexMap (center - κ s Θ(s, ζ))` whenever `Im center = t₀`: the witness
  chart `center - κ s (·)` at the coordinate change `Θ(s, ζ)` of `ζ`, with `Θ(0, ·) = id`.
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscVertexMapClauses

open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.DiscWindowData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### The strip logarithm near a boundary centre -/

/-- The strip logarithm turns a positive dilation `exp(-πσ)` into the translation by `σ`. -/
theorem stripLog_exp_mul (σ : ℝ) {v : ℂ} (hv : v ≠ 0) :
    stripLog (((Real.exp (-Real.pi * σ) : ℝ) : ℂ) * v) = σ + stripLog v := by
  have hI : -I * v ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hv
  have h1 : -I * (((Real.exp (-Real.pi * σ) : ℝ) : ℂ) * v) =
      ((Real.exp (-Real.pi * σ) : ℝ) : ℂ) * (-I * v) := by ring
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [stripLog, stripLog, h1, Complex.log_ofReal_mul (Real.exp_pos _) hI, Real.log_exp]
  field_simp
  push_cast
  ring

/-- The square of the window centre `κ = 2t₀ - 1` is `1`. -/
theorem windowKappa_sq {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    ((2 * t₀ - 1 : ℝ) : ℂ) * ((2 * t₀ - 1 : ℝ) : ℂ) = 1 := by
  rcases ht₀ with rfl | rfl <;> push_cast <;> ring

/-- **The strip logarithm at the boundary centre.** For `‖x‖ < 1`,
`stripLog (κ (1 + x)) = i t₀ - log(1 + x)/π` with `κ = 2t₀ - 1`, `t₀ ∈ {0, 1}`. -/
theorem stripLog_windowKappa_mul {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) {x : ℂ} (hx : ‖x‖ < 1) :
    stripLog (((2 * t₀ - 1 : ℝ) : ℂ) * (1 + x)) =
      (t₀ : ℂ) * I - Complex.log (1 + x) / (Real.pi : ℂ) := by
  have hre := one_add_re_pos hx
  have hx0 : (1 + x) ≠ 0 := fun h ↦ by rw [h, zero_re] at hre; exact lt_irrefl _ hre
  have harg : |(1 + x).arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have harg' := abs_lt.1 harg
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rcases ht₀ with rfl | rfl
  · have h1 : -I * (((2 * 0 - 1 : ℝ) : ℂ) * (1 + x)) = I * (1 + x) := by push_cast; ring
    have hlog : Complex.log (I * (1 + x)) = Complex.log I + Complex.log (1 + x) :=
      Complex.log_mul I_ne_zero hx0 (by
        rw [arg_I]
        constructor <;> linarith [Real.pi_pos])
    rw [stripLog, h1, hlog, log_I]
    field_simp
    push_cast
    ring
  · have h1 : -I * (((2 * 1 - 1 : ℝ) : ℂ) * (1 + x)) = -I * (1 + x) := by push_cast; ring
    have hlog : Complex.log (-I * (1 + x)) = Complex.log (-I) + Complex.log (1 + x) :=
      Complex.log_mul (neg_ne_zero.2 I_ne_zero) hx0 (by
        rw [arg_neg_I]
        constructor <;> linarith [Real.pi_pos])
    rw [stripLog, h1, hlog, log_neg_I]
    field_simp
    push_cast
    ring

/-- The disc point is read back from its upper half-plane coordinate by the published Cayley map. -/
theorem discToUpper_cayley {z : ℂ} (hz : z ≠ 1) :
    (discToUpper z - I) / (discToUpper z + I) = z := by
  have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have hsum : discToUpper z + I = 2 * I / (1 - z) := by
    rw [discToUpper]
    field_simp
    ring
  have hden : discToUpper z + I ≠ 0 := by
    rw [hsum]
    exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) h1
  rw [div_eq_iff hden, discToUpper]
  field_simp
  ring

/-! ### The window read -/

/-- **The exact window value.** For a domain `d`, a translation `σ`, a centre `κ = 2t₀ - 1`, a
positive width `π s` and a point `z ≠ 1` of the closed disc with `π s ‖ζ‖ < 1`
(`ζ = discToUpper z`), the boundary window sends `z` to the point of strip coordinate
`σ + stripLog (κ + π s ζ) = σ + i t₀ - κ s Θ(s, ζ)` of `d` (`Θ = coordChange κ`). -/
theorem boundaryWindowGauge_eq_chart (d : PolygonDomain 1) (σ : ℝ) {t₀ : ℝ}
    (ht₀ : t₀ = 0 ∨ t₀ = 1) {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ closedDisc) (hz1 : z ≠ 1)
    (hsmall : Real.pi * s * ‖discToUpper z‖ < 1) :
    ∃ p ∈ JainFirst.Floer.closedStrip,
      boundaryWindowGauge d σ ((2 * t₀ - 1 : ℝ) : ℂ) (Real.pi * s) (z : OnePoint ℂ) =
        (unaryFullStripChart d p : OnePoint ℂ) ∧
      (p.1 : ℂ) + (p.2 : ℂ) * I =
        (σ : ℂ) + (t₀ : ℂ) * I - ((2 * t₀ - 1 : ℝ) : ℂ) * (s : ℂ) *
          coordChange ((2 * t₀ - 1 : ℝ) : ℂ) (s, discToUpper z) := by
  set κ : ℂ := ((2 * t₀ - 1 : ℝ) : ℂ) with hκ
  set ζ := discToUpper z with hζ
  have hε : 0 < Real.pi * s := mul_pos Real.pi_pos hs
  have hκ1 : ‖κ‖ = 1 := (centre_spec ht₀).1
  set x : ℂ := κ * Real.pi * s * ζ with hx
  have hxn : ‖x‖ < 1 := by
    rw [hx, norm_mul, norm_mul, norm_mul, hκ1, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hs]
    exact hsmall
  have hsplit : κ + ((Real.pi * s : ℝ) : ℂ) * ζ = κ * (1 + x) := by
    rw [hx]
    push_cast
    linear_combination (-(Real.pi : ℂ) * s * ζ) * windowKappa_sq ht₀
  have hre := one_add_re_pos hxn
  have hx0 : (1 + x) ≠ 0 := fun h ↦ by rw [h, zero_re] at hre; exact lt_irrefl _ hre
  have hκ0 : κ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hκ1
    exact zero_ne_one hκ1
  have hne : κ + ((Real.pi * s : ℝ) : ℂ) * ζ ≠ 0 := by
    rw [hsplit]
    exact mul_ne_zero hκ0 hx0
  set w₁ : ℂ := κ + ((Real.pi * s : ℝ) : ℂ) * ζ with hw₁
  set w : ℂ := ((Real.exp (-Real.pi * σ) : ℝ) : ℂ) * w₁ with hw
  have him : 0 ≤ w.im := by
    have h₁ : 0 ≤ w₁.im := by
      rw [hw₁, Complex.add_im, (centre_spec ht₀).2.1, zero_add, Complex.im_ofReal_mul]
      exact mul_nonneg hε.le (discToUpper_im_nonneg hz)
    rw [hw, Complex.im_ofReal_mul]
    exact mul_nonneg (Real.exp_pos _).le h₁
  have hw0 : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hne
  refine ⟨((stripLog w).re, (stripLog w).im), stripLog_im_mem him, ?_, ?_⟩
  · rw [boundaryWindowGauge, Diffeomorph.constSmul_apply, boundaryWindowGL, mul_smul, mul_smul,
      mul_smul, cayleyGL_inv_smul_coe hz1, rescaleGL_smul_coe κ hε.ne', shiftGL_smul_coe]
    rw [← upperGL_smul_stripExp d (stripLog_im_mem him)]
    congr 2
    exact (stripExp_stripLog hw0).symm
  · have hre' : ((stripLog w).re : ℂ) + ((stripLog w).im : ℂ) * I = stripLog w := by
      simp
    rw [hre', hw, stripLog_exp_mul σ hne, hsplit, stripLog_windowKappa_mul ht₀ hxn]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hmul := mul_coordChange κ s ζ
    rw [← hmul]
    field_simp
    ring

/-! ### The window read of a native unary configuration -/

section Native

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- The affine chart of a disc component of a first-bubble witness: `ζ ↦ c - κ s ζ` with
`κ = 2t₀ - 1` (`+` on the lower side, the published minus sign on the upper side). -/
theorem chart_inr {L' : Set M} {J' : SmoothAlmostComplexStructure I M}
    (d : HolomorphicDisc I L' J') (upper : Bool) (c : ℂ) (s : ℝ) (ζ : ℂ) :
    StripCompactness.PhysicalFirstBubbleComponent.chart
        (Sum.inr d : StripCompactness.PhysicalFirstBubbleComponent L' J') upper c s ζ =
      c - ((2 * (if upper then 1 else 0 : ℝ) - 1 : ℝ) : ℂ) * (s : ℂ) * ζ := by
  cases upper
  · simp only [StripCompactness.PhysicalFirstBubbleComponent.chart, Bool.false_eq_true,
      ↓reduceIte, Complex.real_smul]
    push_cast
    ring
  · simp only [StripCompactness.PhysicalFirstBubbleComponent.chart, ↓reduceIte,
      Complex.real_smul]
    push_cast
    ring

/-- **Identification (B), pointwise.** For a native unary configuration `um` with converted strip
`S` (`unaryConfigurationStrip`), a shift `cm`, a centre `center` on the boundary line `Im = t₀`, a
scale `s > 0` and a point `z ≠ 1` of the closed disc with `π s ‖ζ‖ < 1` (`ζ = discToUpper z`): the
original solution read through the boundary window
`boundaryWindowGauge um.domain (cm + Re center) (2t₀ - 1) (π s)` at `z` is the shifted strip
`S.longitudinalShift cm` read at `center - κ s Θ(s, ζ)`, i.e. the affine witness chart at the
coordinate change `Θ(s, ζ)` of `ζ`. -/
theorem solution_boundaryWindow_eq (D : NativeInterface.Geometry (form := form) L) (a b : O)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D (![a, b] : Fin 2 → O) d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (input output : D.Generators a b)
    (um : D.Configurations ![a, b] (unaryInputs D a b input) output) (cm : ℝ) (center : ℂ)
    {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) (hcenter : center.im = t₀) {s : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : z ∈ closedDisc) (hz1 : z ≠ 1) (hsmall : Real.pi * s * ‖discToUpper z‖ < 1) :
    (boundaryWindowGauge um.val.1 (cm + center.re) ((2 * t₀ - 1 : ℝ) : ℂ) (Real.pi * s)
        (z : OnePoint ℂ)).elim (um.val.2.solution.toFun 0) um.val.2.solution.toFun =
      ((unaryConfigurationStrip D a b input output hData um).val.longitudinalShift cm).complexMap
        (center - ((2 * t₀ - 1 : ℝ) : ℂ) * (s : ℂ) *
          coordChange ((2 * t₀ - 1 : ℝ) : ℂ) (s, discToUpper z)) := by
  obtain ⟨p, hp, hg, hpc⟩ := boundaryWindowGauge_eq_chart um.val.1 (cm + center.re) ht₀ hs hz hz1
    hsmall
  rw [hg, Strip.longitudinalShift_complexMap]
  have hrb := (unaryConfigurationStrip_readback D a b input output hData um).2.2.2 hp
  have hq : center - ((2 * t₀ - 1 : ℝ) : ℂ) * (s : ℂ) *
      coordChange ((2 * t₀ - 1 : ℝ) : ℂ) (s, discToUpper z) + (cm : ℂ) =
        (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    rw [hpc]
    have hc : center = (center.re : ℂ) + (t₀ : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hcenter]
    push_cast
    linear_combination hc
  change _ = stripMap _ (Complex.equivRealProdCLM _)
  rw [hq]
  have hp' : Complex.equivRealProdCLM ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) = p := by
    simp [Complex.equivRealProdCLM_apply]
  rw [hp', hrb]
  rfl

end Native

end JainFirst.Unconditional.DiscVertexMapClauses
