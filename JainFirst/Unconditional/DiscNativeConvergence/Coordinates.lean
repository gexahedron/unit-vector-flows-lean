module

public import JainFirst.Unconditional.DiscNativeConvergence.MobiusDisc
public import JainFirst.Unconditional.Extraction.LevelChartConvergence
public import JainFirst.LagrangianBoundaryEnergy
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import all JainFirst.StripCompactnessRescaling

/-!
# Disc native convergence, C: the moving coordinates of the two readings

Blueprint action `collar-coverage--disc-native-convergence`.

The two strip-level readings read the gauged native maps through explicit coordinates depending
smoothly on parameters that tend to the identity value.

* **Root.** `rootRead d v z = upperRead d (nearId v.1 (e^{-π v.2} · stripExp z))`: a strip point `z`,
  translated by `v.2` (exponential factor `e^{-π v.2}`), moved by the near-identity Möbius map
  `nearId (p, q) w = (w + p)/(q w + 1)` and read in the domain `d` through its half-plane chart. At
  `v = 0` it is the strip chart of `d` (`rootRead_zero`). Jointly smooth on `rootWindow ∩ univ ×ˢ
  complexStrip` with values in the closed disc (`contDiffOn_rootRead`, `rootRead_mem_closedDisc`).
* **Disc.** `discRead κ v ζ = cayley (discXi κ v ζ)`, `discXi κ (ε, ν) ζ = X / (1 - ν X)`,
  `X = discX κ (ε, ν) ζ = ζ · expSlope (κ ε ζ)` with `expSlope = dslope exp 0` (so
  `κ ε X = exp (κ ε ζ) - 1`): the half-plane point `ζ` of a rescaled strip point, read through the
  strip exponential and the residual Möbius map of the disc gauge. At `v = 0` it is the Cayley map
  `ζ ↦ (ζ - i)/(ζ + i)` (`discRead_zero`). Jointly smooth on `discWindow κ ∩ univ ×ˢ boundaryHalfPlane`
  with values in the closed disc, never `1` at `v = 0` (`contDiffOn_discRead`, `discRead_mem_closedDisc`,
  `discRead_zero_ne_one`), for `|κ| = 1`.
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology TauCeti
open JainFirst.Floer JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence
  JainFirst.StripCompactness
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscNativeConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### The strip exponential as a function of a complex strip point -/

theorem stripExp_re_im (z : ℂ) : stripExp z.re z.im = -Complex.exp (-(Real.pi : ℂ) * z) := by
  rw [stripExp_eq]
  congr 3
  exact Complex.re_add_im z

theorem contDiff_stripExp_re_im : ContDiff ℝ ∞ (fun z : ℂ ↦ stripExp z.re z.im) := by
  have h : (fun z : ℂ ↦ stripExp z.re z.im) = fun z ↦ -Complex.exp (-(Real.pi : ℂ) * z) :=
    funext stripExp_re_im
  rw [h]
  have h2 : ContDiff ℂ ∞ (fun z : ℂ ↦ -Complex.exp (-(Real.pi : ℂ) * z)) :=
    (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).neg
  exact h2.restrict_scalars ℝ

/-- Division of smooth complex-valued maps on a real normed space. -/
theorem contDiffAt_div' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℂ} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hx : g x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y ↦ f y / g y) x := by
  have hdiv : ContDiffAt ℂ ∞ (fun p : ℂ × ℂ ↦ p.1 / p.2) (f x, g x) :=
    contDiffAt_fst.div contDiffAt_snd hx
  exact (hdiv.restrict_scalars ℝ).comp x (hf.prodMk hg)

theorem stripExp_re_im_im_nonneg {z : ℂ} (hz : z ∈ complexStrip) : 0 ≤ (stripExp z.re z.im).im :=
  stripExp_im_nonneg (s := z.re) (show z.im ∈ Icc (0 : ℝ) 1 from hz)

/-! ### Half-plane reads of a unary domain -/

theorem upperGauge_ne_infty (d : PolygonDomain 1) {w : ℂ} (hw : 0 ≤ w.im) :
    upperGauge d (w : OnePoint ℂ) ≠ OnePoint.infty := by
  rw [upperGauge_apply, upperGL_smul_coe_of_im_nonneg d hw]
  exact OnePoint.coe_ne_infty _

theorem contDiffAt_upperRead (d : PolygonDomain 1) {w : ℂ} (hw : 0 ≤ w.im) :
    ContDiffAt ℝ ∞ (upperRead d) w :=
  Extraction.contDiffAt_affineRead (upperGauge d) (upperGauge_ne_infty d hw)

/-- The half-plane read of a unary domain sends the closed upper half-plane into the closed disc
(`0` goes to the puncture `1`). -/
theorem upperRead_mem_closedDisc (d : PolygonDomain 1) {w : ℂ} (hw : 0 ≤ w.im) :
    upperRead d w ∈ closedDisc := by
  by_cases h0 : w = 0
  · subst h0
    have h := upperGL_smul_coe_of_im_nonneg d (w := 0) le_rfl
    rw [upperGL_smul_zero] at h
    rw [← OnePoint.coe_injective h]
    exact sphere_subset_closedBall (d.puncture_mem_discBoundary 1)
  · exact (upperRead_mem_surface d hw h0).1

/-! ### The root reading -/

/-- The near-identity Möbius map `w ↦ (w + p)/(q w + 1)`. -/
def nearId (a : ℝ × ℝ) (w : ℂ) : ℂ := (w + a.1) / ((a.2 : ℂ) * w + 1)

/-- The exponential coordinate of a strip point translated by `δ`. -/
def shiftedExp (δ : ℝ) (z : ℂ) : ℂ := ((Real.exp (-Real.pi * δ) : ℝ) : ℂ) * stripExp z.re z.im

/-- **The root reading.** -/
def rootRead (d : PolygonDomain 1) (v : (ℝ × ℝ) × ℝ) (z : ℂ) : ℂ :=
  upperRead d (nearId v.1 (shiftedExp v.2 z))

/-- The open set of parameters and points on which the root reading is used. -/
def rootWindow : Set (((ℝ × ℝ) × ℝ) × ℂ) :=
  {pz | (pz.1.1.2 : ℂ) * shiftedExp pz.1.2 pz.2 + 1 ≠ 0 ∧ pz.1.1.1 * pz.1.1.2 < 1}

theorem contDiff_shiftedExp : ContDiff ℝ ∞ (fun pz : ((ℝ × ℝ) × ℝ) × ℂ ↦ shiftedExp pz.1.2 pz.2) := by
  have h1 : ContDiff ℝ ∞ (fun pz : ((ℝ × ℝ) × ℝ) × ℂ ↦ ((Real.exp (-Real.pi * pz.1.2) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_snd.comp contDiff_fst)))
  exact h1.mul (contDiff_stripExp_re_im.comp contDiff_snd)

theorem isOpen_rootWindow : IsOpen rootWindow := by
  have hq : Continuous (fun pz : ((ℝ × ℝ) × ℝ) × ℂ ↦ ((pz.1.1.2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
  have hc : Continuous (fun pz : ((ℝ × ℝ) × ℝ) × ℂ ↦
      (pz.1.1.2 : ℂ) * shiftedExp pz.1.2 pz.2 + 1) :=
    (hq.mul contDiff_shiftedExp.continuous).add continuous_const
  have hpq : Continuous (fun pz : ((ℝ × ℝ) × ℝ) × ℂ ↦ pz.1.1.1 * pz.1.1.2) :=
    (continuous_fst.comp (continuous_fst.comp continuous_fst)).mul
      (continuous_snd.comp (continuous_fst.comp continuous_fst))
  exact (isOpen_ne_fun hc continuous_const).inter (isOpen_lt hpq continuous_const)

theorem shiftedExp_im_nonneg (δ : ℝ) {z : ℂ} (hz : z ∈ complexStrip) : 0 ≤ (shiftedExp δ z).im := by
  rw [shiftedExp, Complex.im_ofReal_mul]
  exact mul_nonneg (Real.exp_pos _).le (stripExp_re_im_im_nonneg hz)

theorem nearId_im_nonneg' {a : ℝ × ℝ} (ha : a.1 * a.2 ≤ 1) {w : ℂ} (hw : 0 ≤ w.im) :
    0 ≤ (nearId a w).im :=
  nearId_im_nonneg ha hw

theorem contDiffAt_nearId_shiftedExp {pz : ((ℝ × ℝ) × ℝ) × ℂ}
    (hpz : (pz.1.1.2 : ℂ) * shiftedExp pz.1.2 pz.2 + 1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun pz : ((ℝ × ℝ) × ℝ) × ℂ ↦ nearId pz.1.1 (shiftedExp pz.1.2 pz.2)) pz := by
  have hp : ContDiff ℝ ∞ (fun pz : ((ℝ × ℝ) × ℝ) × ℂ ↦ ((pz.1.1.1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp (contDiff_fst.comp contDiff_fst))
  have hq : ContDiff ℝ ∞ (fun pz : ((ℝ × ℝ) × ℝ) × ℂ ↦ ((pz.1.1.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))
  exact contDiffAt_div' ((contDiff_shiftedExp.add hp).contDiffAt)
    (((hq.mul contDiff_shiftedExp).add contDiff_const).contDiffAt) hpz

/-- The root reading is jointly smooth on its window, for strip points. -/
theorem contDiffOn_rootRead (d : PolygonDomain 1) :
    ContDiffOn ℝ ∞ (fun pz : ((ℝ × ℝ) × ℝ) × ℂ ↦ rootRead d pz.1 pz.2)
      (rootWindow ∩ univ ×ˢ complexStrip) := by
  intro pz hpz
  have him : 0 ≤ (nearId pz.1.1 (shiftedExp pz.1.2 pz.2)).im :=
    nearId_im_nonneg' hpz.1.2.le (shiftedExp_im_nonneg _ hpz.2.2)
  exact ((contDiffAt_upperRead d him).comp pz
    (contDiffAt_nearId_shiftedExp hpz.1.1)).contDiffWithinAt

/-- The root reading has values in the closed disc on its window, for strip points. -/
theorem rootRead_mem_closedDisc (d : PolygonDomain 1) :
    MapsTo (fun pz : ((ℝ × ℝ) × ℝ) × ℂ ↦ rootRead d pz.1 pz.2)
      (rootWindow ∩ univ ×ˢ complexStrip) closedDisc := fun _ hpz ↦
  upperRead_mem_closedDisc d
    (nearId_im_nonneg' hpz.1.2.le (shiftedExp_im_nonneg _ hpz.2.2))

theorem mem_rootWindow_zero (z : ℂ) : ((((0 : ℝ), (0 : ℝ)), (0 : ℝ)), z) ∈ rootWindow := by
  refine ⟨?_, by norm_num⟩
  simp

/-- At the zero parameter the root reading is the strip chart. -/
theorem rootRead_zero (d : PolygonDomain 1) {z : ℂ} (hz : z ∈ complexStrip) :
    rootRead d ((0, 0), 0) z = UnaryStrip.unaryFullStripChart d (z.re, z.im) := by
  have h1 : nearId ((0 : ℝ), (0 : ℝ)) (shiftedExp 0 z) = stripExp z.re z.im := by
    simp [nearId, shiftedExp]
  rw [rootRead, h1]
  exact upperRead_stripExp d (p := (z.re, z.im)) (show z.im ∈ Icc (0 : ℝ) 1 from hz)

/-! ### The disc reading -/

/-- The divided exponential `x ↦ (exp x - 1)/x`, with its removable value `1` at `0`. -/
def expSlope : ℂ → ℂ := dslope Complex.exp 0

theorem expSlope_zero : expSlope 0 = 1 := by
  rw [expSlope, dslope_same, Complex.deriv_exp, Complex.exp_zero]

theorem mul_expSlope (x : ℂ) : x * expSlope x = Complex.exp x - 1 := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [expSlope, dslope_of_ne _ hx, slope_def_field, Complex.exp_zero, sub_zero]
    field_simp

theorem contDiff_expSlope : ContDiff ℝ ∞ expSlope := by
  have hd : DifferentiableOn ℂ expSlope univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).2 Complex.differentiable_exp.differentiableOn
  exact ((differentiableOn_univ.1 hd).contDiff).restrict_scalars ℝ

/-- The half-plane coordinate of a rescaled strip point, read through the strip exponential:
`X = ζ · expSlope (κ ε ζ)`, i.e. `κ ε X = exp (κ ε ζ) - 1`. -/
def discX (κ : ℝ) (v : ℝ × ℝ) (ζ : ℂ) : ℂ := ζ * expSlope ((κ : ℂ) * v.1 * ζ)

theorem mul_discX (κ : ℝ) (v : ℝ × ℝ) (ζ : ℂ) :
    (κ : ℂ) * v.1 * discX κ v ζ = Complex.exp ((κ : ℂ) * v.1 * ζ) - 1 := by
  rw [discX, ← mul_expSlope]
  ring

theorem discX_zero (κ : ℝ) (ν : ℝ) (ζ : ℂ) : discX κ (0, ν) ζ = ζ := by
  simp [discX, expSlope_zero]

theorem contDiff_discX (κ : ℝ) : ContDiff ℝ ∞ (fun pz : (ℝ × ℝ) × ℂ ↦ discX κ pz.1 pz.2) := by
  have h1 : ContDiff ℝ ∞ (fun pz : (ℝ × ℝ) × ℂ ↦ ((pz.1.1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
  exact contDiff_snd.mul (contDiff_expSlope.comp ((contDiff_const.mul h1).mul contDiff_snd))

/-- The disc coordinate `X` stays in the closed upper half-plane when `|ε ζ| < 1`. -/
theorem im_discX_nonneg {κ : ℝ} (hκ : |κ| = 1) {v : ℝ × ℝ} {ζ : ℂ} (hζ : 0 ≤ ζ.im)
    (hv : ‖(v.1 : ℂ) * ζ‖ < 1) : 0 ≤ (discX κ v ζ).im := by
  by_cases hτ : κ * v.1 = 0
  · have h0 : (κ : ℂ) * v.1 * ζ = 0 := by
      rw [← Complex.ofReal_mul, hτ, Complex.ofReal_zero, zero_mul]
    rw [discX, h0, expSlope_zero, mul_one]
    exact hζ
  set τ : ℝ := κ * v.1 with hτdef
  have hτc : (κ : ℂ) * v.1 = (τ : ℂ) := by rw [hτdef]; push_cast; ring
  have hX : discX κ v ζ = (Complex.exp ((τ : ℂ) * ζ) - 1) / (τ : ℂ) := by
    rw [eq_div_iff (Complex.ofReal_ne_zero.2 hτ), mul_comm, ← hτc, mul_discX, hτc]
  have hyle : |τ * ζ.im| < 1 := by
    have h1 : |ζ.im| ≤ ‖ζ‖ := Complex.abs_im_le_norm ζ
    have h2 : |τ| = |v.1| := by rw [hτdef, abs_mul, hκ, one_mul]
    have h3 : ‖(v.1 : ℂ) * ζ‖ = |v.1| * ‖ζ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_mul, h2]
    calc |v.1| * |ζ.im| ≤ |v.1| * ‖ζ‖ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ < 1 := by rw [← h3]; exact hv
  have him : (discX κ v ζ).im =
      Real.exp (τ * ζ.re) * Real.sin (τ * ζ.im) / τ := by
    rw [hX, Complex.div_ofReal_im, Complex.sub_im, Complex.exp_im, Complex.one_im, sub_zero,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  rw [him]
  have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  rcases lt_or_gt_of_ne hτ with hneg | hpos
  · have hle : τ * ζ.im ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le hζ
    have hs : Real.sin (τ * ζ.im) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (by linarith [neg_abs_le (τ * ζ.im)])
    exact div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hs) hneg.le
  · have hge : 0 ≤ τ * ζ.im := mul_nonneg hpos.le hζ
    have hs : 0 ≤ Real.sin (τ * ζ.im) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hge (by linarith [le_abs_self (τ * ζ.im)])
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le hs) hpos.le

/-- The disc coordinate after the residual Möbius map: `Ξ = X / (1 - ν X)`. -/
def discXi (κ : ℝ) (v : ℝ × ℝ) (ζ : ℂ) : ℂ := discX κ v ζ / (1 - (v.2 : ℂ) * discX κ v ζ)

theorem im_discXi (κ : ℝ) (v : ℝ × ℝ) (ζ : ℂ) :
    (discXi κ v ζ).im = (discX κ v ζ).im / Complex.normSq (1 - (v.2 : ℂ) * discX κ v ζ) := by
  rw [discXi, Complex.div_im]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  ring

theorem im_discXi_nonneg {κ : ℝ} (hκ : |κ| = 1) {v : ℝ × ℝ} {ζ : ℂ} (hζ : 0 ≤ ζ.im)
    (hv : ‖(v.1 : ℂ) * ζ‖ < 1) : 0 ≤ (discXi κ v ζ).im := by
  rw [im_discXi]
  exact div_nonneg (im_discX_nonneg hκ hζ hv) (Complex.normSq_nonneg _)

/-- The residual Möbius map `ξ ↦ ξ / (ν ξ + 1)` sends `Ξ` back to `X`. -/
theorem discXi_nearForm (κ : ℝ) (v : ℝ × ℝ) (ζ : ℂ)
    (hd : 1 - (v.2 : ℂ) * discX κ v ζ ≠ 0) :
    (v.2 : ℂ) * discXi κ v ζ + 1 ≠ 0 ∧
      discXi κ v ζ / ((v.2 : ℂ) * discXi κ v ζ + 1) = discX κ v ζ := by
  have h1 : (v.2 : ℂ) * discXi κ v ζ + 1 = 1 / (1 - (v.2 : ℂ) * discX κ v ζ) := by
    rw [discXi]
    field_simp
    ring
  refine ⟨by rw [h1]; exact one_div_ne_zero hd, ?_⟩
  rw [h1, discXi, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hd]

/-- **The disc reading**: the Cayley point of `Ξ`. -/
def discRead (κ : ℝ) (v : ℝ × ℝ) (ζ : ℂ) : ℂ := (discXi κ v ζ - I) / (discXi κ v ζ + I)

/-- The open set of parameters and points on which the disc reading is used. -/
def discWindow (κ : ℝ) : Set ((ℝ × ℝ) × ℂ) :=
  {pz | ‖(pz.1.1 : ℂ) * pz.2‖ < 1 ∧ ‖(pz.1.2 : ℂ) * discX κ pz.1 pz.2‖ < 1}

theorem isOpen_discWindow (κ : ℝ) : IsOpen (discWindow κ) := by
  have h1 : Continuous (fun pz : (ℝ × ℝ) × ℂ ↦ ‖(pz.1.1 : ℂ) * pz.2‖) :=
    ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).mul
      continuous_snd).norm
  have h2 : Continuous (fun pz : (ℝ × ℝ) × ℂ ↦ ‖(pz.1.2 : ℂ) * discX κ pz.1 pz.2‖) :=
    ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul
      (contDiff_discX κ).continuous).norm
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

theorem discWindow_denom {κ : ℝ} {pz : (ℝ × ℝ) × ℂ} (hpz : pz ∈ discWindow κ) :
    1 - (pz.1.2 : ℂ) * discX κ pz.1 pz.2 ≠ 0 := by
  intro h0
  have h1 : (pz.1.2 : ℂ) * discX κ pz.1 pz.2 = 1 := by linear_combination -h0
  have h2 := hpz.2
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2

/-- The disc reading is jointly smooth on its window, for points of the closed upper half-plane. -/
theorem contDiffOn_discRead {κ : ℝ} (hκ : |κ| = 1) :
    ContDiffOn ℝ ∞ (fun pz : (ℝ × ℝ) × ℂ ↦ discRead κ pz.1 pz.2)
      (discWindow κ ∩ univ ×ˢ boundaryHalfPlane) := by
  intro pz hpz
  have hd := discWindow_denom hpz.1
  have him : 0 ≤ (discXi κ pz.1 pz.2).im := im_discXi_nonneg hκ hpz.2.2 hpz.1.1
  have hI : discXi κ pz.1 pz.2 + I ≠ 0 := add_I_ne_zero_of_im_nonneg him
  have hν : ContDiff ℝ ∞ (fun pz : (ℝ × ℝ) × ℂ ↦ ((pz.1.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)
  have hXi : ContDiffAt ℝ ∞ (fun pz : (ℝ × ℝ) × ℂ ↦ discXi κ pz.1 pz.2) pz :=
    contDiffAt_div' ((contDiff_discX κ).contDiffAt)
      ((contDiff_const.sub (hν.mul (contDiff_discX κ))).contDiffAt) hd
  exact (contDiffAt_div' (hXi.sub contDiffAt_const) (hXi.add contDiffAt_const) hI).contDiffWithinAt

/-- The disc reading has values in the closed disc on its window. -/
theorem discRead_mem_closedDisc {κ : ℝ} (hκ : |κ| = 1) :
    MapsTo (fun pz : (ℝ × ℝ) × ℂ ↦ discRead κ pz.1 pz.2)
      (discWindow κ ∩ univ ×ˢ boundaryHalfPlane) closedDisc := fun _ hpz ↦
  (bijOn_sub_I_div_add_I_im_nonneg.mapsTo (im_discXi_nonneg hκ hpz.2.2 hpz.1.1)).1

theorem mem_discWindow_zero (κ : ℝ) (ζ : ℂ) : (((0 : ℝ), (0 : ℝ)), ζ) ∈ discWindow κ := by
  refine ⟨?_, ?_⟩ <;> simp

/-- At the zero parameter the disc reading is the Cayley map. -/
theorem discRead_zero (κ : ℝ) (ζ : ℂ) : discRead κ (0, 0) ζ = (ζ - I) / (ζ + I) := by
  simp [discRead, discXi, discX_zero]

theorem discRead_zero_ne_one (κ : ℝ) {ζ : ℂ} (hζ : 0 ≤ ζ.im) : discRead κ (0, 0) ζ ≠ 1 := by
  rw [discRead_zero]
  exact (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hζ).2

end JainFirst.Unconditional.DiscNativeConvergence
