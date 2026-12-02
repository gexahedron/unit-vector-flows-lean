module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Interface
import all JainFirst.Unconditional.Polygon.Caps.Degree.Interface
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics

/-!
# The circle parameter of the glued loop of GZ

The loop of `GZIdentity` is described on the circle by `gzPlanes`, which reads a boundary point `z` in the coordinates
`(s, t) = R.chartCoordinate (firstInput hn) z` of the reference input end and in the two cap coordinates. Starting at the
output puncture `ζ₀ = d.puncture 0`, the point `z = ζ₀ e^{2ix}` (`x ∈ (0, π)`) has the REAL half-plane coordinate

  `W(z) = outputHalfPlaneCoordinate d z = -cot x`,

strictly increasing from `-∞` to `+∞` (inverse `gzTau w = 1/2 + arctan w / π` in the parameter `t = x/π`). In terms of
`w = W(z)`, with `c₁ = R.center (firstInput hn)`, `r₁ = R.radius (firstInput hn)`, `r₀ = R.output`:

* `z = ζ₁ ↔ w = c₁` (`gzPoint_eq_firstInput_iff`);
* `R.chartCoordinate (firstInput hn) z = (-log ((w - c₁)/r₁)/π, if c₁ < w then 1 else 0)` (`chartCoordinate_of_W`), i.e. the
  side `t = 0` is `W = c₁ - r₁ e^{-πs}` and the side `t = 1` is `W = c₁ + r₁ e^{-πs}` (with `log (-a) = log a`);
* `inputCapCoordinate R (firstInput hn) L z = e^{πL} (w - c₁)/r₁`, `outputCapCoordinate R L' z = -e^{πL'} r₀/(w - c₁)`;
* `gzPlanes … z = gzPlanesW … w` (`gzPlanes_gzPoint`), and the five regions of `w` (`gzPlanesW_outLeft`, `…_side0`,
  `…_input`, `…_side1`, `…_outRight`), cut at `W_c = c₁ - r₁e^{2π}`, `W_a = c₁ - r₁e^{-2π}`, `W_b = c₁ + r₁e^{-2π}`,
  `W_d = c₁ + r₁e^{2π}` (where `s = ∓2`).

At `ζ₀` itself the planes are `γo.plane 0` (`gzPlanes_outputPuncture`).
-/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Unconditional.Polygon.Caps
open AffineEndRadiiCaps

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n}

/-! ### The point `ζ₀ e^{2ix}` and its half-plane coordinate -/

/-- The output puncture `ζ₀` as a point of the circle. -/
@[expose] def outputPoint (d : Domain n) : Circle :=
  ⟨d.puncture 0, mem_sphere_zero_iff_norm.2 (norm_puncture_zero d)⟩

theorem coe_outputPoint (d : Domain n) : (outputPoint d : ℂ) = d.puncture 0 := rfl

theorem coe_outputPoint_mul_exp (d : Domain n) (y : ℝ) :
    ((outputPoint d * Circle.exp y : Circle) : ℂ) = d.puncture 0 * Complex.exp (y * Complex.I) := by
  rw [Circle.coe_mul, Circle.coe_exp, coe_outputPoint]

theorem outputFrame_puncture_mul (d : Domain n) (u : ℂ) :
    (outputFrame d).toFun (d.puncture 0 * u) = u := by
  rw [outputFrame_apply', inv_mul_cancel_left₀ (puncture_zero_ne_zero d)]

/-- `e^{2ix} = cos 2x + i sin 2x` in real form. -/
theorem exp_two_mul_I (x : ℝ) :
    Complex.exp ((2 * x : ℝ) * Complex.I) =
      ((Real.cos (2 * x) : ℝ) : ℂ) + ((Real.sin (2 * x) : ℝ) : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem exp_two_mul_I_ne_one {x : ℝ} (hx : Real.sin x ≠ 0) :
    Complex.exp ((2 * x : ℝ) * Complex.I) ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [exp_two_mul_I] at hre
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
    add_zero, one_re] at hre
  rw [Real.cos_two_mul, Real.cos_sq'] at hre
  have : Real.sin x ^ 2 = 0 := by linarith
  exact hx (pow_eq_zero_iff two_ne_zero |>.1 this)

set_option linter.unusedSimpArgs false in
/-- The Cayley inverse `i (1 + v)/(1 - v)` of `v = e^{2ix}` is `-cot x`. -/
theorem inverseCayley_exp_two_mul_I {x : ℝ} (hx : Real.sin x ≠ 0) :
    Complex.I * (1 + Complex.exp ((2 * x : ℝ) * Complex.I)) /
        (1 - Complex.exp ((2 * x : ℝ) * Complex.I)) =
      ((-(Real.cos x / Real.sin x) : ℝ) : ℂ) := by
  have h1 : (1 : ℂ) - Complex.exp ((2 * x : ℝ) * Complex.I) ≠ 0 :=
    sub_ne_zero.2 (exp_two_mul_I_ne_one hx).symm
  rw [div_eq_iff h1, exp_two_mul_I, Real.cos_two_mul, Real.sin_two_mul]
  have hs2 := Real.sin_sq_add_cos_sq x
  set q := Real.cos x / Real.sin x with hqdef
  have hq : q * Real.sin x = Real.cos x := by rw [hqdef]; field_simp
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    linear_combination (-2 * q) * hs2 + (2 * Real.sin x) * hq
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    linear_combination (-2 * Real.cos x) * hq

/-- **The half-plane coordinate along the circle from `ζ₀`**: `W(ζ₀ e^{2ix}) = -cot x`. -/
theorem outputHalfPlaneCoordinate_puncture_mul {x : ℝ} (hx : Real.sin x ≠ 0) :
    outputHalfPlaneCoordinate d (d.puncture 0 * Complex.exp ((2 * x : ℝ) * Complex.I)) =
      ((-(Real.cos x / Real.sin x) : ℝ) : ℂ) := by
  rw [← inverseCayley_exp_two_mul_I hx]
  change Complex.I * (1 + (outputFrame d).toFun _) / (1 - (outputFrame d).toFun _) = _
  rw [outputFrame_puncture_mul]

theorem puncture_mul_ne_puncture_zero {x : ℝ} (hx : Real.sin x ≠ 0) :
    d.puncture 0 * Complex.exp ((2 * x : ℝ) * Complex.I) ≠ d.puncture 0 := by
  intro h
  apply exp_two_mul_I_ne_one hx
  have h' := congrArg (outputFrame d).toFun h
  rwa [outputFrame_puncture_mul, outputFrame_output] at h'

theorem outputFrame_puncture_mul_ne_one {x : ℝ} (hx : Real.sin x ≠ 0) :
    (outputFrame d).toFun (d.puncture 0 * Complex.exp ((2 * x : ℝ) * Complex.I)) ≠ 1 := by
  rw [outputFrame_puncture_mul]
  exact exp_two_mul_I_ne_one hx

/-! ### The reference end data -/

section Radii

variable (R : AffineEndRadii d hn)

/-- `c₁`, the centre of the reference input end. -/
abbrev gzC : ℝ := R.center (firstInput hn)

/-- `r₁`, the radius of the reference input end. -/
abbrev gzR : ℝ := R.radius (firstInput hn)

theorem gzR_pos : 0 < gzR R := R.radius_pos _

theorem gzC_eq_affineOutputAnchor : gzC R = affineOutputAnchor d hn := by
  simp only [gzC, AffineEndRadii.center, AffineEndRadiiCaps.firstInput, Fin.cases_succ, affineOutputAnchor]

theorem gzR_eq_input : gzR R = R.input ⟨0, hn⟩ := by
  simp only [gzR, AffineEndRadii.radius, AffineEndRadiiCaps.firstInput, Fin.cases_succ]

/-- The output radius exceeds twice the reference input radius. -/
theorem two_mul_gzR_lt_output : 2 * gzR R < R.output := by
  have h := R.output_wide ⟨0, hn⟩
  have h0 : ‖(finiteCoordinate d ⟨0, hn⟩ : ℂ) - (affineOutputAnchor d hn : ℂ)‖ = 0 := by
    rw [affineOutputAnchor, sub_self, norm_zero]
  rw [h0, zero_add] at h
  rw [gzR_eq_input]
  exact h

theorem gzOutput_pos : 0 < R.output := by
  have := two_mul_gzR_lt_output R
  have := gzR_pos R
  linarith

theorem gzHalfPlane_firstInput :
    outputHalfPlaneCoordinate d (d.puncture (firstInput hn)) = (gzC R : ℂ) :=
  AffineEndRadii.framed_finite_mark (d := d) ⟨0, hn⟩

theorem outputFrame_firstInput_ne_one : (outputFrame d).toFun (d.puncture (firstInput hn)) ≠ 1 := by
  rw [AffineEndRadiiCaps.firstInput, outputFrame_input]
  intro h
  unfold realBoundaryPoint at h
  have hne : (finiteCoordinate d ⟨0, hn⟩ : ℂ) + Complex.I ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
  rw [div_eq_one_iff_eq hne] at h
  have := congrArg Complex.im h
  norm_num at this

theorem firstInput_ne_outputPuncture : d.puncture (firstInput hn) ≠ d.puncture 0 := by
  intro h
  apply outputFrame_firstInput_ne_one (d := d) (hn := hn)
  rw [h, outputFrame_output]

theorem inverseCayley_injective {v w : ℂ} (hv : v ≠ 1) (hw : w ≠ 1)
    (h : Complex.I * (1 + v) / (1 - v) = Complex.I * (1 + w) / (1 - w)) : v = w := by
  rw [div_eq_div_iff (sub_ne_zero.2 hv.symm) (sub_ne_zero.2 hw.symm)] at h
  have h2 : Complex.I * (2 * (v - w)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 Complex.I_ne_zero
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · norm_num at h4
    · exact sub_eq_zero.1 h4

/-- **The first input on the circle from `ζ₀`**: `ζ₀ e^{2ix} = ζ₁` iff `-cot x = c₁`. -/
theorem gzPoint_eq_firstInput_iff {x : ℝ} (hx : Real.sin x ≠ 0) :
    d.puncture 0 * Complex.exp ((2 * x : ℝ) * Complex.I) = d.puncture (firstInput hn) ↔
      -(Real.cos x / Real.sin x) = gzC R := by
  constructor
  · intro h
    have h' := outputHalfPlaneCoordinate_puncture_mul (d := d) hx
    rw [h, gzHalfPlane_firstInput] at h'
    exact_mod_cast h'.symm
  · intro h
    have hW := outputHalfPlaneCoordinate_puncture_mul (d := d) hx
    rw [h, ← gzHalfPlane_firstInput R] at hW
    have hv := inverseCayley_injective (outputFrame_puncture_mul_ne_one (d := d) hx)
      (outputFrame_firstInput_ne_one (d := d) (hn := hn)) hW
    have h1 := congrArg (fun u ↦ d.puncture 0 * u) hv
    simp only [outputFrame_puncture_mul] at h1
    rw [h1, outputFrame_apply', mul_inv_cancel_left₀ (puncture_zero_ne_zero d)]

/-! ### The strip and cap coordinates as functions of `W` -/

theorem stripExp_neg_log_zero {a : ℝ} (ha : a < 0) :
    stripExp (-Real.log (-a) / Real.pi) 0 = (a : ℂ) := by
  unfold stripExp Floer.stripPoint
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have he : -(Real.pi : ℂ) * (((-Real.log (-a) / Real.pi : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) =
      ((Real.log (-a) : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [he, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
  push_cast
  ring

theorem stripExp_neg_log_one {a : ℝ} (ha : 0 < a) :
    stripExp (-Real.log a / Real.pi) 1 = (a : ℂ) := by
  unfold stripExp Floer.stripPoint
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have he : -(Real.pi : ℂ) * (((-Real.log a / Real.pi : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) =
      ((Real.log a : ℝ) : ℂ) + -((Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp
    ring
  rw [he, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
    Real.exp_log ha]
  ring

/-- The strip coordinate `s` of a point with real half-plane coordinate `w`. -/
@[expose] def gzDepth (w : ℝ) : ℝ := -Real.log ((w - gzC R) / gzR R) / Real.pi

set_option linter.unusedSimpArgs false in
/-- **The chart coordinates of a boundary point with real half-plane coordinate `w ≠ c₁`**. -/
theorem chartCoordinate_of_W {z : ℂ} {w : ℝ} (hz : outputHalfPlaneCoordinate d z = (w : ℂ))
    (hw : w ≠ gzC R) :
    R.chartCoordinate (firstInput hn) z = (gzDepth R w, if gzC R < w then 1 else 0) := by
  have hr := gzR_pos R
  set a : ℝ := (w - gzC R) / gzR R with ha
  have harg : (outputHalfPlaneCoordinate d z - (R.center (firstInput hn) : ℂ)) /
      (R.radius (firstInput hn) : ℂ) = (a : ℂ) := by
    rw [hz, ha]
    push_cast
    rfl
  rw [AffineEndRadii.chartCoordinate, harg]
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · have ha0 : a < 0 := div_neg_of_neg_of_pos (by linarith) hr
    rw [← stripExp_neg_log_zero ha0, stripLog_stripExp ⟨le_rfl, zero_le_one⟩]
    simp only [Complex.equivRealProdCLM_apply, Floer.stripPoint, add_re, ofReal_re, mul_re,
      ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_mul,
      zero_add, ite_eq_right (not_lt.2 hlt.le)]
    rw [gzDepth, ← ha, Real.log_neg_eq_log]
  · have ha0 : 0 < a := div_pos (by linarith) hr
    rw [← stripExp_neg_log_one ha0, stripLog_stripExp ⟨zero_le_one, le_rfl⟩]
    simp only [Complex.equivRealProdCLM_apply, Floer.stripPoint, add_re, ofReal_re, mul_re,
      ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_mul,
      zero_add, ite_eq_left hgt]
    rw [gzDepth, ← ha]

/-- The input cap coordinate as a function of `W`. -/
@[expose] def gzIn (L w : ℝ) : ℝ := Real.exp (Real.pi * L) * ((w - gzC R) / gzR R)

/-- The output cap coordinate as a function of `W`. -/
@[expose] def gzOut (L' w : ℝ) : ℝ := Real.exp (Real.pi * L') * (R.output * (-1 / (w - gzC R)))

theorem inputCapCoordinate_of_W {z : ℂ} {w : ℝ} (hz : outputHalfPlaneCoordinate d z = (w : ℂ))
    (L : ℝ) : inputCapCoordinate R (firstInput hn) L z = gzIn R L w := by
  rw [inputCapCoordinate, hz, ofReal_re, gzIn]

theorem outputCapCoordinate_of_W {z : ℂ} {w : ℝ} (hz : outputHalfPlaneCoordinate d z = (w : ℂ))
    (hz1 : (outputFrame d).toFun z ≠ 1) (L' : ℝ) : outputCapCoordinate R L' z = gzOut R L' w := by
  rw [outputCapCoordinate, outputCapCoord_eq d hn hz1, hz, gzOut, ← gzC_eq_affineOutputAnchor R]
  congr 2
  rw [show (-1 / ((w : ℂ) - (gzC R : ℂ))) = ((-1 / (w - gzC R) : ℝ) : ℂ) by push_cast; ring,
    ofReal_re]

theorem outputCapCoordinate_outputPuncture (L' : ℝ) :
    outputCapCoordinate R L' (d.puncture 0) = 0 := by
  rw [outputCapCoordinate, outputCapCoord, outputFrame_output, sub_self, neg_zero, zero_div,
    zero_re, mul_zero, mul_zero]

end Radii

/-! ### `gzPlanes` along the circle -/

section Planes

variable (R : AffineEndRadii d hn)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λ₀ Λ₁ Λ₀' Λ₁' : Submodule ℝ V}
  (γi : CapPath Ω J Λ₀' Λ₁') (γo : CapPath Ω J Λ₁ Λ₀) (σ₀ : CapPath Ω J Λ₀ Λ₀')
  (σ₁ : CapPath Ω J Λ₁ Λ₁') (L L' : ℝ)

/-- **`gzPlanes` as a function of the real half-plane coordinate `w`** of a boundary point other than `ζ₀`. -/
@[expose] def gzPlanesW (w : ℝ) : Submodule ℝ V :=
  if w = gzC R then γi.plane (gzIn R L w)
  else if 2 ≤ gzDepth R w then γi.plane (gzIn R L w)
  else if gzDepth R w ≤ -2 then γo.plane (gzOut R L' w)
  else if gzC R < w then σ₁.plane (gzDepth R w) else σ₀.plane (gzDepth R w)

/-- **The planes of the glued loop at `ζ₀ e^{2ix}`** (`sin x ≠ 0`) are `gzPlanesW` of `W = -cot x`. -/
theorem gzPlanes_puncture_mul {x : ℝ} (hx : Real.sin x ≠ 0) :
    gzPlanes R γi γo σ₀ σ₁ L L' (d.puncture 0 * Complex.exp ((2 * x : ℝ) * Complex.I)) =
      gzPlanesW R γi γo σ₀ σ₁ L L' (-(Real.cos x / Real.sin x)) := by
  set w := -(Real.cos x / Real.sin x) with hwdef
  set z := d.puncture 0 * Complex.exp ((2 * x : ℝ) * Complex.I) with hzdef
  have hW : outputHalfPlaneCoordinate d z = (w : ℂ) := outputHalfPlaneCoordinate_puncture_mul hx
  have hz0 : z ≠ d.puncture 0 := puncture_mul_ne_puncture_zero hx
  have hin : inputCapPlanes R γi (firstInput hn) L 0 z = γi.plane (gzIn R L w) := by
    change γi.plane _ = _
    rw [inputCapCoordinate_of_W R hW]
  have hout : outputCapPlanes R γo L' 0 z = γo.plane (gzOut R L' w) := by
    change γo.plane _ = _
    rw [outputCapCoordinate_of_W R hW (outputFrame_puncture_mul_ne_one hx)]
  unfold gzPlanes gzPlanesW
  by_cases hw : w = gzC R
  · have hz1 : z = d.puncture (firstInput hn) := (gzPoint_eq_firstInput_iff R hx).2 hw
    rw [ite_eq_left hz1, ite_eq_left hw, hin]
  · have hz1 : z ≠ d.puncture (firstInput hn) := fun h ↦ hw ((gzPoint_eq_firstInput_iff R hx).1 h)
    rw [ite_eq_right hz1, ite_eq_right hz0, ite_eq_right hw, chartCoordinate_of_W R hW hw]
    simp only
    split_ifs <;> first
      | exact hin | exact hout
      | (simp only [zPlanes]; simp_all)

/-- **At `ζ₀` the planes of the glued loop are `γo.plane 0`.** -/
theorem gzPlanes_outputPuncture :
    gzPlanes R γi γo σ₀ σ₁ L L' (d.puncture 0) = γo.plane 0 := by
  unfold gzPlanes
  rw [ite_eq_right (firstInput_ne_outputPuncture (d := d) (hn := hn)).symm, ite_eq_left rfl]
  change γo.plane _ = _
  rw [outputCapCoordinate_outputPuncture]

end Planes

/-! ### The five regions of `W` -/

section Regions

variable (R : AffineEndRadii d hn)

/-- `W_c = c₁ - r₁ e^{2π}`: the point `s = -2` of the side `t = 0`. -/
@[expose] def gzWc : ℝ := gzC R - gzR R * Real.exp (2 * Real.pi)

/-- `W_a = c₁ - r₁ e^{-2π}`: the point `s = 2` of the side `t = 0`. -/
@[expose] def gzWa : ℝ := gzC R - gzR R * Real.exp (-(2 * Real.pi))

/-- `W_b = c₁ + r₁ e^{-2π}`: the point `s = 2` of the side `t = 1`. -/
@[expose] def gzWb : ℝ := gzC R + gzR R * Real.exp (-(2 * Real.pi))

/-- `W_d = c₁ + r₁ e^{2π}`: the point `s = -2` of the side `t = 1`. -/
@[expose] def gzWd : ℝ := gzC R + gzR R * Real.exp (2 * Real.pi)

theorem exp_neg_two_pi_lt_exp_two_pi : Real.exp (-(2 * Real.pi)) < Real.exp (2 * Real.pi) :=
  Real.exp_lt_exp.2 (by linarith [Real.pi_pos])

theorem gzWc_lt_gzWa : gzWc R < gzWa R := by
  have := mul_lt_mul_of_pos_left exp_neg_two_pi_lt_exp_two_pi (gzR_pos R)
  unfold gzWc gzWa
  linarith

theorem gzWa_lt_gzC : gzWa R < gzC R := by
  have := mul_pos (gzR_pos R) (Real.exp_pos (-(2 * Real.pi)))
  unfold gzWa
  linarith

theorem gzC_lt_gzWb : gzC R < gzWb R := by
  have := mul_pos (gzR_pos R) (Real.exp_pos (-(2 * Real.pi)))
  unfold gzWb
  linarith

theorem gzWb_lt_gzWd : gzWb R < gzWd R := by
  have := mul_lt_mul_of_pos_left exp_neg_two_pi_lt_exp_two_pi (gzR_pos R)
  unfold gzWb gzWd
  linarith

theorem neg_log_div_pi_le_neg_two {u : ℝ} (hu : Real.exp (2 * Real.pi) ≤ u) :
    -Real.log u / Real.pi ≤ -2 := by
  have h := Real.log_le_log (Real.exp_pos _) hu
  rw [Real.log_exp] at h
  rw [div_le_iff₀ Real.pi_pos]
  linarith

theorem two_le_neg_log_div_pi {u : ℝ} (hu0 : 0 < u) (hu : u ≤ Real.exp (-(2 * Real.pi))) :
    2 ≤ -Real.log u / Real.pi := by
  have h := Real.log_le_log hu0 hu
  rw [Real.log_exp] at h
  rw [le_div_iff₀ Real.pi_pos]
  linarith

theorem neg_log_div_pi_mem_Ioo {u : ℝ} (h1 : Real.exp (-(2 * Real.pi)) < u)
    (h2 : u < Real.exp (2 * Real.pi)) : -2 < -Real.log u / Real.pi ∧ -Real.log u / Real.pi < 2 := by
  have hu0 : 0 < u := (Real.exp_pos _).trans h1
  have ha := Real.log_lt_log (Real.exp_pos _) h1
  have hb := Real.log_lt_log hu0 h2
  rw [Real.log_exp] at ha hb
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]
    linarith
  · rw [div_lt_iff₀ Real.pi_pos]
    linarith

/-- The strip coordinate is also `-log ((c₁ - w)/r₁)/π` (the form used on the side `t = 0`). -/
theorem gzDepth_eq_log_sub (w : ℝ) :
    gzDepth R w = -Real.log ((gzC R - w) / gzR R) / Real.pi := by
  rw [gzDepth, show (w - gzC R) / gzR R = -((gzC R - w) / gzR R) by ring, Real.log_neg_eq_log]

theorem gzDepth_le_of_le_gzWc {w : ℝ} (hw : w ≤ gzWc R) : gzDepth R w ≤ -2 := by
  have hr := gzR_pos R
  rw [gzDepth_eq_log_sub R w]
  refine neg_log_div_pi_le_neg_two ?_
  rw [le_div_iff₀ hr]
  unfold gzWc at hw
  linarith

theorem gzDepth_mem_of_side0 {w : ℝ} (h1 : gzWc R < w) (h2 : w < gzWa R) :
    -2 < gzDepth R w ∧ gzDepth R w < 2 := by
  have hr := gzR_pos R
  rw [gzDepth_eq_log_sub R w]
  refine neg_log_div_pi_mem_Ioo ?_ ?_
  · rw [lt_div_iff₀ hr]
    unfold gzWa at h2
    linarith
  · rw [div_lt_iff₀ hr]
    unfold gzWc at h1
    linarith

theorem two_le_gzDepth_of_input {w : ℝ} (h1 : gzWa R ≤ w) (h2 : w ≤ gzWb R) (hw : w ≠ gzC R) :
    2 ≤ gzDepth R w := by
  have hr := gzR_pos R
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · rw [gzDepth_eq_log_sub R w]
    refine two_le_neg_log_div_pi (div_pos (by linarith) hr) ?_
    rw [div_le_iff₀ hr]
    unfold gzWa at h1
    linarith
  · refine two_le_neg_log_div_pi (div_pos (by linarith) hr) ?_
    rw [div_le_iff₀ hr]
    unfold gzWb at h2
    linarith

theorem gzDepth_mem_of_side1 {w : ℝ} (h1 : gzWb R < w) (h2 : w < gzWd R) :
    -2 < gzDepth R w ∧ gzDepth R w < 2 := by
  have hr := gzR_pos R
  refine neg_log_div_pi_mem_Ioo ?_ ?_
  · rw [lt_div_iff₀ hr]
    unfold gzWb at h1
    linarith
  · rw [div_lt_iff₀ hr]
    unfold gzWd at h2
    linarith

theorem gzDepth_le_of_gzWd_le {w : ℝ} (hw : gzWd R ≤ w) : gzDepth R w ≤ -2 := by
  have hr := gzR_pos R
  refine neg_log_div_pi_le_neg_two ?_
  rw [le_div_iff₀ hr]
  unfold gzWd at hw
  linarith

theorem gzDepth_gzWc : gzDepth R (gzWc R) = -2 := by
  have hr := (gzR_pos R).ne'
  rw [gzDepth_eq_log_sub R _, gzWc,
    show (gzC R - (gzC R - gzR R * Real.exp (2 * Real.pi))) / gzR R = Real.exp (2 * Real.pi) by
      field_simp; ring, Real.log_exp]
  field_simp

theorem gzDepth_gzWa : gzDepth R (gzWa R) = 2 := by
  have hr := (gzR_pos R).ne'
  rw [gzDepth_eq_log_sub R _, gzWa,
    show (gzC R - (gzC R - gzR R * Real.exp (-(2 * Real.pi)))) / gzR R = Real.exp (-(2 * Real.pi)) by
      field_simp; ring, Real.log_exp]
  field_simp

theorem gzDepth_gzWb : gzDepth R (gzWb R) = 2 := by
  have hr := (gzR_pos R).ne'
  rw [gzDepth, gzWb,
    show (gzC R + gzR R * Real.exp (-(2 * Real.pi)) - gzC R) / gzR R = Real.exp (-(2 * Real.pi)) by
      field_simp; ring, Real.log_exp]
  field_simp

theorem gzDepth_gzWd : gzDepth R (gzWd R) = -2 := by
  have hr := (gzR_pos R).ne'
  rw [gzDepth, gzWd,
    show (gzC R + gzR R * Real.exp (2 * Real.pi) - gzC R) / gzR R = Real.exp (2 * Real.pi) by
      field_simp; ring, Real.log_exp]
  field_simp

theorem gzIn_gzWa_le {L : ℝ} (hL : 2 ≤ L) : gzIn R L (gzWa R) ≤ -1 := by
  have hr := (gzR_pos R).ne'
  rw [gzIn, gzWa, show (gzC R - gzR R * Real.exp (-(2 * Real.pi)) - gzC R) / gzR R =
      -Real.exp (-(2 * Real.pi)) by field_simp; ring, mul_neg, ← Real.exp_add]
  have : 1 ≤ Real.exp (Real.pi * L + -(2 * Real.pi)) :=
    Real.one_le_exp_iff.2 (by nlinarith [Real.pi_pos])
  linarith

theorem one_le_gzIn_gzWb {L : ℝ} (hL : 2 ≤ L) : 1 ≤ gzIn R L (gzWb R) := by
  have hr := (gzR_pos R).ne'
  rw [gzIn, gzWb, show (gzC R + gzR R * Real.exp (-(2 * Real.pi)) - gzC R) / gzR R =
      Real.exp (-(2 * Real.pi)) by field_simp; ring, ← Real.exp_add]
  exact Real.one_le_exp_iff.2 (by nlinarith [Real.pi_pos])

theorem gzOut_gzWc (L' : ℝ) : gzOut R L' (gzWc R) =
    Real.exp (Real.pi * L' + -(2 * Real.pi)) * (R.output / gzR R) := by
  have hr := (gzR_pos R).ne'
  rw [gzOut, gzWc, Real.exp_add, Real.exp_neg]
  field_simp
  ring

theorem one_le_gzOut_gzWc {L' : ℝ} (hL' : 2 ≤ L') : 1 ≤ gzOut R L' (gzWc R) := by
  rw [gzOut_gzWc]
  have h1 : 1 ≤ Real.exp (Real.pi * L' + -(2 * Real.pi)) :=
    Real.one_le_exp_iff.2 (by nlinarith [Real.pi_pos])
  have h2 : 1 ≤ R.output / gzR R := by
    rw [le_div_iff₀ (gzR_pos R)]
    linarith [two_mul_gzR_lt_output R, gzR_pos R]
  nlinarith

theorem gzOut_gzWd (L' : ℝ) : gzOut R L' (gzWd R) =
    -(Real.exp (Real.pi * L' + -(2 * Real.pi)) * (R.output / gzR R)) := by
  have hr := (gzR_pos R).ne'
  rw [gzOut, gzWd, Real.exp_add, Real.exp_neg]
  field_simp
  ring

theorem gzOut_gzWd_le {L' : ℝ} (hL' : 2 ≤ L') : gzOut R L' (gzWd R) ≤ -1 := by
  have h := one_le_gzOut_gzWc R hL'
  rw [gzOut_gzWc] at h
  rw [gzOut_gzWd]
  linarith

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λ₀ Λ₁ Λ₀' Λ₁' : Submodule ℝ V}
  (γi : CapPath Ω J Λ₀' Λ₁') (γo : CapPath Ω J Λ₁ Λ₀) (σ₀ : CapPath Ω J Λ₀ Λ₀')
  (σ₁ : CapPath Ω J Λ₁ Λ₁') (L L' : ℝ)

theorem gzPlanesW_outLeft {w : ℝ} (hw : w ≤ gzWc R) :
    gzPlanesW R γi γo σ₀ σ₁ L L' w = γo.plane (gzOut R L' w) := by
  have hlt : w < gzC R := hw.trans_lt ((gzWc_lt_gzWa R).trans (gzWa_lt_gzC R))
  have hd := gzDepth_le_of_le_gzWc R hw
  unfold gzPlanesW
  rw [ite_eq_right hlt.ne, ite_eq_right (by linarith), ite_eq_left hd]

theorem gzPlanesW_side0 {w : ℝ} (h1 : gzWc R < w) (h2 : w < gzWa R) :
    gzPlanesW R γi γo σ₀ σ₁ L L' w = σ₀.plane (gzDepth R w) := by
  have hlt : w < gzC R := h2.trans (gzWa_lt_gzC R)
  have hd := gzDepth_mem_of_side0 R h1 h2
  unfold gzPlanesW
  rw [ite_eq_right hlt.ne, ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_right (not_lt.2 hlt.le)]

theorem gzPlanesW_input {w : ℝ} (h1 : gzWa R ≤ w) (h2 : w ≤ gzWb R) :
    gzPlanesW R γi γo σ₀ σ₁ L L' w = γi.plane (gzIn R L w) := by
  unfold gzPlanesW
  by_cases hw : w = gzC R
  · rw [ite_eq_left hw]
  · rw [ite_eq_right hw, ite_eq_left (two_le_gzDepth_of_input R h1 h2 hw)]

theorem gzPlanesW_side1 {w : ℝ} (h1 : gzWb R < w) (h2 : w < gzWd R) :
    gzPlanesW R γi γo σ₀ σ₁ L L' w = σ₁.plane (gzDepth R w) := by
  have hgt : gzC R < w := (gzC_lt_gzWb R).trans h1
  have hd := gzDepth_mem_of_side1 R h1 h2
  unfold gzPlanesW
  rw [ite_eq_right hgt.ne', ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left hgt]

theorem gzPlanesW_outRight {w : ℝ} (hw : gzWd R ≤ w) :
    gzPlanesW R γi γo σ₀ σ₁ L L' w = γo.plane (gzOut R L' w) := by
  have hgt : gzC R < w := ((gzC_lt_gzWb R).trans (gzWb_lt_gzWd R)).trans_le hw
  have hd := gzDepth_le_of_gzWd_le R hw
  unfold gzPlanesW
  rw [ite_eq_right hgt.ne', ite_eq_right (by linarith), ite_eq_left hd]

end Regions

end JainFirst.Unconditional.Polygon.Caps.Degree
