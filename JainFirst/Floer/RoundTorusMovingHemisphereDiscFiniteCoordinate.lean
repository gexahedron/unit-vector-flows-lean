module

public import JainFirst.Floer.RoundDiscProductEquatorCoordinates
public import JainFirst.DiscRotatingLine
import all JainFirst.Floer.RoundDiscProductEquatorCoordinates
import all JainFirst.DiscRotatingLine
import all Mathlib.Basic.Complex.Basic

/-! A genuine moving-hemisphere coordinate, holomorphic in the transverse
fibre. Along the actual closed boundary it is exactly the real Cayley
coordinate through the moving phase; at the reference its fibre derivative
is the fixed phase, not a surrogate model. -/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ComplexConjugate ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 125000

/-- The parameter of the literal normalized Möbius fibre. -/
def roundTorusMovingHemisphereDiscCoeff (z : ℂ) : ℂ :=
  I * conj z / (1 + (Complex.normSq z : ℂ))

/-- The affine coordinate of the selected inner round hemisphere
with true boundary value `a` at the first mark. -/
def roundTorusMovingHemisphereDiscCoordinate (a : Circle) (z s : ℂ) : ℂ :=
  (a : ℂ) * (z + I * s / (1 - roundTorusMovingHemisphereDiscCoeff z * s))

theorem contDiff_roundTorusMovingHemisphereDiscCoeff :
    ContDiff ℝ ∞ roundTorusMovingHemisphereDiscCoeff := by
  have hn : ContDiff ℝ ∞ (fun z : ℂ ↦ Complex.normSq z) := by
    simp only [Complex.normSq_apply]
    have hr := Complex.reCLM.contDiff (n := ∞)
    have hi := Complex.imCLM.contDiff (n := ∞)
    exact (hr.mul hr).add (hi.mul hi)
  have h : ContDiff ℝ ∞ (fun z : ℂ ↦ (1 + (Complex.normSq z : ℂ))) :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.comp hn)
  have hc : ContDiff ℝ ∞ (fun z : ℂ ↦ I * conj z) :=
    contDiff_const.mul Complex.conjCLE.toContinuousLinearMap.contDiff
  change ContDiff ℝ ∞ ((fun z : ℂ ↦ I * conj z) / (fun z : ℂ ↦ 1 + (Complex.normSq z : ℂ)))
  rw [show ((fun z : ℂ ↦ I * conj z) / (fun z : ℂ ↦ 1 + (Complex.normSq z : ℂ))) =
    ((fun z : ℂ ↦ I * conj z) * (fun z : ℂ ↦ 1 + (Complex.normSq z : ℂ))⁻¹) from
      funext fun _ ↦ div_eq_mul_inv _ _]
  refine hc.mul (h.inv fun z ↦ ?_)
  have hp : (0 : ℝ) < 1 + Complex.normSq z :=
    add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg z)
  exact_mod_cast hp.ne'

theorem norm_roundTorusMovingHemisphereDiscCoeff_le (z : ℂ) :
    ‖roundTorusMovingHemisphereDiscCoeff z‖ ≤ 1 := by
  have h : (0 : ℝ) < 1 + Complex.normSq z :=
    add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg z)
  have he : (1 + (Complex.normSq z : ℂ)) = ((1 + Complex.normSq z : ℝ) : ℂ) := by simp
  rw [roundTorusMovingHemisphereDiscCoeff, norm_div, norm_mul, norm_I, one_mul, norm_conj, he,
    Complex.norm_real, Real.norm_of_nonneg h.le]
  apply (div_le_iff₀ h).2
  rw [Complex.normSq_eq_norm_sq, one_mul]
  nlinarith [sq_nonneg (‖z‖ - 1)]

theorem roundTorusMovingHemisphereDiscCoordinate_denominator_ne (z s : ℂ) (hs : ‖s‖ < 1) :
    1 - roundTorusMovingHemisphereDiscCoeff z * s ≠ 0 := by
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one, norm_mul] at he
  have hle := mul_le_mul_of_nonneg_right (norm_roundTorusMovingHemisphereDiscCoeff_le z) (norm_nonneg s)
  rw [← he, one_mul] at hle
  exact (not_lt_of_ge hle) hs

theorem contDiffOn_roundTorusMovingHemisphereDiscCoordinate (a : Circle) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ roundTorusMovingHemisphereDiscCoordinate a p.1 p.2)
      {p | ‖p.2‖ < 1} := by
  have hp := contDiff_roundTorusMovingHemisphereDiscCoeff.comp
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℂ × ℂ → ℂ))
  have hs : ContDiff ℝ ∞ (Prod.snd : ℂ × ℂ → ℂ) := contDiff_snd
  have hD : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ 1 - roundTorusMovingHemisphereDiscCoeff p.1 * p.2) :=
    contDiff_const.sub (hp.mul hs)
  intro p h
  have hN : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ ↦ I * w.2) p :=
    contDiffAt_const.mul (hs.contDiffAt (x := p))
  have hQ : ContDiffAt ℝ ∞
      (fun w : ℂ × ℂ ↦ I * w.2 / (1 - roundTorusMovingHemisphereDiscCoeff w.1 * w.2)) p := by
    rw [show (fun w : ℂ × ℂ ↦ I * w.2 / (1 - roundTorusMovingHemisphereDiscCoeff w.1 * w.2)) =
       (fun w : ℂ × ℂ ↦ I * w.2 * (1 - roundTorusMovingHemisphereDiscCoeff w.1 * w.2)⁻¹) from
      funext fun _ ↦ div_eq_mul_inv _ _]
    have hi := (hD.contDiffAt (x := p)).fun_inv
      (roundTorusMovingHemisphereDiscCoordinate_denominator_ne p.1 p.2 h)
    convert hN.mul hi using 1
  have hc₀ : ContDiffAt ℝ ∞ (Prod.fst : ℂ × ℂ → ℂ) p := contDiff_fst.contDiffAt
  have hc : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ ↦ roundTorusMovingHemisphereDiscCoordinate a w.1 w.2) p :=
    contDiffAt_const.mul (hc₀.add hQ)
  exact hc.contDiffWithinAt

@[simp] theorem roundTorusMovingHemisphereDiscCoordinate_zero (a : Circle) (z : ℂ) :
    roundTorusMovingHemisphereDiscCoordinate a z 0 = (a : ℂ) * z := by
  simp [roundTorusMovingHemisphereDiscCoordinate]

set_option backward.isDefEq.respectTransparency false in
/-- The genuine complex-linear derivative in the finite fibre. -/
theorem roundTorusMovingHemisphereDiscCoordinate_hasDerivAt (a : Circle) (z s : ℂ)
    (hs : ‖s‖ < 1) :
    HasDerivAt (roundTorusMovingHemisphereDiscCoordinate a z)
      ((a : ℂ) * I / (1 - roundTorusMovingHemisphereDiscCoeff z * s) ^ 2) s := by
  let c := roundTorusMovingHemisphereDiscCoeff z
  have hn : 1 - c * s ≠ 0 := roundTorusMovingHemisphereDiscCoordinate_denominator_ne z s hs
  have hu : HasDerivAt (fun v : ℂ ↦ I * v) I s := by
    exact hasDerivAt_const_mul I
  have hv : HasDerivAt (fun v : ℂ ↦ 1 - c * v) (-c) s := by
    have hd := (hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_const_mul c (x := s))
    rw [zero_sub] at hd
    convert hd using 1
  have h : HasDerivAt (fun v : ℂ ↦ (a : ℂ) * (z + I * v / (1 - c * v)))
      ((a : ℂ) * ((I * (1 - c * s) - (I * s) * (-c)) / (1 - c * s) ^ 2)) s := by
    have hd := ((hasDerivAt_const s z).add (hu.fun_div hv hn)).const_mul (a : ℂ)
    rw [zero_add] at hd
    convert hd using 1
  have hnum : I * (1 - c * s) - I * s * (-c) = I := by ring
  rw [hnum, ← mul_div_assoc] at h
  exact h

theorem roundTorusMovingHemisphereDiscCoordinate_injOn (a : Circle) (z : ℂ) :
    InjOn (roundTorusMovingHemisphereDiscCoordinate a z) {s | ‖s‖ < 1} := by
  intro s hs t ht h
  apply mul_left_cancel₀ I_ne_zero
  have hst := add_left_cancel (mul_left_cancel₀ (Circle.coe_ne_zero a) h)
  have he := (div_eq_div_iff (roundTorusMovingHemisphereDiscCoordinate_denominator_ne z s hs)
    (roundTorusMovingHemisphereDiscCoordinate_denominator_ne z t ht)).1 hst
  linear_combination he

private theorem circle_mul_conj (z : Circle) : (z : ℂ) * conj (z : ℂ) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
  norm_num

/-- The physical rotating line of twist two is written in real coordinates
as multiplication by the original boundary point. -/
theorem roundTorusMovingHemisphereDisc_scalar_boundary (z : Circle) (s : ℂ) :
    s ∈ rotatingLine 2 z ↔ ∃ r : ℝ, s = (z : ℂ) * r := by
  have hz := circle_mul_conj z
  constructor
  · intro hs
    let u := conj (z : ℂ) * s
    have hs' : s = (z : ℂ) ^ 2 * conj s := by simpa only [mem_rotatingLine, zpow_ofNat] using hs
    have hbar : conj u = u := by
      calc
        conj u = (z : ℂ) * conj s := by simp [u]
        _ = ((z : ℂ) * conj (z : ℂ)) * ((z : ℂ) * conj s) := by rw [hz, one_mul]
        _ = conj (z : ℂ) * ((z : ℂ)^2 * conj s) := by ring
        _ = u := congrArg (fun v : ℂ ↦ conj (z : ℂ) * v) hs'.symm
    have him : u.im = 0 := by
      have hh := congrArg Complex.im hbar
      simp only [Complex.conj_im] at hh
      linarith
    have hu : (u.re : ℂ) = u := Complex.ext rfl (by rw [ofReal_im, him])
    refine ⟨u.re, ?_⟩
    rw [hu]
    change s = (z : ℂ) * (conj (z : ℂ) * s)
    rw [← mul_assoc, hz, one_mul]
  · rintro ⟨r, rfl⟩
    rw [mem_rotatingLine, zpow_ofNat, map_mul, conj_ofReal]
    calc
      (z : ℂ) * r = ((z : ℂ) * conj (z : ℂ)) * ((z : ℂ) * r) := by rw [hz, one_mul]
      _ = (z : ℂ) ^ 2 * (conj (z : ℂ) * r) := by ring

/-- On the marked boundary, the actual moving fibre is the pinned real
Cayley chart, with the original rotating-line real parameter. -/
theorem roundTorusMovingHemisphereDiscCoordinate_boundary_cayley (a z : Circle) (r : ℝ) :
    roundTorusMovingHemisphereDiscCoordinate a z ((z : ℂ) * r) =
      ((a * z : Circle) : ℂ) * (I - ((r / 2 : ℝ) : ℂ)) / (((r / 2 : ℝ) : ℂ) + I) := by
  have hz := circle_mul_conj z
  let w : ℂ := ((r / 2 : ℝ) : ℂ)
  have hden : 1 + (Complex.normSq (z : ℂ) : ℂ) = 2 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe]
    norm_num
  have hw₀ : w = (r : ℂ) / 2 := Complex.ofReal_div _ _
  have hq : roundTorusMovingHemisphereDiscCoeff z * ((z : ℂ) * r) = I * w := by
    rw [roundTorusMovingHemisphereDiscCoeff, hden, hw₀]
    calc
      I * conj (z : ℂ) / 2 * ((z : ℂ) * (r : ℂ)) =
          (I * (r : ℂ) / 2) * ((z : ℂ) * conj (z : ℂ)) := by ring
      _ = _ := by rw [hz, mul_one]; ring
  have hw : w + I ≠ 0 := by
    intro he
    have him := congrArg Complex.im he
    simp [w] at him
  have he : w + I = I * (1 - I * w) := by
    calc
      w + I = I - (I * I) * w := by rw [Complex.I_mul_I]; ring
      _ = _ := by ring
  have hd : 1 - I * w ≠ 0 := by
    intro hh
    exact hw (by rw [he, hh, mul_zero])
  rw [roundTorusMovingHemisphereDiscCoordinate, hq]
  change (a : ℂ) * ((z : ℂ) + I * ((z : ℂ) * r) / (1 - I * w)) =
    (a : ℂ) * (z : ℂ) * (I - w) / (w + I)
  rw [he]
  have hwr : (r : ℂ) = 2 * w := by simp [w, Complex.ofReal_div]; ring
  rw [hwr]
  field_simp [hd, I_ne_zero]
  ring_nf
  rw [show I ^ 2 = -1 by rw [pow_two, Complex.I_mul_I]]
  ring

end JainFirst.NativeInterface.V2
