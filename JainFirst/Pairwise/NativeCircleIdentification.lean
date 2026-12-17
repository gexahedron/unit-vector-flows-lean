module

public import JainFirst.Pairwise.NativeTrineCircleCapGeometry
public import JainFirst.Pairwise.TrineAmbientOtherCircle

@[expose] public section

/-! Exact identification of the affine cap boundary with the actual ambient chart circles.
The affine sphere chart reverses the longitude, so its forward source parameter t
corresponds to chart longitude -t; the phase ordering is also exchanged. -/
noncomputable section
open Set WithLp
namespace JainFirst.Pairwise.NativeCircleIdentification
open NativeTrineWeights TrineAmbient

private theorem affine_unit_coordinates (w : ℂ) (hw : Complex.normSq w = 1) :
    ofLp (affineRoundSphere w : Vec3) = ![w.re,-w.im,0] := by
  change ofLp (OnePoint.homeomorphSphere (w : OnePoint ℂ) : Vec3) = _
  rw [OnePoint.coe_homeomorphSphere, ofLp_toLp, OnePoint.sphereCoords_coe, hw]
  ext i
  fin_cases i <;> norm_num [Pi.smul_apply, smul_eq_mul] <;> ring

private theorem affine_phase_coordinates (rev : Bool) (i : Fin 3) (t : ℝ) :
    ofLp (affineRoundSphere (capPhase rev i * (Circle.exp t : ℂ)) : Vec3) =
      ![(capPhase rev i * (Circle.exp t : ℂ)).re,
        -(capPhase rev i * (Circle.exp t : ℂ)).im,0] := by
  apply affine_unit_coordinates
  rw [Complex.normSq_mul, capPhase_normSq, one_mul]
  simp [← Complex.sq_norm]

private theorem cos_alpha : Real.cos (2*Real.pi/3) = -(1/2 : ℝ) := by
  rw [show 2*Real.pi/3 = 2*(Real.pi/3) by ring, Real.cos_two_mul, Real.cos_pi_div_three]
  norm_num

private theorem sin_alpha : Real.sin (2*Real.pi/3) = Real.sqrt 3 / 2 := by
  rw [show 2*Real.pi/3 = 2*(Real.pi/3) by ring, Real.sin_two_mul,
    Real.sin_pi_div_three, Real.cos_pi_div_three]
  ring

/-- The reversed phase order in the affine filling is the first actual chart circle,
with the opposite real longitude parameter. -/
theorem commonCircleBoundary_true_eq_chart (t : ℝ) :
    (commonCircleBoundary true (Circle.exp t)).val = ambientMap (axisPoint (-t)) := by
  apply Prod.ext
  · apply Subtype.ext
    apply ofLp_injective (p := 2)
    change ofLp (affineRoundSphere (capPhase true 0 * (Circle.exp t : ℂ)) : Vec3) = _
    rw [affine_phase_coordinates]
    have he := congrArg Prod.fst (ambientMap_axisPoint_coe (-t))
    dsimp only at he
    erw [he]
    ext i
    fin_cases i <;>
      simp [capPhase, SphereCylinder.angleVector, SphereCylinder.radius, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · apply Prod.ext
    · apply Subtype.ext
      apply ofLp_injective (p := 2)
      change ofLp (affineRoundSphere (capPhase true 1 * (Circle.exp t : ℂ)) : Vec3) = _
      rw [affine_phase_coordinates]
      have he := congrArg (fun p : Vec3 × (Vec3 × Vec3) => p.2.1)
        (ambientMap_axisPoint_coe (-t))
      dsimp only at he
      erw [he]
      ext i
      fin_cases i <;>
        simp [capPhase, capCubeRoot, SphereCylinder.angleVector, SphereCylinder.radius, Circle.coe_exp,
          Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Real.cos_add, Real.sin_add,
          cos_alpha, sin_alpha] <;> ring
    · apply Subtype.ext
      apply ofLp_injective (p := 2)
      change ofLp (affineRoundSphere (capPhase true 2 * (Circle.exp t : ℂ)) : Vec3) = _
      rw [affine_phase_coordinates]
      have he := congrArg (fun p : Vec3 × (Vec3 × Vec3) => p.2.2)
        (ambientMap_axisPoint_coe (-t))
      dsimp only at he
      erw [he]
      ext i
      fin_cases i <;>
        simp [capPhase, capCubeRoot, SphereCylinder.angleVector, SphereCylinder.radius, Circle.coe_exp,
          Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Real.cos_sub, Real.sin_sub,
          cos_alpha, sin_alpha] <;> ring

/-- The forward phase order is the second actual chart circle, with the same
longitude reversal. This is the native factor swap, not the other q-arc chart. -/
theorem commonCircleBoundary_false_eq_other_chart (t : ℝ) :
    (commonCircleBoundary false (Circle.exp t)).val = otherAmbientMap (axisPoint (-t)) := by
  have h := congrArg swapLast (commonCircleBoundary_true_eq_chart t)
  exact h

end JainFirst.Pairwise.NativeCircleIdentification
