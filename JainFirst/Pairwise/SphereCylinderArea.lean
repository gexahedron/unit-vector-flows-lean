module

public import JainFirst.Pairwise.SphereCylinder
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Actual derivative and area calculation for the sphere cylinder

The angular cylinder map has the round area pullback `dθ ∧ dh`.
All derivatives below are derivatives of the displayed actual map.
-/

namespace JainFirst.Pairwise.SphereCylinder

noncomputable section
open Set
open scoped ContDiff

abbrev Plane := ℝ × ℝ

def angleVector (z : Plane) : Vec3 :=
  !₂[radius z.2 * Real.cos z.1, radius z.2 * Real.sin z.1, z.2]

theorem angleVector_eq_point (θ : ℝ) (h : Height) :
    angleVector (θ, h) = (point h (Circle.exp θ) : Vec3) := by
  ext i
  fin_cases i <;> simp [angleVector, point, vector, Circle.coe_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem angleVector_norm {z : Plane} (hz : z.2 ∈ Ioo (-1 : ℝ) 1) :
    ‖angleVector z‖ = 1 := by
  exact (congrArg norm (angleVector_eq_point z.1 ⟨z.2, hz⟩)).trans
    (vector_norm ⟨z.2, hz⟩ (Circle.exp z.1))

theorem hasDerivAt_radius {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt radius (-h / radius h) h := by
  have hr := ne_of_gt (radius_pos ⟨h, hh⟩)
  have hx : 1 - h ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr (height_sq_lt_one ⟨h, hh⟩))
  have hf : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * h) h := by
    convert (hasDerivAt_const h (1 : ℝ)).sub ((hasDerivAt_id h).pow 2) using 1
    · rfl
    · simp
  change HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) (-h / radius h) h
  convert hf.sqrt hx using 1
  dsimp [radius] at hr ⊢
  field_simp

theorem contDiffAt_angleVector {z : Plane} (hz : z.2 ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ angleVector z := by
  have hr : ContDiffAt ℝ ∞ (fun w : Plane ↦ radius w.2) z := by
    change ContDiffAt ℝ ∞ (fun w : Plane ↦ Real.sqrt (1 - w.2 ^ 2)) z
    exact (contDiffAt_const.sub (contDiffAt_snd.pow 2)).sqrt
      (ne_of_gt (sub_pos.mpr (height_sq_lt_one ⟨z.2, hz⟩)))
  apply contDiffAt_euclidean.mpr
  intro i
  fin_cases i <;> dsimp [angleVector] <;> fun_prop

def angleDerivative (z : Plane) : Plane →L[ℝ] Vec3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![
      (-radius z.2 * Real.sin z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-z.2 / radius z.2 * Real.cos z.1) • ContinuousLinearMap.snd ℝ ℝ ℝ,
      (radius z.2 * Real.cos z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-z.2 / radius z.2 * Real.sin z.1) • ContinuousLinearMap.snd ℝ ℝ ℝ,
      ContinuousLinearMap.snd ℝ ℝ ℝ])

theorem angleDerivative_apply (z u : Plane) :
    angleDerivative z u =
      !₂[-radius z.2 * Real.sin z.1 * u.1 - z.2 / radius z.2 * Real.cos z.1 * u.2,
         radius z.2 * Real.cos z.1 * u.1 - z.2 / radius z.2 * Real.sin z.1 * u.2,
         u.2] := by
  ext i
  fin_cases i <;> simp [angleDerivative] <;> ring

theorem hasFDerivAt_angleVector {z : Plane} (hz : z.2 ∈ Ioo (-1 : ℝ) 1) :
    HasFDerivAt angleVector (angleDerivative z) z := by
  have hr := (hasDerivAt_radius hz).comp_hasFDerivAt z
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have hc := (Real.hasDerivAt_cos z.1).comp_hasFDerivAt z
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have hs := (Real.hasDerivAt_sin z.1).comp_hasFDerivAt z
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  apply hasFDerivWithinAt_univ.mp
  apply hasFDerivWithinAt_euclidean.mpr
  intro i
  fin_cases i
  · apply (hr.mul hc).hasFDerivWithinAt.congr_fderiv
    apply ContinuousLinearMap.ext
    intro u
    simp [angleDerivative]
    ring
  · apply (hr.mul hs).hasFDerivWithinAt.congr_fderiv
    apply ContinuousLinearMap.ext
    intro u
    simp [angleDerivative]
    ring
  · apply (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).hasFDerivWithinAt.congr_fderiv
    apply ContinuousLinearMap.ext
    intro u
    simp [angleDerivative]

/-- The native round sphere area is evaluated by this ordinary triple product. -/
def triple (p u v : Vec3) : ℝ :=
  p 0 * (u 1 * v 2 - u 2 * v 1) +
  p 1 * (u 2 * v 0 - u 0 * v 2) +
  p 2 * (u 0 * v 1 - u 1 * v 0)

theorem angleDerivative_area {z : Plane} (hz : z.2 ∈ Ioo (-1 : ℝ) 1)
    (u v : Plane) :
    triple (angleVector z) (angleDerivative z u) (angleDerivative z v) =
      u.1 * v.2 - u.2 * v.1 := by
  have hr := radius_sq ⟨z.2, hz⟩
  have hr0 := ne_of_gt (radius_pos ⟨z.2, hz⟩)
  have ht := Real.sin_sq_add_cos_sq z.1
  rw [angleDerivative_apply, angleDerivative_apply]
  dsimp [triple, angleVector]
  calc
    _ = (radius z.2 ^ 2 + z.2 ^ 2) *
        (Real.sin z.1 ^ 2 + Real.cos z.1 ^ 2) * (u.1 * v.2 - u.2 * v.1) := by
      field_simp
      ring
    _ = _ := by
      have hsum : radius z.2 ^ 2 + z.2 ^ 2 = 1 := by
        simpa using (add_eq_of_eq_sub hr)
      rw [hsum, ht]
      ring

/-- Pullback equality for the actual Frechet derivative. -/
theorem angleVector_area {z : Plane} (hz : z.2 ∈ Ioo (-1 : ℝ) 1)
    (u v : Plane) :
    triple (angleVector z) (fderiv ℝ angleVector z u) (fderiv ℝ angleVector z v) =
      u.1 * v.2 - u.2 * v.1 := by
  rw [(hasFDerivAt_angleVector hz).fderiv]
  exact angleDerivative_area hz u v

end
end JainFirst.Pairwise.SphereCylinder
