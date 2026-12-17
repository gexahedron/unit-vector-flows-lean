module

public import JainFirst.Pairwise.SphereCylinderArea
public import JainFirst.Pairwise.EdgeCircleLift

@[expose] public section

/-!
# Actual form pullback along the edge circle lift

In real angular coordinates `(α,h,β)`, the lift is
`(s(h,α+β), s(-h,β))`. Its actual derivative pulls the product
round area form back to `dα ∧ dh`; the fibre coordinate cancels.
-/

namespace JainFirst.Pairwise.EdgeCircleLift

noncomputable section
open Set SphereCylinder
open scoped ContDiff

abbrev AngularSpace := Plane × ℝ

def leftCoordinates : AngularSpace →L[ℝ] Plane :=
  (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)) +
    ContinuousLinearMap.snd ℝ Plane ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ))

def rightCoordinates : AngularSpace →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ Plane ℝ).prod
    (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)))

@[simp] theorem leftCoordinates_apply (z : AngularSpace) :
    leftCoordinates z = (z.1.1 + z.2, z.1.2) := rfl

@[simp] theorem rightCoordinates_apply (z : AngularSpace) :
    rightCoordinates z = (z.2, -z.1.2) := rfl

def angularLift (z : AngularSpace) : Vec3 × Vec3 :=
  (angleVector (leftCoordinates z), angleVector (rightCoordinates z))

def angularLiftDerivative (z : AngularSpace) : AngularSpace →L[ℝ] (Vec3 × Vec3) :=
  ((angleDerivative (leftCoordinates z)).comp leftCoordinates).prod
    ((angleDerivative (rightCoordinates z)).comp rightCoordinates)

theorem right_height_mem {z : AngularSpace} (hz : z.1.2 ∈ Ioo (-1 : ℝ) 1) :
    (rightCoordinates z).2 ∈ Ioo (-1 : ℝ) 1 := by
  change -z.1.2 ∈ Ioo (-1 : ℝ) 1
  constructor <;> linarith [hz.1, hz.2]

theorem contDiffAt_angularLift {z : AngularSpace} (hz : z.1.2 ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ angularLift z :=
  ((contDiffAt_angleVector (z := leftCoordinates z) hz).comp z
    leftCoordinates.contDiff.contDiffAt).prodMk
    ((contDiffAt_angleVector (z := rightCoordinates z) (right_height_mem hz)).comp z
      rightCoordinates.contDiff.contDiffAt)

theorem hasFDerivAt_angularLift {z : AngularSpace} (hz : z.1.2 ∈ Ioo (-1 : ℝ) 1) :
    HasFDerivAt angularLift (angularLiftDerivative z) z :=
  ((hasFDerivAt_angleVector (z := leftCoordinates z) hz).comp z
    leftCoordinates.hasFDerivAt).prodMk
    ((hasFDerivAt_angleVector (z := rightCoordinates z) (right_height_mem hz)).comp z
      rightCoordinates.hasFDerivAt)

theorem angularLift_eq_lift (α β : ℝ) (h : Height) :
    angularLift ((α, h), β) =
      (((lift (h, Circle.exp α) (Circle.exp β)).val.1 : Vec3),
       ((lift (h, Circle.exp α) (Circle.exp β)).val.2 : Vec3)) := by
  apply Prod.ext
  · change angleVector (α + β, h) = (point h (Circle.exp α * Circle.exp β) : Vec3)
    rw [← Circle.exp_add]
    exact angleVector_eq_point (α + β) h
  · change angleVector (β, -(h : ℝ)) = (point (negHeight h) (Circle.exp β) : Vec3)
    exact angleVector_eq_point β (negHeight h)

theorem angularLiftDerivative_area {z : AngularSpace}
    (hz : z.1.2 ∈ Ioo (-1 : ℝ) 1) (u v : AngularSpace) :
    triple (angularLift z).1 (angularLiftDerivative z u).1 (angularLiftDerivative z v).1 +
      triple (angularLift z).2 (angularLiftDerivative z u).2 (angularLiftDerivative z v).2 =
        u.1.1 * v.1.2 - u.1.2 * v.1.1 := by
  change triple (angleVector (leftCoordinates z))
      (angleDerivative (leftCoordinates z) (leftCoordinates u))
      (angleDerivative (leftCoordinates z) (leftCoordinates v)) +
    triple (angleVector (rightCoordinates z))
      (angleDerivative (rightCoordinates z) (rightCoordinates u))
      (angleDerivative (rightCoordinates z) (rightCoordinates v)) = _
  rw [angleDerivative_area (z := leftCoordinates z) hz,
    angleDerivative_area (z := rightCoordinates z) (right_height_mem hz)]
  simp only [leftCoordinates_apply, rightCoordinates_apply]
  ring

/-- Pullback equality for the actual derivative of the actual native lift. -/
theorem angularLift_area {z : AngularSpace}
    (hz : z.1.2 ∈ Ioo (-1 : ℝ) 1) (u v : AngularSpace) :
    triple (angularLift z).1 (fderiv ℝ angularLift z u).1 (fderiv ℝ angularLift z v).1 +
      triple (angularLift z).2 (fderiv ℝ angularLift z u).2 (fderiv ℝ angularLift z v).2 =
        u.1.1 * v.1.2 - u.1.2 * v.1.1 := by
  rw [(hasFDerivAt_angularLift hz).fderiv]
  exact angularLiftDerivative_area hz u v

/-- The auxiliary complex-plane contribution is untouched by circle lifting. -/
theorem lifted_trace_area {z : AngularSpace} (hz : z.1.2 ∈ Ioo (-1 : ℝ) 1)
    (u v : AngularSpace) (a b : ℝ × ℝ)
    (hbase : a.1 * b.2 - a.2 * b.1 + u.1.1 * v.1.2 - u.1.2 * v.1.1 = 0) :
    a.1 * b.2 - a.2 * b.1 +
      triple (angularLift z).1 (fderiv ℝ angularLift z u).1 (fderiv ℝ angularLift z v).1 +
      triple (angularLift z).2 (fderiv ℝ angularLift z u).2 (fderiv ℝ angularLift z v).2 = 0 := by
  have h := angularLift_area hz u v
  linarith

end
end JainFirst.Pairwise.EdgeCircleLift
