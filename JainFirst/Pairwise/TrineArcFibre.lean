module

public import JainFirst.Pairwise.TrineAmbientComplex

@[expose] public noncomputable section

namespace JainFirst.Pairwise.TrineAmbient

/-- The native tangent model for the product of three spheres. -/
abbrev TrineArcFibre :=
  EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))

def trineArcPlaneCoordinates : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (LinearEquiv.finTwoArrow ℝ ℝ))

/-- Read the two coordinates on each factor in the order of the trine chart. -/
def trineArcCoordinates : TrineArcFibre ≃L[ℝ] Space :=
  trineArcPlaneCoordinates.prodCongr
    (trineArcPlaneCoordinates.prodCongr trineArcPlaneCoordinates)

theorem trineArcCoordinates_apply (v : TrineArcFibre) :
    trineArcCoordinates v =
      ((v.1 0, v.1 1), ((v.2.1 0, v.2.1 1), (v.2.2 0, v.2.2 1))) := rfl

/-- The boundary planes in common-angle, momentum and two normal coordinates. -/
def trineArcCoordinatePlane (side : Bool) : Submodule ℝ Space :=
  (pL.prod (if side then aL.prod cL else bL.prod dL)).toLinearMap.ker

@[simp] theorem trineArcCoordinatePlane_false_iff (v : Space) :
    v ∈ trineArcCoordinatePlane false ↔ v.1.2 = 0 ∧ v.2.1.2 = 0 ∧ v.2.2.2 = 0 := by
  simp [trineArcCoordinatePlane, pL, bL, dL]

@[simp] theorem trineArcCoordinatePlane_true_iff (v : Space) :
    v ∈ trineArcCoordinatePlane true ↔ v.1.2 = 0 ∧ v.2.1.1 = 0 ∧ v.2.2.1 = 0 := by
  simp [trineArcCoordinatePlane, pL, aL, cL]

def trineArcPlanes (side : Bool) (_ : ℝ) : Submodule ℝ TrineArcFibre :=
  (trineArcCoordinatePlane side).comap trineArcCoordinates.toLinearMap

@[simp] theorem trineArcPlanes_false_iff (s : ℝ) (v : TrineArcFibre) :
    v ∈ trineArcPlanes false s ↔
      (trineArcCoordinates v).1.2 = 0 ∧ (trineArcCoordinates v).2.1.2 = 0 ∧
        (trineArcCoordinates v).2.2.2 = 0 :=
  trineArcCoordinatePlane_false_iff _

@[simp] theorem trineArcPlanes_true_iff (s : ℝ) (v : TrineArcFibre) :
    v ∈ trineArcPlanes true s ↔
      (trineArcCoordinates v).1.2 = 0 ∧ (trineArcCoordinates v).2.1.1 = 0 ∧
        (trineArcCoordinates v).2.2.1 = 0 :=
  trineArcCoordinatePlane_true_iff _

/-- The common-angle axis in the affine chart. -/
def trineArcAxis (q : ℝ) : Space :=
  ((q, 0), ((0, 0), (0, 0)))

def trineArcAxisDirection : TrineArcFibre :=
  trineArcCoordinates.symm (trineArcAxis 1)

@[simp] theorem trineArcCoordinates_axisDirection :
    trineArcCoordinates trineArcAxisDirection = trineArcAxis 1 :=
  trineArcCoordinates.apply_symm_apply _

theorem trineArcAxisDirection_ne_zero : trineArcAxisDirection ≠ 0 := by
  intro h
  have hq := congrArg (fun v : TrineArcFibre ↦ (trineArcCoordinates v).1.1) h
  simp [trineArcAxis] at hq

theorem trineArcAxisDirection_mem (side : Bool) (s : ℝ) :
    trineArcAxisDirection ∈ trineArcPlanes side s := by
  cases side <;> simp [trineArcAxis]

end JainFirst.Pairwise.TrineAmbient
