module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.VectorBundle.Basic
public import TauCeti.Topology.Algebra.Module.Determinant

/-!
# The squared determinant line of a complex vector bundle

The squared determinant of a complex coordinate change defines the coordinate
change of a complex line. These transitions preserve the original cover and
are the cocycle of the squared top complex exterior power.
-/

public noncomputable section

open Set

namespace JainFirst

variable {B F ι : Type*} [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The squared determinant line in the atlas of a finite-rank complex vector bundle core. -/
def squaredDeterminantCore (C : VectorBundleCore ℂ B F ι) : VectorBundleCore ℂ B ℂ ι where
  baseSet := C.baseSet
  isOpen_baseSet := C.isOpen_baseSet
  indexAt := C.indexAt
  mem_baseSet_at := C.mem_baseSet_at
  coordChange i j b := (C.coordChange i j b).det ^ 2 • ContinuousLinearMap.id ℂ ℂ
  coordChange_self i b hb z := by
    have h : C.coordChange i i b = ContinuousLinearMap.id ℂ F :=
      ContinuousLinearMap.ext (C.coordChange_self i b hb)
    rw [h, ContinuousLinearMap.det_id]
    simp
  continuousOn_coordChange i j :=
    ((ContinuousLinearMap.continuous_det.comp_continuousOn
      (C.continuousOn_coordChange i j)).pow 2).smul continuousOn_const
  coordChange_comp i j k b hb z := by
    have h : (C.coordChange j k b).comp (C.coordChange i j b) = C.coordChange i k b :=
      ContinuousLinearMap.ext (C.coordChange_comp i j k b hb)
    have hd := congrArg ContinuousLinearMap.det h
    rw [ContinuousLinearMap.det_comp] at hd
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_pow, hd]

/-- The line transitions multiply by the squared determinant of the ambient transitions. -/
@[simp]
theorem squaredDeterminantCore_coordChange_apply (C : VectorBundleCore ℂ B F ι)
    (i j : ι) (b : B) (z : ℂ) :
    (squaredDeterminantCore C).coordChange i j b z =
      (C.coordChange i j b).det ^ 2 * z := by
  simp [squaredDeterminantCore]

end JainFirst
