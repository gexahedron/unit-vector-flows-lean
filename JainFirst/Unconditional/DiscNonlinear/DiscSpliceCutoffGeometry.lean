module

public import JainFirst.Unconditional.DiscResidual.Coordinate

/-! The same fixed cutoff that occurs in the published preglue, in its
oriented physical strip coordinates. Its derivative is carried only by
the literal transition annulus, with one bound independent of the node
and the side. This does not assert that its derivative tends to zero. -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000

local notation "Point" => ℝ × ℝ

def physicalCutoff (upper : Bool) (node : ℝ) (z : Point) : ℝ :=
  insertionCutoff (sideCoordinate upper node z)

def physicalTransition (upper : Bool) (node : ℝ) : Set Point :=
  {z | 1 / 8 ≤ ‖sideCoordinate upper node z‖ ∧ ‖sideCoordinate upper node z‖ < 1 / 4}

theorem physicalCutoff_contDiff (upper : Bool) (node : ℝ) :
    ContDiff ℝ ∞ (physicalCutoff upper node) :=
  insertionCutoff_contDiff.comp (sideCoordinate_contDiff upper node)

theorem physicalCutoff_fderiv (upper : Bool) (node : ℝ) (z : Point) :
    fderiv ℝ (physicalCutoff upper node) z =
      (fderiv ℝ insertionCutoff (sideCoordinate upper node z)).comp (sideLinear upper) :=
  ((hasFDerivAt_insertionCutoff _).comp z (hasFDerivAt_sideCoordinate upper node z)).fderiv

theorem physicalCutoff_fderiv_zero (upper : Bool) (node : ℝ) {z : Point}
    (hz : z ∉ physicalTransition upper node) :
    fderiv ℝ (physicalCutoff upper node) z = 0 := by
  rw [physicalCutoff_fderiv]
  by_cases hcore : ‖sideCoordinate upper node z‖ < 1 / 8
  · rw [fderiv_insertionCutoff_core hcore,ContinuousLinearMap.zero_comp]
  · have hfar : 1 / 4 ≤ ‖sideCoordinate upper node z‖ :=
      le_of_not_gt fun h ↦ hz ⟨le_of_not_gt hcore,h⟩
    rw [fderiv_insertionCutoff_of_one_quarter_le hfar,ContinuousLinearMap.zero_comp]

theorem exists_physicalCutoff_uniform_bound :
    ∃ C ≥ (0 : ℝ), ∀ (upper : Bool) (node : ℝ) (z : Point),
      ‖physicalCutoff upper node z‖ + ‖fderiv ℝ (physicalCutoff upper node) z‖ ≤ C := by
  obtain ⟨L,hL,hBound⟩ := exists_norm_fderiv_insertionCutoff_le
  refine ⟨1 + L * 2,by positivity,?_⟩
  intro upper node z
  have hv : ‖physicalCutoff upper node z‖ ≤ 1 := by
    change ‖insertionCutoff (sideCoordinate upper node z)‖ ≤ 1
    rw [Real.norm_of_nonneg (insertionCutoff_nonneg _)]
    exact insertionCutoff_le_one _
  rw [physicalCutoff_fderiv]
  exact add_le_add hv (((fderiv ℝ insertionCutoff _).opNorm_comp_le _).trans
    (mul_le_mul (hBound _) (norm_sideLinear_le upper) (norm_nonneg _) hL))

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.physicalCutoff_fderiv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.physicalCutoff_fderiv_zero

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_physicalCutoff_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_physicalCutoff_uniform_bound
