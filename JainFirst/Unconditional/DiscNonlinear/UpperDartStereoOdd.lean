module

public import JainFirst.Floer.V4.PairExistence.GraphAxisSmooth
import all JainFirst.Floer.V4.PairExistence.GraphAxisSmooth
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! The physical, time-one upper disc fibre is a product of round
exponentials followed by the original height rotation. In each dart its
normalised stereographic displacement about that same rotated centre
is exactly odd in the *unrestricted* old linear direction. This is
a real algebraic symmetry of the literal matrix exponential. No
smooth reparametrisation or assertion about a lower trine is used. -/

@[expose] public noncomputable section

open LieAlgebra.Orthogonal Matrix NormedSpace TauCeti WithLp
open scoped Matrix.Norms.Operator BigOperators

namespace JainFirst.Unconditional.DiscNonlinear

open Floer.V4

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Raw" => Fin 3 → ℝ
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- Raw coordinates of twice the centred stereographic readout. Its
denominator is nonzero near the centre; the oddness identity below
also respects Lean's totalized division away from the germ. -/
def upperDartStereo (x y : Raw) : Raw :=
  (2 / (1 + x ⬝ᵥ y)) • (y - (x ⬝ᵥ y) • x)

private def upperDartTurn (x : Raw) : M₃ := (2 : ℝ) • vecMulVec x x - 1

private theorem upperDartTurn_apply (x y : Raw) :
    upperDartTurn x *ᵥ y = (2 * (x ⬝ᵥ y)) • x - y := by
  have hout : vecMulVec x x *ᵥ y = (x ⬝ᵥ y) • x := by
    funext i
    change (∑ j, (x i * x j) * y j) = (∑ j, x j * y j) * x i
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, mul_comm]
  rw [upperDartTurn, sub_mulVec, smul_mulVec, hout, one_mulVec, smul_smul]

private theorem upperDartTurn_generator (x u : Raw) (hx : x ⬝ᵥ x = 1) :
    SemiconjBy (upperDartTurn x) (crossProductMatrix ℝ (x ⨯₃ u))
      (-(crossProductMatrix ℝ (x ⨯₃ u))) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  simp only [← mulVec_mulVec, neg_mulVec, crossProductMatrix_mulVec,
    cross_cross_eq_smul_sub_smul, upperDartTurn_apply, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hx, dotProduct_comm u x]
  funext i
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem upperDartStereo_turn (x y : Raw) (hx : x ⬝ᵥ x = 1) :
    upperDartStereo x (upperDartTurn x *ᵥ y) = -upperDartStereo x y := by
  have hdot : x ⬝ᵥ (upperDartTurn x *ᵥ y) = x ⬝ᵥ y := by
    rw [upperDartTurn_apply, dotProduct_sub, dotProduct_smul, hx, smul_eq_mul]
    ring
  unfold upperDartStereo
  rw [hdot, upperDartTurn_apply]
  funext i
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Odd in the actual old direction, for the literal axis exponential.
There is no orthogonality premise on the input direction. -/
theorem upperDartStereo_axis_neg (x u : Raw) (hx : x ⬝ᵥ x = 1) :
    upperDartStereo x (ofLp (sphereAxisAmbient (x ⨯₃ (-u)) 1 (toLp 2 x))) =
      -upperDartStereo x (ofLp (sphereAxisAmbient (x ⨯₃ u) 1 (toLp 2 x))) := by
  have hfix : upperDartTurn x *ᵥ x = x := by
    rw [upperDartTurn_apply, hx, mul_one]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have he := congrArg (fun A : M₃ ↦ A *ᵥ x)
    (upperDartTurn_generator x u hx).exp_right.eq
  simp only [← mulVec_mulVec, hfix] at he
  simp only [sphereAxisAmbient, ofLp_toLp, one_smul, map_neg]
  rw [← he]
  exact upperDartStereo_turn x _ hx

private theorem upperDartStereo_rotation (R : specialOrthogonalGroup (Fin 3) ℝ) (x y : Raw) :
    upperDartStereo ((R : M₃) *ᵥ x) ((R : M₃) *ᵥ y) =
      (R : M₃) *ᵥ upperDartStereo x y := by
  have hdot := mem_orthogonalGroup_iff_dotProduct_mulVec.mp
    (mem_specialOrthogonalGroup_iff.mp R.property).1 x y
  simp only [upperDartStereo, hdot, mulVec_smul, mulVec_sub]

/-- At physical time one, keep the original selected height axis and the
literal physical centre after that rotation on both sides. -/
theorem upperDartStereo_height_axis_neg (a : Vec3) (x u : Raw) (hx : x ⬝ᵥ x = 1) :
    let R : M₃ := sphereHeightRotation a 1
    upperDartStereo (R *ᵥ x) (R *ᵥ ofLp (sphereAxisAmbient (x ⨯₃ (-u)) 1 (toLp 2 x))) =
      -upperDartStereo (R *ᵥ x) (R *ᵥ ofLp (sphereAxisAmbient (x ⨯₃ u) 1 (toLp 2 x))) := by
  dsimp only
  rw [upperDartStereo_rotation (sphereHeightRotation a 1),
    upperDartStereo_rotation (sphereHeightRotation a 1),
    upperDartStereo_axis_neg x u hx, mulVec_neg]

end JainFirst.Unconditional.DiscNonlinear

/-- info: 'JainFirst.Unconditional.DiscNonlinear.upperDartStereo_axis_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.upperDartStereo_axis_neg

/-- info: 'JainFirst.Unconditional.DiscNonlinear.upperDartStereo_height_axis_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.upperDartStereo_height_axis_neg
