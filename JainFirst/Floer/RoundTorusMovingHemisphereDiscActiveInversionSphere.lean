module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscLowerGeometry
public import JainFirst.EquatorAreaSymmetry
public import JainFirst.TiltedTorusRotations
import all JainFirst.EquatorAreaSymmetry
import all JainFirst.Floer.RoundDiscProductConstantEquator
import all JainFirst.EquatorDisc

/-! The holomorphic reciprocal map is the genuine orthogonal rotation of
the round sphere, exchanges the actual pole charts, and inverts the
boundary phase on the original equator. -/

public noncomputable section

open Complex Function Manifold Matrix Set TauCeti WithLp
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold MatrixGroups Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 80000

local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "S" => OnePoint.homeomorphSphere

private def swapUnitary : Matrix.unitaryGroup (Fin 2) ℂ := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  refine ⟨M, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]

private theorem swapUnitary_toUnits : (Unitary.toUnits swapUnitary : GL (Fin 2) ℂ) = reciprocalMatrix := by
  apply Units.ext
  rfl

/-- The actual round rotation determined by the unitary swap matrix. -/
def roundTorusMovingHemisphereDiscReciprocalRotation : SO₃ := pauliRotationHom swapUnitary

local notation "R" => roundTorusMovingHemisphereDiscReciprocalRotation
local notation "rot" => TiltedTorus.sphereRotation

private theorem round_reciprocal (x : OnePoint ℂ) : rot R (S x) = S (reciprocal x) := by
  apply Subtype.ext
  apply WithLp.ofLp_injective (p := 2)
  rw [TiltedTorus.sphereRotation_coordinates, OnePoint.coe_homeomorphSphere,
    OnePoint.coe_homeomorphSphere, ofLp_toLp, ofLp_toLp]
  unfold roundTorusMovingHemisphereDiscReciprocalRotation
  rw [coe_pauliRotationHom, ← Matrix.UnitaryGroup.sphereCoords_toUnits_smul, swapUnitary_toUnits]
  rfl

/-- The rotation interchanges the original two inverse pole charts at
all complex parameters, including zero and hence the actual poles. -/
theorem roundTorusMovingHemisphereDiscReciprocal_poleChart (z : ℂ) :
    rot R (S ((hemisphereChart false).symm z)) = S ((hemisphereChart true).symm z) := by
  change rot R (S (OnePoint.affineChart.symm z)) = S (OnePoint.invChart.symm z)
  rw [OnePoint.affineChart_symm_apply, round_reciprocal, reciprocal_apply_coe]

/-- On the original equator the physical rotation reads intrinsic circle
inversion, not complex conjugation of the ambient disc or its class. -/
theorem roundTorusMovingHemisphereDiscReciprocal_circle (a : Circle) :
    rot R (roundDiscSphereEquatorPoint a).val = (roundDiscSphereEquatorPoint a⁻¹).val := by
  have h (b : Circle) : (roundDiscSphereEquatorPoint b).val = S (b : ℂ) :=
    roundRiemannSphere_apply (b : ℂ)
  rw [h, h, round_reciprocal, reciprocal_apply_coe,
    OnePoint.invChart_symm_of_ne_zero (Circle.coe_ne_zero a)]
  rfl

/-- The identity matrix is the identity on the actual native sphere. -/
theorem roundTorusMovingHemisphereDiscSphereRotation_one (x : UnitSphere) : rot (1 : SO₃) x = x := by
  apply Subtype.ext
  apply WithLp.ofLp_injective (p := 2)
  rw [TiltedTorus.sphereRotation_coordinates]
  exact Matrix.one_mulVec _

end JainFirst.NativeInterface.V2
