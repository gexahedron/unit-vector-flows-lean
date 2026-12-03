module

public import JainFirst.Floer.RoundDiscProductConstantEquator
public import JainFirst.Native.TrineDiscEvaluationHomeomorph
import all JainFirst.Floer.RoundDiscProductConstantEquator
import all JainFirst.Floer.RoundDiscProductMarkedQuotient
import all JainFirst.Native.TrineDiscEvaluationHomeomorph
import Mathlib.Topology.Constructions.SumProd

/-! Classwise evaluation for the actual moving-trine and constant-equator
branch, with the original compact-open map and mark topology. -/

public noncomputable section

open TauCeti
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 110000

local notation "Jₚ" => discProductStructure triangleProductStructure TiltedTorus.sphereStructure
local notation "B(" i "," a ")" => roundDiscProductConstantClass (roundDiscSphereEquatorPoint a) (trineDiagonalBasis i)

private local instance (i : Fin 3) :
    TopologicalSpace (DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)) :=
  discModuliTopology (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)

/-- The marked quotient in the integral trine class with zero equator class
is homeomorphic to the entire literal product brane; the first coordinate
is the actual trine mark and the second is the constant sphere point. -/
def roundTrineEquatorClassEvaluationHomeomorph (i : Fin 3) (a : Circle) :
    DiscModuli Jₚ 1 B(i,a) ≃ₜ (triangle × roundDiscSphereEquator) :=
  (roundDiscMarkedEquatorHomeomorph triangleProductStructure (roundDiscSphereEquatorPoint a)
    (trineDiagonalBasis i)).trans ((triangleClassEvaluationHomeomorph i).prodCongr
      (Homeomorph.refl roundDiscSphereEquator))

/-- The homeomorphism reads the original geometric evaluation of the same
marked representative, not a homotopic or flattened evaluation. -/
theorem roundTrineEquatorClassEvaluationHomeomorph_apply (i : Fin 3) (a : Circle)
    (u : DiscModuli Jₚ 1 B(i,a)) :
    let p := roundTrineEquatorClassEvaluationHomeomorph i a u
    (p.1.val, p.2.val) = (DiscModuli.eval 0 u).val := by
  induction u using Quotient.inductionOn with
  | h v => exact Prod.ext rfl rfl

end JainFirst.NativeInterface.V2
