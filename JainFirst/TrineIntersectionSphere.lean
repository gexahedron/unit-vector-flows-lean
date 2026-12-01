module

public import JainFirst.TrineClasses
public import JainFirst.TrineIntersections
import Mathlib.Tactic.FinCases

/-!
# Diagonal intersections on the ambient sphere classes

The coordinate indexed by `i` is the sum of the degrees in the next two factors.
Rotating the factors cyclically permutes the diagonal pair maps.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti

namespace JainFirst

local notation "intCoeffs" => ModuleCat.of ℤ ℤ
local notation "H₂" => Functor.obj (singularHomologyFunctor _ 2) intCoeffs

/-- The diagonal intersections of an ambient class in the integral sphere basis. -/
theorem trineIntersection_singularHomologyπ (p : TrineProduct)
    (a : IntegralSecondHomology TrineProduct) :
    trineIntersection (trinePair.singularHomologyπ intCoeffs 2 a) =
      sphereIntersections (trineSecondHomologyCoordinates p a) := by
  funext i
  rw [trineIntersection_sphere_projectionDegrees]
  simp only [trineProjectionDegrees_apply, ← trineSecondHomologyCoordinates_apply p]
  fin_cases i <;> rfl

/-- Rotation by `j` changes the index of the cyclic projection from `i` to `i - j`. -/
theorem trinePairRotate_comp_trineDiagonalPairMap (i j : Fin 3) :
    ((End.of trinePairRotate) ^ j.val).asHom ≫ trineDiagonalPairMap i =
      trineDiagonalPairMap (i - j) := by
  apply TopPair.hom_ext_of_fst
  rw [TopPair.Hom.fst_comp, trineDiagonalPairMap_fst, trineDiagonalPairMap_fst]
  apply TopCat.ext
  intro p
  fin_cases i <;> fin_cases j <;> rfl

/-- The intersection coordinates of the rotated discs are cyclic permutations of the
coordinates of the original disc. -/
theorem trineIntersection_trineDiscClasses (i j : Fin 3) :
    trineIntersection (trineDiscClasses j (1 : ℤ)) i =
      trineIntersection (trineDiscClass (1 : ℤ)) (i - j) := by
  have h : trineDiscClasses j ≫
        TopPair.singularHomologyMap (trineDiagonalPairMap i) intCoeffs 2 =
      trineDiscClass ≫ TopPair.singularHomologyMap (trineDiagonalPairMap (i - j)) intCoeffs 2 := by
    rw [trineDiscClasses, Category.assoc, ← TopPair.singularHomologyMap_comp,
      trinePairRotate_comp_trineDiagonalPairMap]
  exact congrArg (fun f => (f ≫ diagonalRelativeDegree) (1 : ℤ)) h

end JainFirst
