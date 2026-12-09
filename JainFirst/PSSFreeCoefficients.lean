module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Scalar extension in the generator basis

The scalar extension of the free module on the pearl or chord generators is the free
module on the same generators. In this basis a coefficient of any differential, PSS map
or homotopy becomes its image under the coefficient ring homomorphism. This justifies
using scalar extension in `PSSComparison` for class-weighted counts.
-/

public noncomputable section

open CategoryTheory
open scoped TensorProduct ChangeOfRings

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.PSS

variable {R S I J : Type} [CommRing R] [CommRing S]

/-- The canonical generator basis identifies extension of scalars with coefficient change. -/
def freeBaseChange (φ : R →+* S) (I : Type) :
    (ModuleCat.extendScalars φ).obj (ModuleCat.of R (I →₀ R)) ≃ₗ[S] (I →₀ S) := by
  letI := φ.toAlgebra
  exact (Finsupp.basisSingleOne.baseChange S).repr

/-- In generator coordinates a pure tensor has the expected specialized coefficients. -/
theorem freeBaseChange_tmul_apply (φ : R →+* S) (s : S) (v : I →₀ R) (i : I) :
    freeBaseChange φ I (s ⊗ₜ[R, φ] v) i = s * φ (v i) := by
  let := φ.toAlgebra
  change (Finsupp.basisSingleOne.baseChange S).repr (s ⊗ₜ[R] v) i = _
  rw [Module.Basis.baseChange_repr_tmul]
  change φ (v i) * s = s * φ (v i)
  exact mul_comm _ _

/-- The matrix entry of a scalar-extended map is the image of its original matrix entry.
This applies to both PSS maps and inverse homotopies, without any flatness premise. -/
theorem freeBaseChange_map_coefficient (φ : R →+* S)
    (f : ModuleCat.of R (I →₀ R) ⟶ ModuleCat.of R (J →₀ R)) (i : I) (j : J) :
    freeBaseChange φ J
        ((ModuleCat.extendScalars φ).map f ((1 : S) ⊗ₜ[R, φ] Finsupp.single i 1)) j =
      φ (f (Finsupp.single i 1) j) := by
  change freeBaseChange φ J
    ((1 : S) ⊗ₜ[R, φ] (f (Finsupp.single i 1))) j = _
  exact (freeBaseChange_tmul_apply φ 1 (f (Finsupp.single i 1)) j).trans (one_mul _)

end JainFirst.PSS
