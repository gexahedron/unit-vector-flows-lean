module

public import JainFirst.EquatorTorusDisc
import all JainFirst.EquatorTorusHomology

/-!
# Determining the product-equator Maslov pairing on explicit hemispheres

The existing hemisphere basis reduces comparison of any two integral relative
pairings to the inserted hemisphere discs. In particular, a relative pairing
which takes the value two on every such disc is the product Maslov pairing.
-/

public noncomputable section

open CategoryTheory
open scoped BigOperators

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The factor and hemisphere coordinates give an explicit test for equality
of integral relative pairings on the product equator. -/
theorem equatorTorusRelativeHom_ext {n : ℕ}
    {f g : (equatorTorusPair n).singularHomology Zₘ 2 ⟶ Zₘ}
    (h : ∀ v : Fin n × Bool, f (hemisphereClass v) = g (hemisphereClass v)) : f = g := by
  apply ModuleCat.hom_ext
  apply (equatorTorusHemisphereBasis n).ext
  intro v
  simpa only [equatorTorusHemisphereBasis_apply] using h v

/-- Each of the two hemisphere classes in each sphere factor has Maslov
index two for the existing sum of the factor pairings. -/
theorem equatorTorusRelativeMaslov_hemisphereClass {n : ℕ} (v : Fin n × Bool) :
    equatorTorusRelativeMaslov n (hemisphereClass v) = 2 := by
  rw [equatorTorusRelativeMaslov_eq_sum]
  rw [Finset.sum_eq_single v]
  · erw [torusHemisphereDegree_hemisphereClass, ite_eq_left rfl]
    norm_num
  · intro w _ hw
    erw [torusHemisphereDegree_hemisphereClass, ite_eq_right hw]
  · simp

/-- Checking the two explicit hemisphere discs in every factor determines
the entire integral product-equator Maslov homomorphism. -/
theorem equatorTorusRelativeHom_eq_maslov_of_hemispheres {n : ℕ}
    (f : (equatorTorusPair n).singularHomology Zₘ 2 ⟶ Zₘ)
    (h : ∀ v : Fin n × Bool, f (hemisphereClass v) = 2) :
    f = equatorTorusRelativeMaslov n := by
  apply equatorTorusRelativeHom_ext
  intro v
  exact (h v).trans (equatorTorusRelativeMaslov_hemisphereClass v).symm

end JainFirst
