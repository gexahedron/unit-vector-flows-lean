module

public import JainFirst.TrineSphereDegrees
public import JainFirst.TrineLagrangian
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
public import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.AlgebraicTopology.Singular.Contractible
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases

/-!
# Integral homology of the three ambient spheres

The three factor inclusions give the standard integral basis in degree two.
Künneth computes the free rank, and factor projections give coordinate
functionals that send the inclusion classes to the three unit vectors.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti
open scoped BigOperators

namespace JainFirst

local notation "Zₘ" => ModuleCat.of ℤ ℤ

private abbrev homologyInt (n : ℕ) (X : TopCat.{0}) : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj Zₘ).obj X

local notation "S" => TopCat.of UnitSphere

private def sphereComparison (n : ℕ) : homologyInt n S ≅ homologyInt n (TopCat.sphere 2) :=
  ((singularHomologyFunctor _ n).obj Zₘ).mapIso
    (TopCat.isoOfHomeo (sphereHomeomorphTopCatSphere (n := 2)
      (show Module.finrank ℝ Vec3 = 2 + 1 by simp)))

private instance sphereHomologyFree (n : ℕ) : Module.Free ℤ (homologyInt n S) :=
  .of_equiv (sphereComparison n).toLinearEquiv.symm

private instance sphereHomologyFinite (n : ℕ) : Module.Finite ℤ (homologyInt n S) :=
  .equiv (sphereComparison n).toLinearEquiv.symm

private theorem sphereHomologyRank (n : ℕ) :
    Module.finrank ℤ (homologyInt n S) = (if n = 2 then 1 else 0) + if n = 0 then 1 else 0 := by
  simpa using ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ Zₘ
    (E := Vec3) (d := 2) (by simp) n

private def unitCoefficientsIso (n : ℕ) (X : TopCat.{0}) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (Zₘ ⊗ Zₘ)).obj X ≅ homologyInt n X :=
  ((singularHomologyFunctor _ n).mapIso (λ_ (𝟙_ (ModuleCat.{0} ℤ)))).app X

private theorem productHomologyFree (X Y : TopCat.{0})
    [∀ n, Module.Free ℤ (homologyInt n X)] [∀ n, Module.Free ℤ (homologyInt n Y)]
    (n : ℕ) : Module.Free ℤ (homologyInt n (X ⊗ Y)) := by
  let := TopCat.free_singularHomology_tensor X Y Zₘ Zₘ n
  exact .of_equiv (unitCoefficientsIso n (X ⊗ Y)).toLinearEquiv

private theorem productHomologyFinite (X Y : TopCat.{0})
    [∀ n, Module.Free ℤ (homologyInt n X)] [∀ n, Module.Free ℤ (homologyInt n Y)]
    [∀ n, Module.Finite ℤ (homologyInt n X)] [∀ n, Module.Finite ℤ (homologyInt n Y)]
    (n : ℕ) : Module.Finite ℤ (homologyInt n (X ⊗ Y)) := by
  let := TopCat.finite_singularHomology_tensor X Y Zₘ Zₘ n
  exact .equiv (unitCoefficientsIso n (X ⊗ Y)).toLinearEquiv

private theorem productHomologyRank (X Y : TopCat.{0})
    [∀ n, Module.Free ℤ (homologyInt n X)] [∀ n, Module.Free ℤ (homologyInt n Y)]
    [∀ n, Module.Finite ℤ (homologyInt n X)] [∀ n, Module.Finite ℤ (homologyInt n Y)]
    (n : ℕ) : Module.finrank ℤ (homologyInt n (X ⊗ Y)) =
      ∑ i ∈ Finset.antidiagonal n,
        Module.finrank ℤ (homologyInt i.1 X) * Module.finrank ℤ (homologyInt i.2 Y) :=
  (unitCoefficientsIso n (X ⊗ Y)).toLinearEquiv.finrank_eq.symm.trans
    (TopCat.finrank_singularHomology_tensor X Y Zₘ Zₘ n)

private instance pairHomologyFree (n : ℕ) : Module.Free ℤ (homologyInt n (S ⊗ S)) :=
  productHomologyFree S S n

private instance pairHomologyFinite (n : ℕ) : Module.Finite ℤ (homologyInt n (S ⊗ S)) :=
  productHomologyFinite S S n

private theorem antidiagonalOne : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide

private theorem antidiagonalTwo :
    Finset.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide

private theorem pairHomologyRankZero : Module.finrank ℤ (homologyInt 0 (S ⊗ S)) = 1 := by
  rw [productHomologyRank]
  simp [sphereHomologyRank]

private theorem pairHomologyRankOne : Module.finrank ℤ (homologyInt 1 (S ⊗ S)) = 0 := by
  rw [productHomologyRank, antidiagonalOne]
  simp [sphereHomologyRank]

private theorem pairHomologyRankTwo : Module.finrank ℤ (homologyInt 2 (S ⊗ S)) = 2 := by
  rw [productHomologyRank, antidiagonalTwo]
  simp [sphereHomologyRank]

private instance trineSecondHomologyFree : Module.Free ℤ (IntegralSecondHomology TrineProduct) :=
  productHomologyFree S (S ⊗ S) 2

private instance trineSecondHomologyFinite : Module.Finite ℤ (IntegralSecondHomology TrineProduct) :=
  productHomologyFinite S (S ⊗ S) 2

/-- The second integral homology of the three ambient spheres has rank three. -/
theorem trineSecondHomology_finrank : Module.finrank ℤ (IntegralSecondHomology TrineProduct) = 3 := by
  change Module.finrank ℤ (homologyInt 2 (S ⊗ (S ⊗ S))) = 3
  rw [productHomologyRank, antidiagonalTwo]
  simp [sphereHomologyRank, pairHomologyRankZero, pairHomologyRankOne, pairHomologyRankTwo]

private theorem projection_comp_factor_same (p : TrineProduct) (i : Fin 3) :
    (trineSphereProjection i).comp (trineSphereFactor p i) = ContinuousMap.id _ := by
  fin_cases i <;> rfl

private theorem projection_comp_factor_other (p : TrineProduct) {i j : Fin 3} (h : i ≠ j) :
    (trineSphereProjection j).comp (trineSphereFactor p i) =
      ContinuousMap.const UnitSphere (trineSphereProjection j p) := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | rfl

private theorem homologyMap_const (p : UnitSphere) (a : IntegralSecondHomology UnitSphere) :
    ContinuousMap.singularHomologyMap ℤ 2 (ContinuousMap.const UnitSphere p) a = 0 := by
  let f := ContinuousMap.const UnitSphere (PUnit.unit : PUnit.{1})
  let g := ContinuousMap.const (PUnit.{1}) p
  have hg : g.comp f = ContinuousMap.const UnitSphere p := rfl
  have hs : Subsingleton (IntegralSecondHomology PUnit.{1}) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (isZero_singularHomologyFunctor_of_contractibleSpace Zₘ (TopCat.of PUnit.{1}) (by decide))
  rw [← hg, ContinuousMap.singularHomologyMap_comp]
  exact (congrArg (ContinuousMap.singularHomologyMap ℤ 2 g)
    (Subsingleton.elim _ 0)).trans (map_zero _)

private def trineSecondCoordinates : IntegralSecondHomology TrineProduct →ₗ[ℤ] (Fin 3 → ℤ) :=
  LinearMap.pi fun i => orientedSphereH2.toLinearMap.comp
    (ContinuousMap.singularHomologyMap ℤ 2 (trineSphereProjection i))

private theorem trineSecondCoordinates_factorClass (p : TrineProduct) (i : Fin 3) :
    trineSecondCoordinates (trineSphereFactorClass p i) = Pi.single i 1 := by
  classical
  funext j
  change orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 (trineSphereProjection j)
    (ContinuousMap.singularHomologyMap ℤ 2 (trineSphereFactor p i) orientedSphereClass)) = _
  rw [← ContinuousMap.singularHomologyMap_comp]
  by_cases hij : i = j
  · subst j
    rw [projection_comp_factor_same, ContinuousMap.singularHomologyMap_id]
    simp [orientedSphereClass]
  · rw [projection_comp_factor_other p hij, homologyMap_const]
    simp [Ne.symm hij]

private theorem trineSecondCoordinates_surjective (p : TrineProduct) :
    Function.Surjective trineSecondCoordinates := by
  intro a
  refine ⟨∑ i, a i • trineSphereFactorClass p i, ?_⟩
  calc
    _ = ∑ i, a i • Pi.single i 1 := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact (map_zsmul trineSecondCoordinates (a i) (trineSphereFactorClass p i)).trans
        (congrArg (a i • ·) (trineSecondCoordinates_factorClass p i))
    _ = a := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]

/-- The factor projections identify integral ambient `H₂` with `ℤ³`. -/
def trineSecondHomologyCoordinates (p : TrineProduct) :
    IntegralSecondHomology TrineProduct ≃ₗ[ℤ] (Fin 3 → ℤ) := by
  have hsurj := trineSecondCoordinates_surjective p
  let e := LinearEquiv.ofFinrankEq (R := ℤ) (IntegralSecondHomology TrineProduct) (Fin 3 → ℤ)
    (by simp [trineSecondHomology_finrank])
  have hEnd : Function.Surjective (trineSecondCoordinates.comp e.symm.toLinearMap) :=
    hsurj.comp e.symm.surjective
  have hinj := Module.End.injective_of_surjective ℤ (Fin 3 → ℤ) hEnd
  refine LinearEquiv.ofBijective trineSecondCoordinates ⟨?_, hsurj⟩
  intro x y hxy
  apply e.injective
  apply hinj
  simpa using hxy

/-- An ambient coordinate is the homology of the corresponding factor projection. -/
theorem trineSecondHomologyCoordinates_apply (p : TrineProduct)
    (a : IntegralSecondHomology TrineProduct) (i : Fin 3) :
    trineSecondHomologyCoordinates p a i =
      orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 (trineSphereProjection i) a) := by
  unfold trineSecondHomologyCoordinates trineSecondCoordinates
  rfl

/-- Each factor class has the corresponding unit coordinate. -/
theorem trineSecondHomologyCoordinates_factorClass (p : TrineProduct) (i : Fin 3) :
    trineSecondHomologyCoordinates p (trineSphereFactorClass p i) = Pi.single i 1 :=
  trineSecondCoordinates_factorClass p i

/-- The ambient integral basis formed by the three positive factor classes. -/
def trineSecondHomologyBasis (p : TrineProduct) :
    Module.Basis (Fin 3) ℤ (IntegralSecondHomology TrineProduct) :=
  (Pi.basisFun ℤ (Fin 3)).map (trineSecondHomologyCoordinates p).symm

/-- The specified basis vector is the positively oriented generator of that factor. -/
theorem trineSecondHomologyBasis_apply (p : TrineProduct) (i : Fin 3) :
    trineSecondHomologyBasis p i = trineSphereFactorClass p i := by
  apply (trineSecondHomologyCoordinates p).injective
  rw [trineSecondHomologyCoordinates_factorClass]
  simp [trineSecondHomologyBasis, Pi.basisFun_apply]

end JainFirst
