module

public import JainFirst.TrineTopologicalCore
public import JainFirst.DiagonalComplement
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.AlgebraicTopology.Singular.Contractible
import Mathlib.Tactic.FinCases

/-! Native sphere degrees through the actual factor-projection maps.
No Kunneth decomposition or rank computation is needed for these maps. -/
@[expose] public noncomputable section
open AlgebraicTopology CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti
open scoped BigOperators
namespace JainFirst

/-- Second singular homology with integer coefficients. -/
abbrev IntegralSecondHomology (X : Type) [TopologicalSpace X] :=
  ((singularChains ℤ).obj (TopCat.of X)).homology 2

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "S" => TopCat.of UnitSphere

/-- The integral homology isomorphism oriented by the standard Euclidean basis. -/
def sphereTwoHomologyIso :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Zₘ).obj S ≅ Zₘ :=
  ((reducedSingularHomologySuccIso Zₘ 1).app S).symm ≪≫
    reducedSingularHomologySphereIso Zₘ (EuclideanSpace.basisFun (Fin 3) ℝ)

/-- Coordinates on integral `H₂(S²)` with the standard orientation. -/
def orientedSphereH2 : IntegralSecondHomology UnitSphere ≃ₗ[ℤ] ℤ :=
  sphereTwoHomologyIso.toLinearEquiv

/-- The oriented coordinate is induced by the sphere homology isomorphism. -/
theorem orientedSphereH2_apply (a : IntegralSecondHomology UnitSphere) :
    orientedSphereH2 a = sphereTwoHomologyIso.hom a := by
  unfold orientedSphereH2
  rfl

/-- The positive sphere generator in the convention of the background classes. -/
def orientedSphereClass : IntegralSecondHomology UnitSphere :=
  orientedSphereH2.symm 1

/-- Project onto the specified sphere factor. -/
def trineSphereProjection (i : Fin 3) : C(TrineProduct, UnitSphere) :=
  ![ContinuousMap.fst, ContinuousMap.fst.comp ContinuousMap.snd,
    ContinuousMap.snd.comp ContinuousMap.snd] i

/-- The factor projections read the entries of the triple in order. -/
theorem trineSphereProjection_apply (i : Fin 3) (p : TrineProduct) :
    trineSphereProjection i p = ![p.1, p.2.1, p.2.2] i := by
  fin_cases i <;> rfl

/-- Include the specified sphere factor, fixing the others at the given point. -/
def trineSphereFactor (p : TrineProduct) (i : Fin 3) : C(UnitSphere, TrineProduct) :=
  ![(ContinuousMap.id UnitSphere).prodMk
      ((ContinuousMap.const _ p.2.1).prodMk (ContinuousMap.const _ p.2.2)),
    (ContinuousMap.const _ p.1).prodMk
      ((ContinuousMap.id UnitSphere).prodMk (ContinuousMap.const _ p.2.2)),
    (ContinuousMap.const _ p.1).prodMk
      ((ContinuousMap.const _ p.2.1).prodMk (ContinuousMap.id UnitSphere))] i

/-- Only the included sphere factor varies. -/
theorem trineSphereFactor_apply (p : TrineProduct) (i : Fin 3) (x : UnitSphere) :
    trineSphereFactor p i x = ![(x, p.2.1, p.2.2), (p.1, x, p.2.2), (p.1, p.2.1, x)] i := by
  fin_cases i <;> rfl

/-- The positive generator included through the chosen factor sphere. -/
def trineSphereFactorClass (p : TrineProduct) (i : Fin 3) :
    IntegralSecondHomology TrineProduct :=
  ContinuousMap.singularHomologyMap ℤ 2 (trineSphereFactor p i) orientedSphereClass


/-- The actual sphere projection degrees, with no freeness or basis hypothesis. -/
def trineProjectionDegrees : IntegralSecondHomology TrineProduct →ₗ[ℤ] (Fin 3 → ℤ) :=
  LinearMap.pi fun i => orientedSphereH2.toLinearMap.comp
    (ContinuousMap.singularHomologyMap ℤ 2 (trineSphereProjection i))

theorem trineProjectionDegrees_apply (a : IntegralSecondHomology TrineProduct) (i : Fin 3) :
    trineProjectionDegrees a i =
      orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 (trineSphereProjection i) a) := rfl

private theorem projection_factor_same (p : TrineProduct) (i : Fin 3) :
    (trineSphereProjection i).comp (trineSphereFactor p i) = ContinuousMap.id _ := by
  fin_cases i <;> rfl

private theorem projection_factor_other (p : TrineProduct) {i j : Fin 3} (h : i ≠ j) :
    (trineSphereProjection j).comp (trineSphereFactor p i) =
      ContinuousMap.const UnitSphere (trineSphereProjection j p) := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | rfl

private theorem sphere_homologyMap_const (p : UnitSphere)
    (a : IntegralSecondHomology UnitSphere) :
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

/-- Factor projections give the expected sphere values without computing ambient homology. -/
theorem trineProjectionDegrees_factorClass (p : TrineProduct) (i : Fin 3) :
    trineProjectionDegrees (trineSphereFactorClass p i) = Pi.single i 1 := by
  classical
  funext j
  change orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 (trineSphereProjection j)
    (ContinuousMap.singularHomologyMap ℤ 2 (trineSphereFactor p i) orientedSphereClass)) = _
  rw [← ContinuousMap.singularHomologyMap_comp]
  by_cases hij : i = j
  · subst j
    rw [projection_factor_same, ContinuousMap.singularHomologyMap_id]
    simp [orientedSphereClass]
  · rw [projection_factor_other p hij, sphere_homologyMap_const]
    simp [Ne.symm hij]

local notation "H₂" => Functor.obj (singularHomologyFunctor _ 2) Zₘ

/-- The antipodal map acts by minus the identity on integral second homology. -/
theorem homologyTwo_antipode :
    (H₂).map (TopCat.ofHom roundSphereAntipode) = -𝟙 _ := by
  have h := reducedSingularHomologyFunctor_map_sphere_neg Zₘ (E := Vec3) (n := 2)
    (by simp [Vec3])
  rw [show (2 : ℕ) = 1 + 1 from rfl, reducedSingularHomologyFunctor_succ] at h
  simpa only [roundSphereAntipode, show (-1 : ℤ) ^ 3 = -1 by decide, neg_one_zsmul] using h


end JainFirst
