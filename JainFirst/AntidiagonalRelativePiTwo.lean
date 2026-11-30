module

public import JainFirst.AntidiagonalRelative
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Relative
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# The second relative homotopy group of the antidiagonal

The antipodal graph and the ambient sphere product are simply connected.
The relative Hurewicz isomorphism therefore identifies their second relative
homotopy group with the relative homology computed by the diagonal degree.
-/

public noncomputable section

open CategoryTheory TauCeti

namespace JainFirst

local notation "intCoeffs" => ModuleCat.of ℤ ℤ

/-- The image of the antipodal embedding in the sphere product. -/
abbrev antidiagonalGraph : Set (TopCat.of (UnitSphere × UnitSphere)) :=
  Set.range antidiagonalPair.map

/-- The relative second homotopy group at a point of the antipodal graph, in additive notation. -/
abbrev AntidiagonalRelativePiTwo (b : antidiagonalGraph) :=
  Additive (RelHomotopyGroup (Fin 1) ⟨TopPair.ofSubset antidiagonalGraph, b⟩)

private theorem simplyConnectedSpace_unitSphere : SimplyConnectedSpace UnitSphere :=
  simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)

private theorem simplyConnectedSpace_antidiagonalGraph : SimplyConnectedSpace antidiagonalGraph := by
  let : SimplyConnectedSpace UnitSphere := simplyConnectedSpace_unitSphere
  let e : UnitSphere ≃ₜ antidiagonalGraph := antidiagonalPair.isEmbedding_map.toHomeomorph
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

private theorem subsingleton_homotopyGroup_lt_two {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (b : X) (k : ℕ) (hk : k < 2) :
    Subsingleton (HomotopyGroup (Fin k) X b) := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
  · exact HomotopyGroup.pi1EquivFundamentalGroup.subsingleton

/-- The relative Hurewicz isomorphism for the antidiagonal, with homology read in the
parametrized graph pair. -/
def antidiagonalRelativeHurewicz (b : antidiagonalGraph) :
    AntidiagonalRelativePiTwo b ≃+ ↥(antidiagonalPair.singularHomology intCoeffs 2) := by
  let : SimplyConnectedSpace UnitSphere := simplyConnectedSpace_unitSphere
  let : SimplyConnectedSpace antidiagonalGraph := simplyConnectedSpace_antidiagonalGraph
  exact (RelHomotopyGroup.hurewiczAddEquivOfSubsingletonHomotopyGroup (n := 0) b
      (subsingleton_homotopyGroup_lt_two b)
      (subsingleton_homotopyGroup_lt_two (b : UnitSphere × UnitSphere))).trans
    (TopPair.singularHomologyMapIso intCoeffs (TopPair.isoOfSubsetRange antidiagonalPair).symm
      2).toLinearEquiv.toAddEquiv

/-- The Hurewicz isomorphism sends a relative homotopy class to its integral Hurewicz image. -/
theorem antidiagonalRelativeHurewicz_apply (b : antidiagonalGraph)
    (a : AntidiagonalRelativePiTwo b) :
    antidiagonalRelativeHurewicz b a =
      TopPair.singularHomologyMap (TopPair.isoOfSubsetRange antidiagonalPair).inv intCoeffs 2
        ((RelHomotopyGroup.hurewicz intCoeffs 1 a.toMul).hom 1) := by
  unfold antidiagonalRelativeHurewicz
  dsimp only
  erw [AddEquiv.trans_apply, RelHomotopyGroup.hurewiczAddEquivOfSubsingletonHomotopyGroup_apply]
  rfl

/-- The diagonal degree identifies the relative second homotopy group with the integers. -/
def antidiagonalRelativePiTwoDegree (b : antidiagonalGraph) :
    AntidiagonalRelativePiTwo b ≃+ ℤ :=
  (antidiagonalRelativeHurewicz b).trans antidiagonalSecondHomologyIso.toLinearEquiv.toAddEquiv

/-- The relative homotopy generator of degree one. -/
def antidiagonalRelativePiTwoGenerator (b : antidiagonalGraph) : AntidiagonalRelativePiTwo b :=
  (antidiagonalRelativePiTwoDegree b).symm 1

/-- Each relative homotopy class is a unique integer multiple of the generator. -/
theorem existsUnique_zsmul_antidiagonalRelativePiTwoGenerator (b : antidiagonalGraph)
    (a : AntidiagonalRelativePiTwo b) :
    ∃! n : ℤ, n • antidiagonalRelativePiTwoGenerator b = a := by
  let e := antidiagonalRelativePiTwoDegree b
  have hγ : e (antidiagonalRelativePiTwoGenerator b) = 1 := e.apply_symm_apply 1
  refine ⟨e a, e.injective ?_, ?_⟩
  · simp [map_zsmul, hγ]
  · intro n hn
    have h := congrArg e hn
    change e (n • antidiagonalRelativePiTwoGenerator b) = e a at h
    rwa [map_zsmul, hγ, zsmul_eq_mul, mul_one] at h

/-- Either oriented factor sphere represents the relative Hurewicz image of the generator. -/
theorem antidiagonalRelativePiTwoGenerator_hurewicz (b : antidiagonalGraph)
    (p : UnitSphere) (j : Bool) :
    antidiagonalRelativeHurewicz b (antidiagonalRelativePiTwoGenerator b) =
      antidiagonalSphereFactorClass p j := by
  apply antidiagonalSecondHomologyIso.toLinearEquiv.injective
  change antidiagonalRelativePiTwoDegree b (antidiagonalRelativePiTwoGenerator b) =
    antidiagonalSecondHomologyIso.hom (antidiagonalSphereFactorClass p j)
  rw [antidiagonalRelativePiTwoGenerator, AddEquiv.apply_symm_apply,
    antidiagonalSecondHomologyIso_sphereFactor]

end JainFirst
