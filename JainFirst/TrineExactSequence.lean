module

public import JainFirst.ProjectiveTrine
public import JainFirst.TrineRelativeDisc
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# The exact sequence of the trine pair

The vanishing of `H₂(L; ℤ)` and `H₁(X; ℤ)` gives the short exact portion of
the homology sequence connecting the sphere product, its relative homology,
and the integral first homology of the trine.
-/

public section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits TauCeti

namespace JainFirst

local notation "intCoeffs" => ModuleCat.of ℤ ℤ

/-- The product of the three round spheres has zero integral first homology. -/
theorem isZero_homologyOne_trineProduct :
    IsZero ((TopCat.toSSet.obj trinePair.fst).homology intCoeffs 1) := by
  let : SimplyConnectedSpace UnitSphere := simplyConnectedSpace_sphere_euclideanSpace (n := 2)
    (by decide)
  have : SimplyConnectedSpace TrineProduct := by
    change SimplyConnectedSpace (UnitSphere × UnitSphere × UnitSphere)
    infer_instance
  let x : TrineProduct := roundTrineDisc 0
  have : Subsingleton (Group.Abelianization (FundamentalGroup TrineProduct x)) :=
    (Group.Abelianization.surjective_of _).subsingleton
  change IsZero (((singularChains ℤ).obj (TopCat.of TrineProduct)).homology 1)
  have := (HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of TrineProduct) x).surjective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- The integral homology sequence of the trine pair is short exact in degrees two and one. -/
theorem shortExact_trinePair :
    (ShortComplex.mk _ _ (trinePair.singularHomologyπ_comp_singularHomologyδ intCoeffs 2 1
      (by decide))).ShortExact := by
  apply ShortComplex.ShortExact.mk'
    (trinePair.singularHomology_exact_relative intCoeffs 2 1 (by decide))
  · have hz := isZero_singularHomologyTwoInt_of_realProjectiveThree
      trineHomeomorphRealProjectiveThree
    exact (trinePair.singularHomology_exact_space intCoeffs 2).mono_g (hz.eq_of_src _ _)
  · exact (trinePair.singularHomology_exact_subspace intCoeffs 2 1 (by decide)).epi_f
      (isZero_homologyOne_trineProduct.eq_of_tgt _ _)

end JainFirst
