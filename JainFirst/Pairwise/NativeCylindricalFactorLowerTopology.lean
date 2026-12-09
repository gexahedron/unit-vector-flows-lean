module

public import JainFirst.Pairwise.NativeVertexDoubleLift

/-!
# Actual relative double lifts for the moved cylindrical lower factor

The original lower factor has the literal carrier given by the product of
trine levels, even after the prescribed Hamiltonian flow and selected-edge
regrouping. Its full first integral homology is killed by two. Exactness then
gives an ambient lift of twice every original full relative class.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalFactor

open Floer Floer.V4 GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- Every embedded product of the original trine levels retains its actual
exponent-two first integral homology under the range homeomorphism. -/
theorem embeddedTrineProduct_homologyOne_two_nsmul_zero
    {V X : Type} [TopologicalSpace X] {i : (V → TrineLevel) → X}
    (hi : Topology.IsEmbedding i)
    (q : ↥((TopCat.toSSet.obj (TopCat.of (range i))).homology Zₘ 1)) :
    (2 : ℕ) • q = 0 := by
  let e := (hi.toHomeomorph.toHomotopyEquiv.singularHomologyIso Zₘ 1).toLinearEquiv
  obtain ⟨a, rfl⟩ := e.surjective q
  erw [← map_nsmul, nativeTrineProduct_homologyOne_two_nsmul_zero, map_zero]

/-- The lift exists in the full original integral homology group, with no
chosen coordinate basis or numerical area/degree/Maslov assumption. -/
theorem embeddedTrineProduct_relative_double_lifts
    {V X : Type} [TopologicalSpace X] {i : (V → TrineLevel) → X}
    (hi : Topology.IsEmbedding i)
    (b : ↥((TopPair.ofSubset (X := TopCat.of X) (range i)).singularHomology Zₘ 2)) :
    ∃ a : ↥((TopCat.toSSet.obj (TopCat.of X)).homology Zₘ 2),
      (TopPair.ofSubset (X := TopCat.of X) (range i)).singularHomologyπ Zₘ 2 a = (2 : ℕ) • b := by
  let P := TopPair.ofSubset (X := TopCat.of X) (range i)
  let C : ShortComplex (ModuleCat ℤ) := ShortComplex.mk _ _
    (P.singularHomologyπ_comp_singularHomologyδ Zₘ 2 1 (by decide))
  exact CanonicalDoubleWeights.double_lift_exists_of_exact
    (P.singularHomologyπ Zₘ 2).hom.toAddMonoidHom
    (P.singularHomologyδ Zₘ 2 1).hom.toAddMonoidHom
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact C).mp
      (P.singularHomology_exact_relative Zₘ 2 1 (by decide)))
    (embeddedTrineProduct_homologyOne_two_nsmul_zero hi) b

end JainFirst.Pairwise.NativeCylindricalFactor
