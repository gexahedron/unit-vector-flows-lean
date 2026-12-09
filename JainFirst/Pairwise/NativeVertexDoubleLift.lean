module

public import JainFirst.Pairwise.NativeGraphDegrees
public import JainFirst.Pairwise.CanonicalDoubleWeights
public import JainFirst.TrineProjectiveHomology
public import JainFirst.Floer.V4.Cards.Generators2Branes
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Basic
public import Mathlib.Data.Int.Order.Units
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Twice every actual full-vertex relative class lifts to the ambient

SOURCE-ONLY, UNCOMPILED. This draft uses the existing actual vertex embedding
and its literal support range, with canonical imports only. It proves topology
only: no numerical Maslov, Chern, degree, physical energy or index comparison is
assumed or proved.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti

namespace JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- Actual native trine loops have exponent two through their existing
homeomorphism to RP³ and the computed fundamental group of RP³. -/
theorem nativeTrine_fundamentalGroup_mul_self (x : TrineLevel)
    (g : FundamentalGroup TrineLevel x) : g * g = 1 := by
  let e := (trineTopologicalHomeomorphRealProjectiveThree.toHomotopyEquiv.fundamentalGroupMulEquiv x).trans
    (RealProjectiveSpace.fundamentalGroupMulEquivAt 3 (by decide)
      (trineTopologicalHomeomorphRealProjectiveThree x))
  apply e.injective
  rw [map_mul, map_one]
  exact Int.units_mul_self (e g)

/-- The actual product fundamental group has exponent two coordinatewise. -/
theorem nativeTrineProduct_fundamentalGroup_mul_self {V : Type}
    (x : V → TrineLevel) (g : FundamentalGroup (V → TrineLevel) x) :
    g * g = 1 := by
  let e := FundamentalGroup.piMulEquiv x
  apply e.injective
  rw [map_mul, map_one]
  funext v
  exact nativeTrine_fundamentalGroup_mul_self (x v) (e g v)

/-- Hurewicz abelianization transfers the actual exponent-two result to
first integral homology, including an empty product of trines. -/
theorem nativeTrineProduct_homologyOne_two_nsmul_zero {V : Type}
    (q : ↥(((TopCat.toSSet.obj (TopCat.of (V → TrineLevel))).homology Zₘ 1))) :
    (2 : ℕ) • q = 0 := by
  let : PathConnectedSpace TrineLevel := NativeTorusWeights.nativeTrine_pathConnected
  let x : V → TrineLevel := fun _ ↦ trineTopologicalHomeomorphSO3.symm 1
  let e := HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of (V → TrineLevel)) x
  change (2 : ℕ) • (q : ↥(((singularChains ℤ).obj (TopCat.of (V → TrineLevel))).homology 1)) = 0
  obtain ⟨b, rfl⟩ := e.surjective q
  obtain ⟨g, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of b
  erw [← map_nsmul]
  have h : (2 : ℕ) • Additive.ofMul (Group.Abelianization.of g) = 0 := by
    rw [two_nsmul]
    change Additive.ofMul (Group.Abelianization.of g * Group.Abelianization.of g) = 0
    rw [← map_mul, nativeTrineProduct_fundamentalGroup_mul_self x g, map_one]
    rfl
  erw [h, map_zero]

variable {V E : Type} [Fintype V] [Fintype E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

include φ in
/-- The actual full vertex support has exponent-two first integral homology. -/
theorem nativeVertex_homologyOne_two_nsmul_zero
    (q : ↥((TopCat.toSSet.obj (TopCat.of G.vertexConstraint)).homology Zₘ 1)) :
    (2 : ℕ) • q = 0 := by
  let eHomeo : (V → TrineLevel) ≃ₜ G.vertexConstraint :=
    (Floer.V4.isEmbedding_vertexBraneParam G φ).toHomeomorph.trans
      (Homeomorph.setCongr (Floer.V4.range_vertexBraneParam G φ))
  let e := (eHomeo.toHomotopyEquiv.singularHomologyIso Zₘ 1).toLinearEquiv
  obtain ⟨a, rfl⟩ := e.surjective q
  erw [← map_nsmul, nativeTrineProduct_homologyOne_two_nsmul_zero, map_zero]

include φ in
/-- Exactness gives an actual ambient lift of twice every original full-vertex
relative class. No selected basis or Maslov/degree equality is supplied. -/
theorem nativeVertex_relative_double_lifts
    (a : ↥((vertexPair G).singularHomology Zₘ 2)) :
    ∃ b : ↥((TopCat.toSSet.obj (TopCat.of (Ambient E))).homology Zₘ 2),
      (vertexPair G).singularHomologyπ Zₘ 2 b = (2 : ℕ) • a := by
  let C : ShortComplex (ModuleCat ℤ) := ShortComplex.mk _ _
    ((vertexPair G).singularHomologyπ_comp_singularHomologyδ Zₘ 2 1 (by decide))
  exact CanonicalDoubleWeights.double_lift_exists_of_exact
    ((vertexPair G).singularHomologyπ Zₘ 2).hom.toAddMonoidHom
    ((vertexPair G).singularHomologyδ Zₘ 2 1).hom.toAddMonoidHom
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact C).mp
      ((vertexPair G).singularHomology_exact_relative Zₘ 2 1 (by decide)))
    (nativeVertex_homologyOne_two_nsmul_zero G φ) a

end JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
