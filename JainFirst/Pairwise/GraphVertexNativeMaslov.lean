module

public import JainFirst.Pairwise.MixedStageVertexMaslovDegree
public import JainFirst.Pairwise.NativeGraphVertexActualArea
public import JainFirst.Pairwise.GraphVertexRoundDiscPotential
public import JainFirst.Pairwise.NativeTrinePeriods
import all JainFirst.Floer.V4.DiscPotentials
import all JainFirst.Pairwise.NativeGraphCoefficientTopology

/-!
# The actual determinant Maslov on the original graph vertex fibre

The original squared tangent determinant winding is identified with the
existing sum of the actual trine Maslov maps on every full integral relative
class. This attaches the already constructed round quotient to the genuine
native Maslov-two condition, retaining all original maps and classes.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4 NativeVertexArea NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

omit [Fintype V] [DecidableEq E] in
/-- The two previously defined vertex projections are the same map of
the original relative pairs, not just maps with equal degree vectors. -/
theorem graphVertexNative_pairProjection (v : V) :
    vertexPairProjection G φ v = Floer.V4.vertexProjection G φ v := by
  apply TopPair.hom_ext_of_fst
  rfl

omit [DecidableEq E] in
/-- The old actual trine product pairing reads twice the sum of the
original graph degrees on every full integral relative class. -/
theorem graphVertexMaslov_eq_two_sum_degrees (B : DiscClass G.vertexConstraint) :
    vertexMaslov G φ B = 2 * ∑ e, vertexDegrees G φ B e := by
  rw [vertexDegrees_total_eq_trine_sum]
  rw [Finset.mul_sum]
  change (∑ v, trineRelativeMaslov
    (TopPair.singularHomologyMap (Floer.V4.vertexProjection G φ v) Zₘ 2 B)) = _
  apply Finset.sum_congr rfl
  intro v _
  rw [graphVertexNative_pairProjection]
  exact maslov_eq_doubleDegree_sum _

/-- The genuine original squared tangent determinant winding is the
existing vertex Maslov function on the same integral relative class. -/
theorem graphVertexNativeMaslov_eq_vertexMaslov (B : DiscClass G.vertexConstraint) :
    mixedStageDiscMaslov G φ none B = vertexMaslov G φ B := by
  rw [mixedStageDiscMaslov_none_eq_two_sum_vertexDegrees,
    graphVertexMaslov_eq_two_sum_degrees]

/-- Equality of the actual functions allows unchanged existing Floer
evaluation-fibre and potential consumers to use the native determinant. -/
theorem graphVertexNativeMaslov_function_eq :
    (fun B : DiscClass G.vertexConstraint ↦ mixedStageDiscMaslov G φ none B) =
      vertexMaslov G φ :=
  funext (graphVertexNativeMaslov_eq_vertexMaslov G φ)

/-- The native Maslov two condition is exactly total original degree one. -/
theorem graphVertexNativeMaslov_two_iff (B : DiscClass G.vertexConstraint) :
    mixedStageDiscMaslov G φ none B = 2 ↔ ∑ e, vertexDegrees G φ B e = 1 := by
  rw [mixedStageDiscMaslov_none_eq_two_sum_vertexDegrees]
  omega

/-- Every full original vertex class has even native determinant Maslov. -/
theorem graphVertexNativeMaslov_even (B : DiscClass G.vertexConstraint) :
    Even (mixedStageDiscMaslov G φ none B) := by
  rw [mixedStageDiscMaslov_none_eq_two_sum_vertexDegrees]
  exact even_two_mul _

/-- Every actual inserted diagonal class has native determinant Maslov two. -/
theorem graphVertexNativeMaslov_diagonal (v : V) (i : Fin 3)
    (p : G.vertexConstraint) :
    mixedStageDiscMaslov G φ none (graphVertexDiscClass G φ v i p) = 2 := by
  rw [graphVertexNativeMaslov_eq_vertexMaslov]
  exact graphVertexDiscClass_maslov G φ v i p

/-- Change only the proved Maslov predicate. The full integral class and
the original marked conformal orbit are retained literally. -/
def graphVertexNativeFibreToExisting (p : G.vertexConstraint) :
    MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ none) p ≃
    MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (vertexMaslov G φ) p where
  toFun u := ⟨⟨u.1.val, (graphVertexNativeMaslov_eq_vertexMaslov G φ u.1.val).symm.trans
    u.1.property⟩, u.2⟩
  invFun u := ⟨⟨u.1.val, (graphVertexNativeMaslov_eq_vertexMaslov G φ u.1.val).trans
    u.1.property⟩, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The entire original native Maslov-two fibre consists of precisely
one marked conformal orbit for each vertex and each diagonal trine class. -/
def graphVertexNativeMaslovTwoFibreEquiv (p : G.vertexConstraint) :
    MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ none) p ≃ V × Fin 3 :=
  (graphVertexNativeFibreToExisting G φ p).trans
    (graphVertexMaslovTwoFibreEquiv G φ p)

/-- The exhaustive native parametrization reads back the same full
insertion class at the original evaluation point. -/
theorem graphVertexNativeMaslovTwoFibreEquiv_class (p : G.vertexConstraint)
    (u : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ none) p) :
    u.1.val = graphVertexDiscClass G φ
      (graphVertexNativeMaslovTwoFibreEquiv G φ p u).1
      (graphVertexNativeMaslovTwoFibreEquiv G φ p u).2 p :=
  graphVertexMaslovTwoFibreEquiv_class G φ p (graphVertexNativeFibreToExisting G φ p u)

/-- Finiteness of the original native fibre is constructed from its
complete class-preserving geometric parametrization. -/
instance graphVertexNativeMaslovTwoFibre_finite (p : G.vertexConstraint) :
    Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ none) p) :=
  Finite.of_equiv (V × Fin 3) (graphVertexNativeMaslovTwoFibreEquiv G φ p).symm

/-- Exactly three actual native Maslov-two marked orbits pass through
each point per graph vertex, including the empty graph. -/
theorem graphVertexNativeMaslovTwoFibre_card (p : G.vertexConstraint) :
    Nat.card (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ none) p) = Fintype.card V * 3 := by
  rw [Nat.card_congr (graphVertexNativeMaslovTwoFibreEquiv G φ p), Nat.card_eq_fintype_card]
  simp

end JainFirst.Pairwise.GraphCoefficients
