module

public import JainFirst.Floer.GraphVertexDiscMarked
import all JainFirst.Floer.GraphVertexDiscMarked
import all JainFirst.Floer.V4.Cards.PotentialVertexModuli
import all JainFirst.PaperFaithful.Pearl2.RegularityEvaluation
import all JainFirst.NativeInterface.V2.DiscEndpoints
import all JainFirst.Floer.Disc

/-!
# Evaluation homeomorphisms on the original finite-graph disc quotient

For every graph vertex and diagonal trine class, literal boundary evaluation
is a homeomorphism from the original one-marked round disc quotient onto the
entire graph vertex brane. The inverse is the continuous physical marked
section constructed in `GraphVertexDiscMarked`; all representatives in the
same full integral class are exhausted by it.

The final finite-fibre equivalence covers every disc of Maslov value two for
the existing `vertexMaslov`, retaining its actual inclusion class. No native
Sobolev chart, physical Fredholm operator, or new determinant-Maslov
calibration is inferred from this topological construction.
-/

public noncomputable section

open CategoryTheory Function Manifold Metric Set TauCeti Topology
open JainFirst.NativeInterface.V2 JainFirst.PaperFaithful.Pearl2
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

omit [Fintype V] in
/-- In a specified full graph inclusion class, two original marked disc
orbits with the same boundary evaluation are the same conformal orbit. -/
theorem graphVertexClassEvaluation_injective (v : V) (i : Fin 3)
    (p₀ : G.vertexConstraint) :
    Function.Injective (DiscModuli.eval (J := potentialProductStructure (Dart E))
      (B := graphVertexDiscClass G φ v i p₀) (k := 1) 0) := by
  intro a b hab
  obtain ⟨a, rfl⟩ := Quotient.exists_rep a
  obtain ⟨b, rfl⟩ := Quotient.exists_rep b
  change a.map.val.eval (a.mark 0) = b.map.val.eval (b.mark 0) at hab
  let a' := graphVertexMarkedProjection G φ v i p₀ a
  let b' := graphVertexMarkedProjection G φ v i p₀ b
  have he : DiscModuli.eval 0 (Quotient.mk _ a') =
      DiscModuli.eval 0 (Quotient.mk _ b') := by
    change (vertexDiscProjection G φ v a.map.val).eval (a.mark 0) =
      (vertexDiscProjection G φ v b.map.val).eval (b.mark 0)
    rw [vertexDiscProjection_eval, vertexDiscProjection_eval, hab]
  have hq : (Quotient.mk _ a' : DiscModuli triangleProductStructure 1
      (trineDiagonalBasis i)) = Quotient.mk _ b' :=
    (triangleClassEvaluation_bijective i).1 he
  obtain ⟨f, hf, hm⟩ := Quotient.exact hq
  apply Quotient.sound
  refine ⟨f, fun z hz ↦ ?_, hm⟩
  have ha := graphVertexMarked_reconstruct G φ v i p₀ a
  have hb := reconstruct_disc G φ v (a.map.val.eval (a.mark 0)) b.map.val
    (b.mark 0) hab.symm (graphVertexMarked_inactive_constant G φ v i p₀ b)
  change a.map.val z = b.map.val (f.toFun z)
  rw [ha hz, hb (f.mapsTo_closed hz)]
  exact congrArg (TopPair.Hom.fst (G.vertexBraneFactor φ v (a.map.val.eval (a.mark 0))))
    (hf hz)

/-- Literal boundary evaluation identifies the entire actual one-marked
quotient in this full integral class with the original vertex brane. -/
def graphVertexClassEvaluationHomeomorph (v : V) (i : Fin 3)
    (p₀ : G.vertexConstraint) :
    DiscModuli (potentialProductStructure (Dart E)) 1
      (graphVertexDiscClass G φ v i p₀) ≃ₜ G.vertexConstraint where
  toFun := DiscModuli.eval 0
  invFun p := Quotient.mk _ (graphVertexClassMarkedSection G φ v i p₀ p)
  left_inv u := graphVertexClassEvaluation_injective G φ v i p₀
    (graphVertexClassMarkedSection_eval G φ v i p₀ (DiscModuli.eval 0 u))
  right_inv p := graphVertexClassMarkedSection_eval G φ v i p₀ p
  continuous_toFun := continuous_discModuli_eval (potentialProductStructure (Dart E))
    (graphVertexDiscClass G φ v i p₀) 0
  continuous_invFun := (continuous_quotient_mk'
    (s := MarkedDisc.reparametrization (potentialProductStructure (Dart E)) 1
      (graphVertexDiscClass G φ v i p₀))).comp
        (continuous_graphVertexClassMarkedSection G φ v i p₀)

@[simp] theorem graphVertexClassEvaluationHomeomorph_apply (v : V) (i : Fin 3)
    (p₀ : G.vertexConstraint)
    (u : DiscModuli (potentialProductStructure (Dart E)) 1
      (graphVertexDiscClass G φ v i p₀)) :
    graphVertexClassEvaluationHomeomorph G φ v i p₀ u = DiscModuli.eval 0 u := by
  simp only [graphVertexClassEvaluationHomeomorph, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]

/-- The inverse retains the same physical representative and source mark. -/
@[simp] theorem graphVertexClassEvaluationHomeomorph_symm_apply (v : V) (i : Fin 3)
    (p₀ p : G.vertexConstraint) :
    (graphVertexClassEvaluationHomeomorph G φ v i p₀).symm p =
      Quotient.mk _ (graphVertexClassMarkedSection G φ v i p₀ p) := by
  simp only [graphVertexClassEvaluationHomeomorph, Homeomorph.homeomorph_mk_coe_symm,
    Equiv.symm_mk, Equiv.coe_fn_mk]

/-- Every actual evaluation fibre in the specified class contains exactly
one original marked conformal orbit. -/
@[instance_reducible] def graphVertexClassFibreUnique (v : V) (i : Fin 3)
    (p₀ p : G.vertexConstraint) :
    Unique (DiscEvaluationFiber (potentialProductStructure (Dart E))
      (graphVertexDiscClass G φ v i p₀) p) where
  default := ⟨Quotient.mk _ (graphVertexClassMarkedSection G φ v i p₀ p),
    graphVertexClassMarkedSection_eval G φ v i p₀ p⟩
  uniq u := Subtype.ext (graphVertexClassEvaluation_injective G φ v i p₀
    (u.property.trans (graphVertexClassMarkedSection_eval G φ v i p₀ p).symm))

/-- The classwise count is an actual cardinality theorem, without any
supplied finiteness or analytic-regularity premise. -/
theorem graphVertexClassFibre_card (v : V) (i : Fin 3) (p₀ p : G.vertexConstraint) :
    Nat.card (DiscEvaluationFiber (potentialProductStructure (Dart E))
      (graphVertexDiscClass G φ v i p₀) p) = 1 := by
  let := graphVertexClassFibreUnique G φ v i p₀ p
  exact Nat.card_unique

/-- Every actual Maslov-two graph evaluation fibre is exhaustively
parametrized by an active vertex and one of the three diagonal classes. -/
def graphVertexMaslovTwoFibreEquiv (p : G.vertexConstraint) :
    MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (vertexMaslov G φ) p ≃ (V × Fin 3) :=
  (vertexProductEvaluationEquiv G φ p).symm.trans
    ((Equiv.sigmaCongrRight fun v ↦ triangleEvaluationFibreEquiv
      (vertexEvaluationPoint G φ p v)).trans (Equiv.sigmaEquivProd V (Fin 3)))

/-- The exhaustive finite parametrization retains the original full
insertion class, rather than only its numerical degree. -/
theorem graphVertexMaslovTwoFibreEquiv_class (p : G.vertexConstraint)
    (u : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (vertexMaslov G φ) p) :
    u.1.val = graphVertexDiscClass G φ
      (graphVertexMaslovTwoFibreEquiv G φ p u).1
      (graphVertexMaslovTwoFibreEquiv G φ p u).2 p := by
  let e := vertexProductEvaluationEquiv G φ p
  let a := e.symm u
  have hu : e a = u := e.apply_symm_apply u
  have hclass := vertexProductEvaluationEquiv_class G φ p a.1 a.2
  rw [hu] at hclass
  have ht := triangleEvaluationFibreEquiv_class (vertexEvaluationPoint G φ p a.1) a.2
  change a.2.1.val = trineDiagonalBasis
    (triangleEvaluationFibreEquiv (vertexEvaluationPoint G φ p a.1) a.2) at ht
  rw [ht] at hclass
  exact hclass

/-- The exact number of actual Maslov-two evaluation orbits is three per
graph vertex, including the empty graph case. -/
theorem graphVertexMaslovTwoFibre_card (p : G.vertexConstraint) :
    Nat.card (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (vertexMaslov G φ) p) = Fintype.card V * 3 := by
  rw [Nat.card_congr (graphVertexMaslovTwoFibreEquiv G φ p), Nat.card_eq_fintype_card]
  simp

end JainFirst.Floer.V4
