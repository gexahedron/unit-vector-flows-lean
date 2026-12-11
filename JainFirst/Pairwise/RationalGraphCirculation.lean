module

public import JainFirst.Pairwise.GenericGraphCirculation
public import JainFirst.PolynomialCirculation

/-!
# A graph circulation in the one-variable rational function field

Use the existing graph-theoretic binary circulation chosen for each edge.
Reindex these actual vectors by `Fin (Fintype.card E)` and apply the existing
polynomial encoding. Distinct monomial degrees retain the coefficient one
at the chosen edge. The encoding is additive, so the original divergence
equations pass to the single field `RatFunc (ZMod 2)`.

No automorphism of this graph coefficient field is constructed or needed.
The universal local vertex calculation must be specialized separately.
-/

@[expose] public noncomputable section

open scoped BigOperators Classical Polynomial

namespace JainFirst.Pairwise.RationalCirculation

variable {V E : Type} [Fintype E] (G : Graph V E) (hb : G.Bridgeless)

/-- The original selected binary vectors in a finite ordinal edge order. -/
def indexedBinary (j e : Fin (Fintype.card E)) : ZMod 2 :=
  GenericCirculation.binaryCirculation G hb
    ((Fintype.equivFin E).symm j) ((Fintype.equivFin E).symm e)

@[simp] theorem indexedBinary_self (j : Fin (Fintype.card E)) :
    indexedBinary G hb j j = 1 :=
  GenericCirculation.binaryCirculation_self G hb _

/-- The actual nonzero edge coefficients in one fixed characteristic-two
rational function field. -/
def circulation (e : E) : (RatFunc (ZMod 2))ˣ :=
  Units.mk0
    (PolynomialCirculation.rationalEncoded (indexedBinary G hb) (Fintype.equivFin E e))
    (PolynomialCirculation.rationalEncoded_ne_zero _ _ (by simp))

private def polynomialEncoding : (E → ZMod 2) →+ (ZMod 2)[X] where
  toFun q := ∑ j : Fin (Fintype.card E),
    Polynomial.monomial (j : ℕ) (q ((Fintype.equivFin E).symm j))
  map_zero' := by simp
  map_add' q r := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]

@[simp] theorem circulation_val (e : E) :
    (circulation G hb e : RatFunc (ZMod 2)) =
      algebraMap (ZMod 2)[X] (RatFunc (ZMod 2))
        (∑ j : Fin (Fintype.card E), Polynomial.monomial (j : ℕ)
          (GenericCirculation.binaryCirculation G hb ((Fintype.equivFin E).symm j) e)) := by
  simp [circulation, PolynomialCirculation.rationalEncoded,
    PolynomialCirculation.encoded, indexedBinary]

private theorem divergence_map {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (F : A →+ B) (f : E → A) (v : V) :
    G.divergence (fun e ↦ F (f e)) v = F (G.divergence f v) := by
  simp only [Graph.divergence, map_sub, map_sum, apply_ite, map_zero]

/-- Additivity transfers the literal divergence equations of the original
binary graph circulations to the encoded nonzero coefficients. -/
theorem circulation_conserved (v : V) :
    G.divergence (fun e ↦ (circulation G hb e : RatFunc (ZMod 2))) v = 0 := by
  simp only [circulation_val]
  change G.divergence (fun e ↦
    ((algebraMap (ZMod 2)[X] (RatFunc (ZMod 2))).toAddMonoidHom.comp polynomialEncoding)
      (GenericCirculation.binaryCoefficient G hb e)) v = 0
  rw [divergence_map, GenericCirculation.binaryCoefficient_conserved, map_zero]

/-- At any labelled cubic vertex, the same actual edge coefficients form
a nonzero zero-sum triple in the fixed field. -/
theorem circulation_vertex (v : V) (φ : Fin 3 ≃ G.Incident v) :
    ∑ i, (circulation G hb (φ i).val.1 : RatFunc (ZMod 2)) = 0 := by
  let := Fintype.ofFinite (G.Incident v)
  rw [φ.sum_comp (fun d ↦ (circulation G hb d.val.1 : RatFunc (ZMod 2)))]
  simpa only [Graph.divergence_eq_sum_incident, CharTwo.neg_eq, ite_self] using
    circulation_conserved G hb v

end JainFirst.Pairwise.RationalCirculation
