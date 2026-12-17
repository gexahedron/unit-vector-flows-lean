module

public import JainFirst.Pairwise.GenericCirculation

/-!
# One generic circulation with every required vertex symmetry

Choose, for each edge, a binary circulation that is one on that edge. Their
independent linear combination is nowhere zero. At each cubic vertex the
three resulting linear forms sum to zero, and the coefficient-field
transvection fixes the first and exchanges the second and third values.
-/

@[expose] public noncomputable section

open scoped BigOperators Classical
open MvPolynomial

namespace JainFirst.Pairwise.GenericCirculation

variable {V E : Type} [Fintype E] (G : Graph V E) (hb : G.Bridgeless)

/-- One binary circulation for each edge, fixed before the analytic data. -/
def binaryCirculation (j : E) : E → ZMod 2 :=
  (G.exists_circulation_at_edge (K := ZMod 2) hb j).choose

@[simp] theorem binaryCirculation_self (j : E) : binaryCirculation G hb j j = 1 :=
  (G.exists_circulation_at_edge (K := ZMod 2) hb j).choose_spec.1

theorem binaryCirculation_conserved (j : E) (v : V) :
    G.divergence (binaryCirculation G hb j) v = 0 :=
  (G.exists_circulation_at_edge (K := ZMod 2) hb j).choose_spec.2 v

/-- The coefficients of the generic value on one edge. -/
def binaryCoefficient (e : E) : E → ZMod 2 := fun j ↦ binaryCirculation G hb j e

theorem binaryCoefficient_ne_zero (e : E) : binaryCoefficient G hb e ≠ 0 := by
  intro h
  have he := congrFun h e
  simp [binaryCoefficient] at he

/-- The generic edge value before passage to the fraction field. -/
def polynomialCirculation (e : E) : Poly E := linearForm (binaryCoefficient G hb e)

theorem polynomialCirculation_ne_zero (e : E) : polynomialCirculation G hb e ≠ 0 := by
  intro h
  apply binaryCoefficient_ne_zero G hb e
  apply linearForm_injective
  simpa [polynomialCirculation] using h

/-- The single chosen nowhere-zero circulation in the graph's coefficient field. -/
def circulation (e : E) : (Coeff E)ˣ :=
  Units.mk0 (algebraMap (Poly E) (Coeff E) (polynomialCirculation G hb e)) (by
    intro h
    apply polynomialCirculation_ne_zero G hb e
    exact IsFractionRing.injective (Poly E) (Coeff E) (h.trans (map_zero _).symm))

@[simp] theorem circulation_val (e : E) :
    (circulation G hb e : Coeff E) =
      algebraMap (Poly E) (Coeff E) (linearForm (binaryCoefficient G hb e)) := rfl

private def linearFormAddHom : (E → ZMod 2) →+ Poly E where
  toFun := linearForm
  map_zero' := linearForm_zero
  map_add' := linearForm_add

private theorem divergence_map {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (F : A →+ B) (f : E → A) (v : V) :
    G.divergence (fun e ↦ F (f e)) v = F (G.divergence f v) := by
  simp only [Graph.divergence, map_sub, map_sum, apply_ite, map_zero]

theorem binaryCoefficient_conserved (v : V) :
    G.divergence (binaryCoefficient G hb) v = 0 := by
  funext j
  simpa [Graph.divergence, ite_apply, binaryCoefficient] using
    binaryCirculation_conserved G hb j v

theorem polynomialCirculation_conserved (v : V) :
    G.divergence (polynomialCirculation G hb) v = 0 := by
  change G.divergence (fun e ↦ linearFormAddHom (binaryCoefficient G hb e)) v = 0
  rw [divergence_map, binaryCoefficient_conserved, map_zero]

theorem circulation_conserved (v : V) :
    G.divergence (fun e ↦ (circulation G hb e : Coeff E)) v = 0 := by
  change G.divergence (fun e ↦ (algebraMap (Poly E) (Coeff E)).toAddMonoidHom
    (polynomialCirculation G hb e)) v = 0
  rw [divergence_map, polynomialCirculation_conserved, map_zero]

/-- The generic values satisfy the literal conservation equation at any cubic vertex. -/
theorem circulation_vertex (v : V) (φ : Fin 3 ≃ G.Incident v) :
    ∑ i, (circulation G hb (φ i).val.1 : Coeff E) = 0 := by
  let := Fintype.ofFinite (G.Incident v)
  rw [φ.sum_comp (fun d ↦ (circulation G hb d.val.1 : Coeff E))]
  simpa only [Graph.divergence_eq_sum_incident, CharTwo.neg_eq, ite_self] using
    circulation_conserved G hb v

theorem binaryCoefficient_vertex (v : V) (φ : Fin 3 ≃ G.Incident v) :
    binaryCoefficient G hb (φ 0).val.1 + binaryCoefficient G hb (φ 1).val.1 =
      binaryCoefficient G hb (φ 2).val.1 := by
  funext j
  let := Fintype.ofFinite (G.Incident v)
  have hv : ∑ i : Fin 3, binaryCirculation G hb j (φ i).val.1 = 0 := by
    rw [φ.sum_comp (fun d ↦ binaryCirculation G hb j d.val.1)]
    simpa only [Graph.divergence_eq_sum_incident, CharTwo.neg_eq, ite_self] using
      binaryCirculation_conserved G hb j v
  simp only [Fin.sum_univ_three] at hv
  change binaryCirculation G hb j (φ 0).val.1 + binaryCirculation G hb j (φ 1).val.1 =
    binaryCirculation G hb j (φ 2).val.1
  simpa only [CharTwo.neg_eq] using (add_eq_zero_iff_eq_neg.mp hv)

/-- Every vertex has its required involution of the same actual coefficient field.
No assertion is made that it fixes weights at other vertices. -/
theorem exists_vertex_involution (v : V) (φ : Fin 3 ≃ G.Incident v) :
    ∃ σ : Coeff E ≃+* Coeff E, Function.Involutive σ ∧
      σ (circulation G hb (φ 0).val.1 : Coeff E) = circulation G hb (φ 0).val.1 ∧
      σ (circulation G hb (φ 1).val.1 : Coeff E) = circulation G hb (φ 2).val.1 ∧
      σ (circulation G hb (φ 2).val.1 : Coeff E) = circulation G hb (φ 1).val.1 := by
  simpa only [circulation_val] using exists_field_swap
    (binaryCoefficient_ne_zero G hb (φ 1).val.1)
    (binaryCoefficient_ne_zero G hb (φ 2).val.1) (binaryCoefficient_vertex G hb v φ)

end JainFirst.Pairwise.GenericCirculation
