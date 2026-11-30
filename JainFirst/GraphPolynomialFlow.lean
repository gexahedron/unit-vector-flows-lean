module

public import JainFirst.FiniteFieldFlow
public import JainFirst.PolynomialCirculation
import all JainFirst.PolynomialCirculation

/-! # One rational-function coefficient field for all finite graphs (§5) -/

@[expose] public noncomputable section
open scoped Polynomial
namespace JainFirst.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (G : Graph V E)

omit [Fintype V] in
private theorem divergence_hom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (x : E → A) (v : V) :
    G.divergence (fun e => f (x e)) v = f (G.divergence x v) := by
  classical
  simp [divergence, map_sub, map_sum, apply_ite f]

omit [Fintype V] in
/-- The coefficient at the degree indexed by e is one. Additivity of
divergence carries every binary circulation relation to the polynomial sum. -/
theorem exists_rational_weightFlow (hb : G.Bridgeless) :
    ∃ f : E → (RatFunc (ZMod 2))ˣ, ∀ v, G.divergence (fun e => (f e : RatFunc (ZMod 2))) v = 0 := by
  classical
  let t := Fintype.equivFin E
  choose c diag div using G.exists_circulation_at_edge (K := ZMod 2) hb
  let a (j e : Fin (Fintype.card E)) := c (t.symm j) (t.symm e)
  let p (e : E) := PolynomialCirculation.encoded a (t e)
  have hn (e : E) : p e ≠ 0 := PolynomialCirculation.encoded_ne_zero a _ (by simp [a, diag])
  let φ := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2))
  refine ⟨fun e => Units.mk0 (φ (p e)) (RatFunc.algebraMap_ne_zero (hn e)), fun v => ?_⟩
  change G.divergence (fun e => φ (p e)) v = 0
  refine (G.divergence_hom φ.toAddMonoidHom p v).trans ?_
  suffices G.divergence p v = 0 by simp [this]
  change G.divergence (fun e => ∑ j : Fin (Fintype.card E),
    Polynomial.monomial (j : ℕ) (a j (t e))) v = 0
  simp only [a, Equiv.symm_apply_apply]
  let J := Fin (Fintype.card E)
  let B := (ZMod 2)[X]
  have sumdiv (g : J → E → B) :
      G.divergence (fun e => ∑ j, g j e) v = ∑ j, G.divergence (g j) v := by
    have iteSum (P : Prop) [Decidable P] (f : J → B) :
        (if P then ∑ j, f j else 0) = ∑ j, if P then f j else 0 := by by_cases P <;> simp [*]
    simp only [divergence, iteSum, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun e j => if G.tail e = v then g j e else 0),
      Finset.sum_comm (f := fun e j => if G.head e = v then g j e else 0)]
  refine (sumdiv (fun (j : Fin (Fintype.card E)) e => Polynomial.monomial (j : ℕ) (c (t.symm j) e))).trans ?_
  apply Finset.sum_eq_zero
  intro j _
  exact (G.divergence_hom (Polynomial.monomial (j : ℕ)).toAddMonoidHom (c (t.symm j)) v).trans (by simp [div])

end JainFirst.Graph
