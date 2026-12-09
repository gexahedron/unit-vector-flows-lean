module

public import JainFirst.TiltedTorusLocal
public import JainFirst.Antidiagonal
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Products of the explicit intersections

Regrouping the dart factors turns the edge constraints into independent antidiagonals and
the vertex constraints into independent trines. The equivalences below count the actual
subtypes of the graph constraints, including empty products.
-/

@[expose] public noncomputable section

open Metric WithLp
open scoped BigOperators

namespace JainFirst.TiltedTorus

/-- A product of subsets, without a choice of enumeration of its finite index type. -/
def productSet {ι : Type*} {X : ι → Type*} (S : ∀ i, Set (X i)) : Set (∀ i, X i) :=
  {p | ∀ i, p i ∈ S i}

/-- An intersection of product subsets is the product of the local intersections. -/
def productIntersectionEquiv {ι : Type*} {X : ι → Type*} (S T : ∀ i, Set (X i)) :
    (productSet S ∩ productSet T : Set (∀ i, X i)) ≃ ∀ i, (S i ∩ T i : Set (X i)) where
  toFun p i := ⟨p.val i, p.property.1 i, p.property.2 i⟩
  invFun p := ⟨fun i ↦ (p i).val, (fun i ↦ (p i).property.1), fun i ↦ (p i).property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Multiplication of exact local intersection counts. -/
theorem card_product_inter {ι : Type*} [Fintype ι] {X : ι → Type*}
    (S T : ∀ i, Set (X i)) (n : ℕ) (h : ∀ i, Nat.card (S i ∩ T i : Set (X i)) = n) :
    Nat.card (productSet S ∩ productSet T : Set (∀ i, X i)) = n ^ Fintype.card ι := by
  rw [Nat.card_congr (productIntersectionEquiv S T), Nat.card_pi]
  simp [h]

/-- The four-point vertex calculation multiplies over any finite set of vertices. -/
theorem card_vertex_product {V : Type*} [Fintype V] (t : V → ℝ)
    (ht0 : ∀ v, t v ≠ 0) (ht : ∀ v, t v ^ 2 < 3) :
    Nat.card (productSet (fun v ↦ vertexTorus (t v)) ∩
      productSet (fun _ : V ↦ trine) : Set (V → Fin 3 → UnitSphere)) =
      4 ^ Fintype.card V :=
  card_product_inter _ _ 4 fun v ↦ card_vertex_inter (ht0 v) (ht v)

/-- The circle equation is invariant under the antipodal map. -/
theorem neg_mem_circle_iff (t : ℝ) (p : UnitSphere) : -p ∈ circle t ↔ p ∈ circle t := by
  change -(p : Vec3) 2 = t * -(p : Vec3) 0 ↔ (p : Vec3) 2 = t * (p : Vec3) 0
  rw [mul_neg, neg_inj]

/-- The product of two pencil circles on a single edge. -/
def edgeTorus (s t : ℝ) : Set (UnitSphere × UnitSphere) :=
  {p | p.1 ∈ circle s ∧ p.2 ∈ circle t}

/-- The local edge brane in the round sphere coordinates. -/
def antidiagonal : Set (UnitSphere × UnitSphere) := {p | p.2 = -p.1}

/-- Projection to the first sphere identifies the edge intersection with two circles. -/
def edgeIntersectionEquiv (s t : ℝ) :
    (edgeTorus s t ∩ antidiagonal : Set (UnitSphere × UnitSphere)) ≃
      (circle s ∩ circle t : Set UnitSphere) where
  toFun p := ⟨p.val.1, p.property.1.1,
    (neg_mem_circle_iff t p.val.1).mp (by
      rw [← p.property.2]
      exact p.property.1.2)⟩
  invFun p := ⟨(p.val, -p.val), ⟨p.property.1, (neg_mem_circle_iff _ _).mpr p.property.2⟩, rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.property.2.symm)
  right_inv _ := rfl

/-- Two different slopes give exactly two intersections with the antidiagonal. -/
theorem card_edge_inter {s t : ℝ} (hst : s ≠ t) :
    Nat.card (edgeTorus s t ∩ antidiagonal : Set (UnitSphere × UnitSphere)) = 2 :=
  (Nat.card_congr (edgeIntersectionEquiv s t)).trans (card_circle_inter hst)

/-- The edge calculation multiplies over any finite set of edges. -/
theorem card_edge_product {E : Type*} [Fintype E] (s t : E → ℝ)
    (hst : ∀ e, s e ≠ t e) :
    Nat.card (productSet (fun e ↦ edgeTorus (s e) (t e)) ∩
      productSet (fun _ : E ↦ antidiagonal) : Set (E → UnitSphere × UnitSphere)) =
      2 ^ Fintype.card E :=
  card_product_inter _ _ 2 fun e ↦ card_edge_inter (hst e)

/-- A torus specified by one great-circle slope on each dart. -/
def dartTorus {E : Type*} (s : Dart E → ℝ) : Set (Dart E → UnitSphere) :=
  {p | ∀ d, p d ∈ circle (s d)}

/-- Regrouping the actual edge intersection gives independent local intersections. -/
def graphEdgeIntersectionEquiv {E : Type*} (s : Dart E → ℝ) :
    (dartTorus s ∩ Graph.edgeConstraint E : Set (Dart E → UnitSphere)) ≃
      ∀ e, (edgeTorus (s (e, false)) (s (e, true)) ∩ antidiagonal :
        Set (UnitSphere × UnitSphere)) where
  toFun p e := ⟨(p.val (e, false), p.val (e, true)),
    ⟨p.property.1 _, p.property.1 _⟩, Subtype.ext (p.property.2 e)⟩
  invFun p := ⟨fun d ↦ if d.2 then (p d.1).val.2 else (p d.1).val.1,
    (by
      rintro ⟨e, b⟩
      cases b
      · exact (p e).property.1.1
      · exact (p e).property.1.2),
    fun e ↦ congrArg Subtype.val (p e).property.2⟩
  left_inv p := Subtype.ext (by funext d; rcases d with ⟨e, b⟩; cases b <;> rfl)
  right_inv _ := rfl

/-- The actual graph edge constraint has exactly `2^|E|` points on a dart torus whenever
the two slopes at each edge are distinct. -/
theorem card_graph_edge_inter {E : Type*} [Fintype E] (s : Dart E → ℝ)
    (hst : ∀ e, s (e, false) ≠ s (e, true)) :
    Nat.card (dartTorus s ∩ Graph.edgeConstraint E : Set (Dart E → UnitSphere)) =
      2 ^ Fintype.card E := by
  rw [Nat.card_congr (graphEdgeIntersectionEquiv s), Nat.card_pi]
  simp only [card_edge_inter (hst _), Finset.prod_const, Finset.card_univ]

end JainFirst.TiltedTorus
