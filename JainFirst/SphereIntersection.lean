module

public import JainFirst.Graph
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# The product-of-spheres encoding

An edge contributes one unit vector at each end, with opposite signs. The vertex constraints
are exactly Kirchhoff conservation. At a cubic vertex each constraint is a trine.
-/

@[expose] public noncomputable section

open scoped BigOperators
open scoped RealInnerProductSpace

namespace JainFirst

/-- The sphere of unit vectors in Euclidean three-space. -/
abbrev UnitSphere := Metric.sphere (0 : Vec3) 1

/-- An ordered trine is a triple of unit vectors whose sum is zero. -/
def trine : Set (Fin 3 → UnitSphere) :=
  {u | ∑ i, (u i : Vec3) = 0}

/-- Two members of a trine have inner product `-1/2` because their sum is the
negative of the third unit vector. -/
theorem inner_eq_of_unit_add_add_eq_zero {x y z : Vec3}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (h : x + y + z = 0) :
    ⟪x, y⟫ = -(1 / 2) := by
  have hxy : x + y = -z := eq_neg_of_add_eq_zero_left h
  have hs := norm_add_sq_real x y
  conv at hs => lhs; rw [hxy, norm_neg, hz]
  rw [hx, hy] at hs
  linarith

namespace Graph

variable {V E : Type*} (G : Graph V E) [Fintype E]

/-- The vertex constraints in the product of half-edge spheres. -/
def vertexConstraint : Set (Dart E → UnitSphere) :=
  {u | ∀ v : V, letI := Fintype.ofFinite (G.Incident v)
       ∑ d : G.Incident v, (u d.val : Vec3) = 0}

/-- The product of the edge antidiagonals in the product of half-edge spheres. -/
def edgeConstraint (E : Type*) : Set (Dart E → UnitSphere) :=
  {u | ∀ e : E, (u (e, true) : Vec3) = -(u (e, false) : Vec3)}

/-- The sphere constraints have a common point exactly when the graph has a unit-vector flow. -/
theorem sphereIntersection_iff :
    (G.vertexConstraint ∩ edgeConstraint E).Nonempty ↔ ∃ x, G.IsUnitFlow x := by
  constructor
  · rintro ⟨u, hv, he⟩
    let x : E → Vec3 := fun e => u (e, false)
    refine ⟨x, fun e => mem_sphere_zero_iff_norm.mp (u (e, false)).property, ?_⟩
    intro v
    let := Fintype.ofFinite (G.Incident v)
    rw [G.divergence_eq_sum_incident x v]
    convert hv v using 1
    apply Finset.sum_congr rfl
    intro d _
    rcases d with ⟨⟨e, b⟩, _⟩
    cases b
    · rfl
    · exact (he e).symm
  · rintro ⟨x, hnorm, hdiv⟩
    let u : Dart E → UnitSphere := fun d =>
      ⟨if d.2 then -x d.1 else x d.1, mem_sphere_zero_iff_norm.mpr (by
        cases d.2 <;> simp [hnorm])⟩
    refine ⟨u, ?_, fun _ => rfl⟩
    intro v
    let := Fintype.ofFinite (G.Incident v)
    exact (G.divergence_eq_sum_incident x v).symm.trans (hdiv v)

/-- At a cubic vertex the conservation constraint is the sum of the three dart values. -/
theorem sum_incident_eq_of_cubic (h : G.Cubic) (v : V) (u : Dart E → Vec3) :
    ∃ φ : Fin 3 ≃ G.Incident v,
      (letI := Fintype.ofFinite (G.Incident v)
       ∑ d : G.Incident v, u d.val) = u (φ 0).val + u (φ 1).val + u (φ 2).val := by
  let := Fintype.ofFinite (G.Incident v)
  have hc : Fintype.card (G.Incident v) = 3 := Nat.card_eq_fintype_card.symm.trans (h v)
  let φ : Fin 3 ≃ G.Incident v := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨φ, ?_⟩
  rw [← φ.sum_comp]
  exact Fin.sum_univ_three _

/-- An enumeration of the three darts at each cubic vertex identifies the vertex
constraints with one ordered trine per vertex. -/
theorem mem_vertexConstraint_iff_trine (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (u : Dart E → UnitSphere) :
    u ∈ G.vertexConstraint ↔ ∀ v, (fun i => u (φ v i).val) ∈ trine := by
  unfold vertexConstraint trine
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun v => ?_
  let := Fintype.ofFinite (G.Incident v)
  rw [(φ v).sum_comp fun d => (u d.val : Vec3)]

end Graph
end JainFirst
