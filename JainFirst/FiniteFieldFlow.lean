module

public import JainFirst.Graph
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Logic.Relation
import Mathlib.Tactic.Abel

/-!
# Characteristic-two flows and sphere weights

A bridgeless graph has a circulation taking value one at any prescribed edge.
Over a field with more elements than edges, we combine these circulations while avoiding
the finitely many coefficients that can make an edge zero. In characteristic two,
the inverses of the resulting flow values give the sphere weights from the paper.

The path-circulation argument follows `CDCLean.FlowCount` from OpenAI's cdc-lean.
-/

open scoped BigOperators

public section

namespace JainFirst.Graph

variable {V E : Type*} (G : Graph V E)

/-- Undirected adjacency witnessed by an edge other than `e`. -/
private def adjAvoiding (e : E) (u v : V) : Prop :=
  ∃ f : E, f ≠ e ∧
    ((G.tail f = u ∧ G.head f = v) ∨ (G.tail f = v ∧ G.head f = u))

private theorem reachable_tail_head (hb : G.Bridgeless) (e : E) :
    Relation.ReflTransGen (G.adjAvoiding e) (G.tail e) (G.head e) := by
  classical
  by_contra hunreachable
  let cut (v : V) := decide (Relation.ReflTransGen (G.adjAvoiding e) (G.tail e) v)
  have htail : Relation.ReflTransGen (G.adjAvoiding e) (G.tail e) (G.tail e) := .refl
  have hcross : cut (G.tail e) ≠ cut (G.head e) := by
    simp [cut, htail, hunreachable]
  obtain ⟨f, hfe, hcross⟩ := hb cut e hcross
  apply hcross
  dsimp only [cut]
  rw [decide_eq_decide]
  exact ⟨fun h ↦ h.tail ⟨f, hfe, Or.inl ⟨rfl, rfl⟩⟩,
    fun h ↦ h.tail ⟨f, hfe, Or.inr ⟨rfl, rfl⟩⟩⟩

variable [Fintype E]

private theorem divergence_add {A : Type*} [AddCommGroup A] (f g : E → A) (v : V) :
    G.divergence (f + g) v = G.divergence f v + G.divergence g v := by
  classical
  have hsum (endpoint : E → V) :
      (∑ e, if endpoint e = v then (f + g) e else 0) =
        (∑ e, if endpoint e = v then f e else 0) +
          ∑ e, if endpoint e = v then g e else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : endpoint e = v <;> simp [h]
  simp only [divergence, hsum]
  abel

private theorem divergence_neg {A : Type*} [AddCommGroup A] (f : E → A) (v : V) :
    G.divergence (-f) v = -G.divergence f v := by
  classical
  have hsum (endpoint : E → V) :
      (∑ e, if endpoint e = v then (-f) e else 0) =
        -(∑ e, if endpoint e = v then f e else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : endpoint e = v <;> simp [h]
  simp only [divergence, hsum]
  abel

private theorem divergence_mul {K : Type*} [Field K] (c : K) (f : E → K) (v : V) :
    G.divergence (fun e ↦ c * f e) v = c * G.divergence f v := by
  classical
  have hsum (endpoint : E → V) :
      (∑ e, if endpoint e = v then c * f e else 0) =
        c * ∑ e, if endpoint e = v then f e else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : endpoint e = v <;> simp [h]
  simp only [divergence, hsum, mul_sub]

private noncomputable def edgeUnit {K : Type*} [Zero K] [One K] (e : E) : E → K := by
  classical
  exact Pi.single e 1

private noncomputable def vertexUnit {K : Type*} [Zero K] [One K] (u v : V) : K := by
  classical
  exact if u = v then 1 else 0

private theorem divergence_edgeUnit {K : Type*} [Ring K] (e : E) (v : V) :
    G.divergence (edgeUnit (K := K) e) v =
      vertexUnit (G.tail e) v - vertexUnit (G.head e) v := by
  classical
  have hsum (endpoint : E → V) :
      (∑ f, if endpoint f = v then edgeUnit (K := K) e f else 0) =
        vertexUnit (endpoint e) v := by
    rw [Fintype.sum_eq_single e]
    · simp [edgeUnit, vertexUnit]
    · intro f hfe
      simp [edgeUnit, hfe]
  simp only [divergence, hsum]

private theorem exists_chain_of_reachable {K : Type*} [Ring K] {e : E} {u v : V}
    (h : Relation.ReflTransGen (G.adjAvoiding e) u v) :
    ∃ f : E → K, f e = 0 ∧ ∀ w,
      G.divergence f w = vertexUnit u w - vertexUnit v w := by
  classical
  induction h with
  | refl =>
      exact ⟨0, rfl, fun w ↦ by simp [divergence]⟩
  | tail _ hstep ih =>
      obtain ⟨f, hfe, hdiv⟩ := ih
      obtain ⟨k, hke, hforward | hbackward⟩ := hstep
      · refine ⟨f + edgeUnit k, by simp [hfe, edgeUnit, hke.symm], fun w ↦ ?_⟩
        rw [G.divergence_add, hdiv, G.divergence_edgeUnit, hforward.1, hforward.2]
        abel
      · refine ⟨f + (-edgeUnit k), by simp [hfe, edgeUnit, hke.symm], fun w ↦ ?_⟩
        rw [G.divergence_add, hdiv, G.divergence_neg, G.divergence_edgeUnit,
          hbackward.1, hbackward.2]
        abel

/-- Every edge of a bridgeless graph admits a circulation with value one at that edge. -/
theorem exists_circulation_at_edge {K : Type*} [Ring K] (hb : G.Bridgeless) (e : E) :
    ∃ f : E → K, f e = 1 ∧ ∀ v, G.divergence f v = 0 := by
  classical
  obtain ⟨f, hfe, hf⟩ := G.exists_chain_of_reachable (K := K) (G.reachable_tail_head hb e)
  refine ⟨edgeUnit e + (-f), by simp [edgeUnit, hfe], fun v ↦ ?_⟩
  rw [G.divergence_add, G.divergence_neg, G.divergence_edgeUnit, hf, add_neg_cancel]

/-- A bridgeless graph has a nowhere-zero circulation over any field larger than its edge set. -/
theorem exists_nowhereZero_flow_of_card_lt (K : Type*) [Field K] [Fintype K]
    (hb : G.Bridgeless) (hcard : Fintype.card E < Fintype.card K) :
    ∃ f : E → K, (∀ e, f e ≠ 0) ∧ ∀ v, G.divergence f v = 0 := by
  classical
  suffices h : ∀ s : Finset E, ∃ f : E → K,
      (∀ e ∈ s, f e ≠ 0) ∧ ∀ v, G.divergence f v = 0 by
    obtain ⟨f, hf, hdiv⟩ := h Finset.univ
    exact ⟨f, fun e ↦ hf e (Finset.mem_univ e), hdiv⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨0, by simp, fun v ↦ by simp [divergence]⟩
  | insert e s _ ih =>
      obtain ⟨f, hf, hfdiv⟩ := ih
      obtain ⟨g, hg, hgdiv⟩ := G.exists_circulation_at_edge (K := K) hb e
      let forbidden (k : E) := -f k / g k
      let bad := Finset.univ.image forbidden
      have hbad : bad.card < Fintype.card K := Finset.card_image_le.trans_lt hcard
      obtain ⟨c, hc⟩ : ∃ c, c ∉ bad := by
        by_contra! h
        rw [Finset.eq_univ_of_forall h, Finset.card_univ] at hbad
        exact (lt_irrefl _ hbad)
      refine ⟨f + (fun k ↦ c * g k), ?_, fun v ↦ ?_⟩
      · intro k hk
        change f k + c * g k ≠ 0
        by_cases hzero : g k = 0
        · have hks : k ∈ s := by
            rcases Finset.mem_insert.mp hk with heq | hks
            · subst k
              exact (one_ne_zero (hg.symm.trans hzero)).elim
            · exact hks
          simpa [hzero] using hf k hks
        · intro h
          have hc_eq : c = forbidden k :=
            (eq_div_iff hzero).mpr (eq_neg_of_add_eq_zero_right h)
          exact hc (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hc_eq.symm⟩)
      · rw [G.divergence_add, G.divergence_mul, hfdiv, hgdiv, mul_zero, add_zero]

private theorem divergence_map {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (f : E → K) (v : V) :
    G.divergence (φ ∘ f) v = φ (G.divergence f v) := by
  classical
  have hsum (endpoint : E → V) :
      (∑ e, if endpoint e = v then φ (f e) else 0) =
        φ (∑ e, if endpoint e = v then f e else 0) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : endpoint e = v <;> simp [h]
  simp only [divergence, Function.comp_apply, hsum, map_sub]

/-- The graph input over the algebraic closure of the binary field. The constructed flow is
the image of a flow over a finite extension of the binary field. -/
theorem exists_nowhereZero_binary_flow (hb : G.Bridgeless) :
    ∃ f : E → AlgebraicClosure (ZMod 2), (∀ e, f e ≠ 0) ∧ ∀ v, G.divergence f v = 0 := by
  classical
  let n := Fintype.card E + 1
  let K := GaloisField 2 n
  let : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card E < Fintype.card K := by
    calc
      Fintype.card E < 2 ^ n := (Nat.lt_succ_self _).trans n.lt_two_pow_self
      _ = Nat.card K := (GaloisField.card 2 n (by simp [n])).symm
      _ = Fintype.card K := Nat.card_eq_fintype_card
  obtain ⟨f, hf, hdiv⟩ := G.exists_nowhereZero_flow_of_card_lt K hb hcard
  let φ : K →+* AlgebraicClosure (ZMod 2) :=
    (IsAlgClosed.lift : K →ₐ[ZMod 2] AlgebraicClosure (ZMod 2)).toRingHom
  refine ⟨φ ∘ f, fun e he ↦ hf e (φ.injective (he.trans (map_zero φ).symm)), fun v ↦ ?_⟩
  rw [G.divergence_map, hdiv, map_zero]

/-- The values on the two darts of each edge agree, and the inverses of the values at each
vertex sum to zero. In the cubic case these are the algebraic weight conditions in the paper. -/
theorem exists_compatible_sphereWeights (hb : G.Bridgeless) :
    ∃ q : Dart E → (AlgebraicClosure (ZMod 2))ˣ, (∀ e, q (e, false) = q (e, true)) ∧
      ∀ (v : V) [Fintype (G.Incident v)],
        ∑ d : G.Incident v, (↑(q d.val) : AlgebraicClosure (ZMod 2))⁻¹ = 0 := by
  obtain ⟨f, hf, hdiv⟩ := G.exists_nowhereZero_binary_flow hb
  let q (d : Dart E) : (AlgebraicClosure (ZMod 2))ˣ :=
    Units.mk0 (f d.1)⁻¹ (inv_ne_zero (hf d.1))
  refine ⟨q, fun _ ↦ rfl, fun v _ ↦ ?_⟩
  have hv := hdiv v
  rw [G.divergence_eq_sum_incident] at hv
  simpa only [q, Units.val_mk0, inv_inv, CharTwo.neg_eq, ite_self] using hv

end JainFirst.Graph
