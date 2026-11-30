module

public import JainFirst.TiltedTorusProducts
import Mathlib.Combinatorics.Hall.Basic

/-!
# Choosing compatible tilts on graph darts

Hall's theorem chooses a distinguished dart at each vertex so that no edge is distinguished
twice. Distinct positive tilt magnitudes at the vertices then separate the two slopes at
every edge, while the three slopes at a vertex remain `0, t, -t`.
-/

@[expose] public noncomputable section

open Function
open scoped BigOperators

namespace JainFirst.TiltedTorus

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- Regrouping darts by their incident vertices. -/
def vertexRegroup {X : Type*} (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    (Dart E → X) ≃ (V → Fin 3 → X) where
  toFun p v i := p (φ v i).val
  invFun p d := p (G.vertex d) ((φ (G.vertex d)).symm ⟨d, rfl⟩)
  left_inv p := by
    funext d
    exact congrArg (fun x : G.Incident (G.vertex d) ↦ p x.val)
      ((φ (G.vertex d)).apply_symm_apply ⟨d, rfl⟩)
  right_inv p := by
    funext v i
    have h := (φ v i).property
    dsimp only
    generalize hd : (φ v i).val = d at *
    subst v
    congr 1
    apply (φ (G.vertex d)).injective
    exact ((φ (G.vertex d)).apply_symm_apply ⟨d, rfl⟩).trans (Subtype.ext hd.symm)

/-- A graph torus defined by the local vertex tilt models. -/
def graphVertexTorus (φ : ∀ v, Fin 3 ≃ G.Incident v) (t : V → ℝ) :
    Set (Dart E → UnitSphere) :=
  {p | ∀ v, (fun i ↦ p (φ v i).val) ∈ vertexTorus (t v)}

/-- The actual vertex-constraint intersection is the product of the local intersections. -/
def graphVertexIntersectionEquiv (φ : ∀ v, Fin 3 ≃ G.Incident v) (t : V → ℝ) :
    (graphVertexTorus G φ t ∩ G.vertexConstraint : Set (Dart E → UnitSphere)) ≃
      (productSet (fun v ↦ vertexTorus (t v)) ∩ productSet (fun _ : V ↦ trine) :
        Set (V → Fin 3 → UnitSphere)) :=
  (vertexRegroup G φ).subtypeEquiv (fun p ↦ by
    change (∀ v, (fun i ↦ p (φ v i).val) ∈ vertexTorus (t v)) ∧
      p ∈ G.vertexConstraint ↔ _
    rw [G.mem_vertexConstraint_iff_trine φ]
    rfl)

/-- The actual graph vertex constraint has exactly `4^|V|` intersections with this torus. -/
theorem card_graph_vertex_inter (φ : ∀ v, Fin 3 ≃ G.Incident v) (t : V → ℝ)
    (ht0 : ∀ v, t v ≠ 0) (ht : ∀ v, t v ^ 2 < 3) :
    Nat.card (graphVertexTorus G φ t ∩ G.vertexConstraint : Set (Dart E → UnitSphere)) =
      4 ^ Fintype.card V :=
  (Nat.card_congr (graphVertexIntersectionEquiv G φ t)).trans
    (card_vertex_product t ht0 ht)

omit [Fintype V] in
/-- Three darts at every vertex allow an injective choice of incident edges. -/
theorem exists_distinguished_darts (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    ∃ d : ∀ v, G.Incident v, Injective (fun v ↦ (d v).val.1) := by
  classical
  let r (v : V) (e : E) : Prop := ∃ b : Bool, G.vertex (e, b) = v
  have hHall : ∀ A : Finset V, A.card ≤ (Finset.univ.filter fun e ↦ ∃ v ∈ A, r v e).card := by
    intro A
    let B := Finset.univ.filter fun e ↦ ∃ v ∈ A, r v e
    let f : (A × Fin 3) → (B × Bool) := fun vi ↦
      (⟨(φ vi.1.val vi.2).val.1, by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, vi.1.val, vi.1.property,
          (φ vi.1.val vi.2).val.2, (φ vi.1.val vi.2).property⟩⟩,
        (φ vi.1.val vi.2).val.2)
    have hf : Injective f := by
      intro vi wj h
      have hd : (φ vi.1.val vi.2).val = (φ wj.1.val wj.2).val :=
        Prod.ext (congrArg (fun x : B × Bool ↦ x.1.val) h) (congrArg (fun x : B × Bool ↦ x.2) h)
      have hv : vi.1.val = wj.1.val :=
        (φ vi.1.val vi.2).property.symm.trans
          ((congrArg G.vertex hd).trans (φ wj.1.val wj.2).property)
      have hv' : vi.1 = wj.1 := Subtype.ext hv
      rcases vi with ⟨v, i⟩
      rcases wj with ⟨w, j⟩
      dsimp only at hv'
      subst w
      exact Prod.ext rfl ((φ v.val).injective (Subtype.ext hd))
    have hc := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_bool] at hc
    dsimp only [B] at hc
    omega
  obtain ⟨f, hf, hfr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hHall
  choose b hb using hfr
  exact ⟨fun v ↦ ⟨(f v, b v), hb v⟩, hf⟩

omit [Fintype V] in
/-- Enumerate each vertex's darts with a different distinguished edge in position zero. -/
theorem exists_numbering_separating_zero (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    ∃ ψ : ∀ v, Fin 3 ≃ G.Incident v, Injective (fun v ↦ (ψ v 0).val.1) := by
  classical
  obtain ⟨d, hd⟩ := exists_distinguished_darts G φ
  let ψ (v : V) := (Equiv.swap 0 ((φ v).symm (d v))).trans (φ v)
  have hψ (v : V) : ψ v 0 = d v := by simp [ψ]
  exact ⟨ψ, by simpa only [hψ] using hd⟩

/-- The three slopes of the explicit local vertex model. -/
def vertexSlope (t : ℝ) : Fin 3 → ℝ := ![0, t, -t]

/-- Assign the three local slopes to their actual graph darts. -/
def graphSlope (φ : ∀ v, Fin 3 ≃ G.Incident v) (t : V → ℝ) : Dart E → ℝ :=
  (vertexRegroup G φ).symm (fun v ↦ vertexSlope (t v))

omit [Fintype V] [Fintype E] in
/-- The assigned graph slopes recover the local model under the vertex numbering. -/
theorem graphSlope_numbered (φ : ∀ v, Fin 3 ≃ G.Incident v) (t : V → ℝ)
    (v : V) (i : Fin 3) : graphSlope G φ t (φ v i).val = vertexSlope (t v) i :=
  congrFun (congrFun ((vertexRegroup G φ).apply_symm_apply (fun v ↦ vertexSlope (t v))) v) i

omit [Fintype V] [Fintype E] in
/-- The graph's local vertex model is a product of actual dart great circles. -/
theorem graphVertexTorus_eq_dartTorus (φ : ∀ v, Fin 3 ≃ G.Incident v) (t : V → ℝ) :
    graphVertexTorus G φ t = dartTorus (graphSlope G φ t) := by
  ext p
  constructor
  · intro hp d
    let v := G.vertex d
    let i := (φ v).symm ⟨d, rfl⟩
    have hd : (φ v i).val = d := congrArg Subtype.val ((φ v).apply_symm_apply ⟨d, rfl⟩)
    rw [← hd, graphSlope_numbered]
    have hv := hp v
    generalize hki : i = k at *
    fin_cases k
    · exact hv.1
    · exact hv.2.1
    · exact hv.2.2
  · intro hp v
    have h0 := hp (φ v 0).val
    have h1 := hp (φ v 1).val
    have h2 := hp (φ v 2).val
    rw [graphSlope_numbered] at h0 h1 h2
    exact ⟨h0, h1, h2⟩

omit [Fintype V] [Fintype E] in
/-- An injective zero-edge choice and distinct positive vertex magnitudes separate all
edge slopes in a loopless graph. -/
theorem graphSlope_edge_ne (hG : G.Loopless) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hφ : Injective (fun v ↦ (φ v 0).val.1)) (t : V → ℝ)
    (ht : ∀ v, 0 < t v) (hti : Injective t) (e : E) :
    graphSlope G φ t (e, false) ≠ graphSlope G φ t (e, true) := by
  let v := G.tail e
  let w := G.head e
  let i := (φ v).symm ⟨(e, false), rfl⟩
  let j := (φ w).symm ⟨(e, true), rfl⟩
  have hi : (φ v i).val = (e, false) :=
    congrArg Subtype.val ((φ v).apply_symm_apply ⟨(e, false), rfl⟩)
  have hj : (φ w j).val = (e, true) :=
    congrArg Subtype.val ((φ w).apply_symm_apply ⟨(e, true), rfl⟩)
  have hvw : v ≠ w := hG e
  rw [← hi, ← hj, graphSlope_numbered, graphSlope_numbered]
  have htne : t v ≠ t w := fun h ↦ hvw (hti h)
  have hv := ht v
  have hw := ht w
  have hzero : ¬(i = 0 ∧ j = 0) := by
    rintro ⟨hi0, hj0⟩
    rw [hi0] at hi
    rw [hj0] at hj
    exact hvw (hφ ((congrArg Prod.fst hi).trans (congrArg Prod.fst hj).symm))
  generalize hki : i = k at *
  generalize hlj : j = l at *
  fin_cases k <;> fin_cases l <;> simp_all [vertexSlope] <;> linarith [ht v, ht w]

/-- One and the same dart torus has both exact graph intersection counts. -/
theorem graph_counts (hG : G.Loopless) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hφ : Injective (fun v ↦ (φ v 0).val.1)) (t : V → ℝ)
    (ht : ∀ v, 0 < t v) (hti : Injective t) (ht3 : ∀ v, t v ^ 2 < 3) :
    Nat.card (dartTorus (graphSlope G φ t) ∩ G.vertexConstraint :
      Set (Dart E → UnitSphere)) = 4 ^ Fintype.card V ∧
    Nat.card (dartTorus (graphSlope G φ t) ∩ Graph.edgeConstraint E :
      Set (Dart E → UnitSphere)) = 2 ^ Fintype.card E := by
  constructor
  · rw [← graphVertexTorus_eq_dartTorus]
    exact card_graph_vertex_inter G φ t (fun v ↦ ne_of_gt (ht v)) ht3
  · exact card_graph_edge_inter _ (graphSlope_edge_ne G hG φ hφ t ht hti)

/-- A finite vertex type admits distinct positive magnitudes below any given bound. -/
theorem exists_small_magnitudes (ε : ℝ) (hε : 0 < ε) :
    ∃ t : V → ℝ, Injective t ∧ ∀ v, 0 < t v ∧ t v < ε := by
  let f := Fintype.equivFin V
  let c : ℝ := ε / (Fintype.card V + 1)
  have hn : (0 : ℝ) < Fintype.card V + 1 := by positivity
  have hc : 0 < c := div_pos hε hn
  have hce : c * (Fintype.card V + 1) = ε := div_mul_cancel₀ ε (ne_of_gt hn)
  refine ⟨fun v ↦ c * ((f v).val + 1), ?_, ?_⟩
  · intro v w h
    apply f.injective
    apply Fin.ext
    have h' := mul_left_cancel₀ (ne_of_gt hc) h
    exact_mod_cast (add_right_cancel h' : ((f v).val : ℝ) = (f w).val)
  · intro v
    have hi : ((f v).val : ℝ) + 1 < Fintype.card V + 1 := by
      exact_mod_cast Nat.add_lt_add_right (f v).isLt 1
    constructor
    · exact mul_pos hc (by positivity)
    · nlinarith only [hi, hc, hce]

/-- Every finite loopless cubic graph has one arbitrarily small pencil torus with
exactly `4^|V|` vertex intersections and `2^|E|` edge intersections. -/
theorem exists_common_torus (hc : G.Cubic) (hG : G.Loopless) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Dart E → ℝ, (∀ d, |s d| < ε) ∧
      Nat.card (dartTorus s ∩ G.vertexConstraint : Set (Dart E → UnitSphere)) =
        4 ^ Fintype.card V ∧
      Nat.card (dartTorus s ∩ Graph.edgeConstraint E : Set (Dart E → UnitSphere)) =
        2 ^ Fintype.card E := by
  classical
  let φ (v : V) : Fin 3 ≃ G.Incident v :=
    (Fintype.equivFinOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hc v)).symm
  obtain ⟨ψ, hψ⟩ := exists_numbering_separating_zero G φ
  obtain ⟨t, hti, ht⟩ := exists_small_magnitudes (V := V) (min ε 1) (lt_min hε zero_lt_one)
  have htpos (v : V) := (ht v).1
  have ht3 (v : V) : t v ^ 2 < 3 := by
    have h := (lt_min_iff.mp (ht v).2).2
    nlinarith only [h, htpos v]
  refine ⟨graphSlope G ψ t, ?_, graph_counts G hG ψ hψ t htpos hti ht3⟩
  intro d
  let v := G.vertex d
  let i := (ψ v).symm ⟨d, rfl⟩
  have hd : (ψ v i).val = d := congrArg Subtype.val ((ψ v).apply_symm_apply ⟨d, rfl⟩)
  rw [← hd, graphSlope_numbered]
  have hb := (lt_min_iff.mp (ht v).2).1
  have hv := htpos v
  generalize hki : i = k at *
  fin_cases k <;> simp [vertexSlope, abs_of_pos hv, hε, hb]

omit [Fintype V] in
/-- The complete graph vertex linearization has trivial kernel for the selected slopes. -/
theorem graph_vertex_tangent_eq_zero (φ : ∀ v, Fin 3 ≃ G.Incident v) (t : V → ℝ)
    (ht0 : ∀ v, t v ≠ 0) (ht3 : ∀ v, t v ^ 2 < 3)
    (p : Dart E → UnitSphere) (hp : p ∈ dartTorus (graphSlope G φ t) ∩ G.vertexConstraint)
    (w : Dart E → Vec3)
    (hw : ∀ d, WithLp.ofLp (p d : Vec3) ⬝ᵥ WithLp.ofLp (w d) = 0)
    (hn : ∀ d, w d 2 = graphSlope G φ t d * w d 0)
    (hs : ∀ v, (letI := Fintype.ofFinite (G.Incident v); ∑ d : G.Incident v, w d.val) = 0) :
    w = 0 := by
  classical
  have hpt : p ∈ graphVertexTorus G φ t := by
    rw [graphVertexTorus_eq_dartTorus]
    exact hp.1
  have hpv := (G.mem_vertexConstraint_iff_trine φ p).mp hp.2
  have hwv (v : V) : (fun i ↦ w (φ v i).val) = 0 := by
    have hs' : ∑ i : Fin 3, w (φ v i).val = 0 := by
      let := Fintype.ofFinite (G.Incident v)
      exact ((φ v).sum_comp (fun d : G.Incident v ↦ w d.val)).trans (hs v)
    have h0 := hn (φ v 0).val
    have h1 := hn (φ v 1).val
    have h2 := hn (φ v 2).val
    rw [graphSlope_numbered] at h0 h1 h2
    exact vertex_tangent_eq_zero (ht0 v) (ht3 v) _ ⟨hpt v, hpv v⟩ _
      (fun i ↦ hw (φ v i).val) (by simpa [vertexSlope] using h0)
      h1 h2 hs'
  funext d
  let v := G.vertex d
  let i := (φ v).symm ⟨d, rfl⟩
  have hd : (φ v i).val = d := congrArg Subtype.val ((φ v).apply_symm_apply ⟨d, rfl⟩)
  simpa only [hd, Pi.zero_apply] using congrFun (hwv v) i

omit [Fintype E] in
/-- The complete graph edge linearization has trivial kernel whenever edge slopes differ. -/
theorem graph_edge_tangent_eq_zero (s : Dart E → ℝ)
    (hne : ∀ e, s (e, false) ≠ s (e, true)) (p : Dart E → UnitSphere)
    (hp : p ∈ dartTorus s ∩ Graph.edgeConstraint E) (w : Dart E → Vec3)
    (hw : ∀ d, WithLp.ofLp (p d : Vec3) ⬝ᵥ WithLp.ofLp (w d) = 0)
    (hn : ∀ d, w d 2 = s d * w d 0)
    (hs : ∀ e, w (e, true) = -w (e, false)) : w = 0 := by
  have he (e : E) : w (e, false) = 0 := by
    have hpt : p (e, false) ∈ circle (s (e, false)) ∩ circle (s (e, true)) := by
      refine ⟨hp.1 _, ?_⟩
      have hneg : p (e, true) = -p (e, false) := Subtype.ext (hp.2 e)
      exact (neg_mem_circle_iff _ _).mp (hneg ▸ hp.1 (e, true))
    apply circle_tangent_eq_zero (hne e) _ hpt _ (hw _) (hn _)
    have h := hn (e, true)
    rw [hs e] at h
    simp only [PiLp.neg_apply, mul_neg, neg_inj] at h
    exact h
  funext d
  rcases d with ⟨e, b⟩
  cases b
  · exact he e
  · simp [hs e, he e]

end JainFirst.TiltedTorus
