module

public import JainFirst.TorusLuneMapTransport
public import JainFirst.TorusLuneSymmetry
public import JainFirst.TorusLuneObstruction
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Analysis.Complex.Circle

/-!
# Two separated torus supports for the graph application

The original explicit slope choice is retained for the first torus. A small
common rotation gives the second torus. It preserves both graph constraints
and their exact intersection counts, while its corners avoid the finite
intersections of the first torus with both constraints.

This is the geometric placement part of TILT⁺. Smooth regular values of the
native disc-evaluation maps, and continuation classes, are not asserted here.
-/

@[expose] public noncomputable section

open Function Matrix Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped BigOperators ContDiff Manifold

namespace JainFirst.TorusLune

open TiltedTorus

set_option backward.isDefEq.respectTransparency false

local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)

/-- A common rotation transports the vertex embedding to a parametrization of the same support. -/
theorem range_rotated_vertexParam {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (g : specialOrthogonalGroup (Fin 3) ℝ) :
    range (productRotation (fun _ : Dart E ↦ g) ∘ vertexBraneParam G φ) =
      G.vertexConstraint := by
  rw [range_comp, range_vertexBraneParam]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (common_rotation_vertex_iff G g q).2 hq
  · intro hp
    let h := productRotation (fun _ : Dart E ↦ g)
    refine ⟨h.symm p, ?_, h.apply_symm_apply p⟩
    apply (common_rotation_vertex_iff G g _).1
    change h (h.symm p) ∈ _
    rw [h.apply_symm_apply]
    exact hp

/-- A common rotation transports the edge embedding to a parametrization of the same support. -/
theorem range_rotated_edgeParam {E : Type} [Fintype E]
    (g : specialOrthogonalGroup (Fin 3) ℝ) :
    range (productRotation (fun _ : Dart E ↦ g) ∘ edgeBraneParam (E := E)) =
      Graph.edgeConstraint E := by
  rw [range_comp, range_edgeBraneParam]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (common_rotation_edge_iff g q).2 hq
  · intro hp
    let h := productRotation (fun _ : Dart E ↦ g)
    refine ⟨h.symm p, ?_, h.apply_symm_apply p⟩
    apply (common_rotation_edge_iff g _).1
    change h (h.symm p) ∈ _
    rw [h.apply_symm_apply]
    exact hp

/-- A pencil torus with distinct slopes across every edge avoids the common vertex
and edge constraints. Its edge corners are poles, and three signed poles cannot sum to zero. -/
theorem pencil_vertex_edge_no_triple {V E : Type} [Fintype E] [Nonempty E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (s : Dart E → ℝ)
    (hne : ∀ e, s (e, false) ≠ s (e, true)) :
    dartTorus s ∩ G.vertexConstraint ∩ Graph.edgeConstraint E = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  rintro p ⟨⟨ha, hv⟩, he⟩
  have hpoles (e : E) : ∃ b, p (e, false) = axisPoint b := by
    apply (mem_circle_inter_iff (hne e) (p (e, false))).1
    refine ⟨ha _, ?_⟩
    apply (neg_mem_circle_iff _ _).1
    have hneg : p (e, true) = -p (e, false) := Subtype.ext (he e)
    rw [← hneg]
    exact ha _
  have hpole (d : Dart E) : ∃ b, p d = axisPoint b := by
    rcases d with ⟨e, b⟩
    cases b
    · exact hpoles e
    · obtain ⟨a, ha⟩ := hpoles e
      refine ⟨!a, Subtype.ext ?_⟩
      rw [he e, ha]
      cases a <;> ext i <;> fin_cases i <;> simp [axisPoint, sign]
  let v := G.tail (Classical.choice (inferInstance : Nonempty E))
  obtain ⟨a, ha⟩ := hpole (φ v 0).val
  obtain ⟨b, hb⟩ := hpole (φ v 1).val
  obtain ⟨c, hc⟩ := hpole (φ v 2).val
  have hsum := (G.mem_vertexConstraint_iff_trine φ p).1 hv v
  change (∑ i : Fin 3, (p (φ v i).val : Vec3)) = 0 at hsum
  rw [Fin.sum_univ_three] at hsum
  have hy := congrArg (fun w : Vec3 ↦ w 1) hsum
  rw [ha, hb, hc] at hy
  cases a <;> cases b <;> cases c <;>
    norm_num [PiLp.add_apply, PiLp.zero_apply, axisPoint, sign] at hy

/-- A nonempty finite loopless cubic graph admits two actual rotated Clifford tori
with all three exact intersection counts and no torus--torus--graph triple points.
Both torus embedding maps are transverse, and both are transverse to the graph branes;
for the second torus the graph branes are parametrized by their common rotated embeddings.
The parameters may be arbitrarily small. Evaluation regularity is not a premise or conclusion. -/
theorem exists_double_tilt_geometric {V E : Type} [Fintype V] [Fintype E] [Nonempty E]
    (G : Graph V E) (hc : G.Cubic) (hG : G.Loopless) (ε : ℝ) (hε : 0 < ε) :
    ∃ (φ : ∀ v, Fin 3 ≃ G.Incident v) (s : Dart E → ℝ) (r : ℝ),
      let A := dartTorus s
      let B := secondTorus r s
      let h := productRotation (fun _ : Dart E ↦ separatingRotation r)
      (∀ d, |s d| < ε) ∧ 0 < r ∧ r < ε ∧
      Nat.card (A ∩ B : Set (Dart E → UnitSphere)) = 2 ^ Fintype.card (Dart E) ∧
      Nat.card (A ∩ G.vertexConstraint : Set (Dart E → UnitSphere)) =
        4 ^ Fintype.card V ∧
      Nat.card (B ∩ G.vertexConstraint : Set (Dart E → UnitSphere)) =
        4 ^ Fintype.card V ∧
      Nat.card (A ∩ Graph.edgeConstraint E : Set (Dart E → UnitSphere)) =
        2 ^ Fintype.card E ∧
      Nat.card (B ∩ Graph.edgeConstraint E : Set (Dart E → UnitSphere)) =
        2 ^ Fintype.card E ∧
      A ∩ B ∩ G.vertexConstraint = ∅ ∧ A ∩ B ∩ Graph.edgeConstraint E = ∅ ∧
      A ∩ G.vertexConstraint ∩ Graph.edgeConstraint E = ∅ ∧
      MapPairTransverse (IA := ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
        (IB := ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
        (tiltedParam s) (secondParam r s) ∧
      MapPairTransverse (IA := ModelWithCorners.pi fun _ : V ↦ Iₜ)
        (IB := ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
        (vertexBraneParam G φ) (tiltedParam s) ∧
      MapPairTransverse (IA := sphereProductModel E)
        (IB := ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
        (edgeBraneParam (E := E)) (tiltedParam s) ∧
      MapPairTransverse (IA := ModelWithCorners.pi fun _ : V ↦ Iₜ)
        (IB := ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
        (h ∘ vertexBraneParam G φ) (secondParam r s) ∧
      MapPairTransverse (IA := sphereProductModel E)
        (IB := ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
        (h ∘ edgeBraneParam (E := E)) (secondParam r s) := by
  classical
  let ψ (v : V) : Fin 3 ≃ G.Incident v :=
    (Fintype.equivFinOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hc v)).symm
  obtain ⟨φ, hφ⟩ := exists_numbering_separating_zero G ψ
  obtain ⟨t, hti, ht⟩ := exists_small_magnitudes (V := V) (min ε 1)
    (lt_min hε zero_lt_one)
  let s := graphSlope G φ t
  have htpos (v : V) := (ht v).1
  have ht0 (v : V) : t v ≠ 0 := ne_of_gt (htpos v)
  have ht3 (v : V) : t v ^ 2 < 3 := by
    have hb := (lt_min_iff.mp (ht v).2).2
    nlinarith only [hb, htpos v]
  obtain ⟨hv, he⟩ := graph_counts G hG φ hφ t htpos hti ht3
  have hs : ∀ d, |s d| < ε := by
    intro d
    let v := G.vertex d
    let i := (φ v).symm ⟨d, rfl⟩
    have hd : (φ v i).val = d := congrArg Subtype.val ((φ v).apply_symm_apply ⟨d, rfl⟩)
    change |graphSlope G φ t d| < ε
    rw [← hd, graphSlope_numbered]
    have hb := (lt_min_iff.mp (ht v).2).1
    have hp := htpos v
    generalize hki : i = k at *
    fin_cases k <;> simp [vertexSlope, abs_of_pos hp, hε, hb]
  let v := G.tail (Classical.choice (inferInstance : Nonempty E))
  let d := (φ v 1).val
  have hsd : s d ≠ 0 := by
    rw [show s d = t v from graphSlope_numbered G φ t v 1]
    exact ht0 v
  have hfv : (dartTorus s ∩ G.vertexConstraint).Finite := by
    have : Finite ↥(dartTorus s ∩ G.vertexConstraint) :=
      Nat.finite_of_card_ne_zero (by rw [hv]; positivity)
    exact Set.toFinite _
  have hfe : (dartTorus s ∩ Graph.edgeConstraint E).Finite := by
    have : Finite ↥(dartTorus s ∩ Graph.edgeConstraint E) :=
      Nat.finite_of_card_ne_zero (by rw [he]; positivity)
    exact Set.toFinite _
  obtain ⟨r, hr0, hrε, hrv, hre⟩ := exists_rotation_no_triples s d hsd
    G.vertexConstraint (Graph.edgeConstraint E) hfv hfe ε hε
  let h := productRotation (fun _ : Dart E ↦ separatingRotation r)
  have htv : MapPairTransverse (IA := ModelWithCorners.pi fun _ : V ↦ Iₜ)
      (IB := ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
      (vertexBraneParam G φ) (tiltedParam s) := by
    apply (mapPairTransverse_iff _ _).2
    intro p q hpq
    apply vertexParam_tiltedParam_transverse G φ s p q hpq
    apply graph_vertex_mvfderiv_isCompl G φ t ht0 ht3
    constructor
    · change tiltedParam s q ∈ {u | ∀ d, u d ∈ circle (s d)}
      rw [← image_cliffordTorus, ← range_tiltedParam]
      exact mem_range_self q
    · rw [← hpq, ← range_vertexBraneParam G φ]
      exact mem_range_self p
  have hte : MapPairTransverse (IA := sphereProductModel E)
      (IB := ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
      (edgeBraneParam (E := E)) (tiltedParam s) := by
    apply (mapPairTransverse_iff _ _).2
    intro p q hpq
    apply edgeParam_tiltedParam_transverse s p q hpq
    apply graph_edge_mvfderiv_isCompl s (graphSlope_edge_ne G hG φ hφ t htpos hti)
    constructor
    · change tiltedParam s q ∈ {u | ∀ d, u d ∈ circle (s d)}
      rw [← image_cliffordTorus, ← range_tiltedParam]
      exact mem_range_self q
    · rw [← hpq, ← range_edgeBraneParam]
      exact mem_range_self p
  refine ⟨φ, s, r, hs, hr0, hrε, card_product_corners (ne_of_gt hr0) s, hv, ?_, he, ?_,
    hrv, hre, pencil_vertex_edge_no_triple G φ s
      (graphSlope_edge_ne G hG φ hφ t htpos hti),
    tiltedParam_secondParam_transverse (ne_of_gt hr0) s, htv, hte, ?_, ?_⟩
  · rw [← image_productTorus, card_common_rotation_vertex]
    exact hv
  · rw [← image_productTorus, card_common_rotation_edge]
    exact he
  · exact MapPairTransverse.postcompose _ _ htv h
  · exact MapPairTransverse.postcompose _ _ hte h

/-- The remaining source--source triple is absent under the root's disjointness hypothesis. -/
theorem no_vertex_edge_triple_of_disjoint {V E : Type} [Fintype E] (G : Graph V E)
    (hdis : Disjoint G.vertexConstraint (Graph.edgeConstraint E))
    (S : Set (Dart E → UnitSphere)) :
    S ∩ G.vertexConstraint ∩ Graph.edgeConstraint E = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  rintro p ⟨⟨_, hv⟩, he⟩
  exact Set.disjoint_left.1 hdis hv he

/-- Under the root's disjointness hypothesis the two source embeddings are transverse
vacuously. Together with the double tilt this covers every distinct pair of supports. -/
theorem vertex_edge_transverse_of_disjoint {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hdis : Disjoint G.vertexConstraint (Graph.edgeConstraint E)) :
    MapPairTransverse (IA := ModelWithCorners.pi fun _ : V ↦ Iₜ)
      (IB := sphereProductModel E) (vertexBraneParam G φ) (edgeBraneParam (E := E)) := by
  intro p q hpq
  have hv : edgeBraneParam q ∈ G.vertexConstraint := by
    rw [← hpq, ← range_vertexBraneParam G φ]
    exact mem_range_self p
  have he : edgeBraneParam q ∈ Graph.edgeConstraint E := by
    rw [← range_edgeBraneParam]
    exact mem_range_self q
  exact (Set.disjoint_left.1 hdis hv he).elim

end JainFirst.TorusLune
