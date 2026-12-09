module

public import JainFirst.Pairwise.GraphVertexNativeStableArea

/-!
# Original native Maslov-two vertex trees have no nodes

Physical area excludes every nonconstant sphere. The existing stable tree's
original flags then rule out terminal sphere ghosts. Quantization leaves one
nonconstant disc, and the original one-mark stability inequality excludes all
remaining nodes. The same original root disc, mark, full class and evaluation
survive. This is a stable-tree reduction, not a Gromov extraction theorem.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Classical Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4 JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}

omit [DecidableEq E] in
private theorem vertexSphere_area_zero_of_constant (u : HolomorphicSphere J)
    (h : ∀ x y, u.val x = u.val y) :
    u.area (sphereProductForm (Dart E)) = 0 := by
  have hconst : (fun w : ℂ ↦ u.val (w : OnePoint ℂ)) = fun _ ↦ u.val OnePoint.infty :=
    funext fun w ↦ h _ _
  rw [HolomorphicSphere.area, hconst]
  calc
    _ = ∫ _ : ℂ, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [boundaryAreaDensity, mfderivWithin_const]
      exact SmoothBundleForm.eval₂_zero_left (sphereProductForm (Dart E))
        (u.val OnePoint.infty) 0
    _ = 0 := by simp

omit [Fintype V] [DecidableEq E] in
private theorem vertexComponent_area_nonneg
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (c : StableDiscComponent G.vertexConstraint J) :
    0 ≤ c.area (sphereProductForm (Dart E)) := by
  cases c with
  | disc d => exact d.area_nonneg hJ
  | sphere u =>
    change 0 ≤ u.area (sphereProductForm (Dart E))
    by_cases hu : ∃ x y, u.val x ≠ u.val y
    · exact (JainFirst.Unconditional.CrossBlock.holomorphicSphere_area_pos u hJ hu).le
    · push Not at hu
      rw [vertexSphere_area_zero_of_constant u hu]

omit [Fintype V] [DecidableEq E] in
private theorem vertexDisc_boundary_nonempty (d : HolomorphicDisc (sphereProductModel (Dart E)) G.vertexConstraint J) :
    (StableDiscComponent.disc d).boundary.Nonempty := by
  refine ⟨((1 : ℂ) : OnePoint ℂ), (1 : ℂ), ?_, rfl⟩
  simp

omit [Fintype V] [DecidableEq E] in
private theorem vertexSphere_constant_of_energy_le
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : MarkedDiscTree G.vertexConstraint J)
    (hE : T.energy (sphereProductForm (Dart E)) ≤ 2 * Real.pi)
    {v : Fin (T.nodes + 1)} {u : HolomorphicSphere J}
    (hu : T.component v = .sphere u) : ∀ x y, u.val x = u.val y := by
  intro x y
  by_contra hxy
  have hle : (T.component v).area (sphereProductForm (Dart E)) ≤
      T.energy (sphereProductForm (Dart E)) :=
    Finset.single_le_sum (fun j _ ↦ vertexComponent_area_nonneg G hJ (T.component j))
      (Finset.mem_univ v)
  rw [hu] at hle
  have hgap := graphStageSphere_four_pi_le_area_of_tame hJ u ⟨x, y, hxy⟩
  change u.area (sphereProductForm (Dart E)) ≤ _ at hle
  linarith [Real.pi_pos]

omit [Fintype V] [DecidableEq E] in
/-- No sphere component, including a constant sphere ghost, can occur in
the original stable one-marked tree below or at the first disc area. -/
theorem graphVertexNativeStable_no_sphere
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : StableMarkedDisc G.vertexConstraint J)
    (hE : T.val.energy (sphereProductForm (Dart E)) ≤ 2 * Real.pi) :
    ∀ v u, T.val.component v ≠ .sphere u := by
  let τ := T.val
  let S := (Finset.univ : Finset (Fin (τ.nodes + 1))).filter
    (fun v ↦ ∃ u, τ.component v = .sphere u)
  intro v₀ u₀ hv₀
  have hS : S.Nonempty :=
    ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, hv₀⟩⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image S Fin.val hS
  obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hv).2
  have hb : (τ.component v).boundary = ∅ := by
    rw [hu, StableDiscComponent.boundary]
  have hvroot : v ≠ 0 := by
    intro h
    have hnon := τ.root_disc
    rw [← h, hb] at hnon
    exact hnon.ne_empty rfl
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hvroot
  have hleaf (a : Fin τ.nodes) : τ.parent a ≠ v := by
    intro ha
    have has : ∃ q, τ.component a.succ = .sphere q := by
      cases h : τ.component a.succ with
      | sphere q => exact ⟨q, rfl⟩
      | disc d =>
        have hnb : (τ.component a.succ).boundary.Nonempty :=
          h.symm ▸ vertexDisc_boundary_nonempty G d
        have hp := (τ.boundary_iff a).2 (τ.disc_attaches_at_boundary a hnb)
        rw [ha, hb] at hp
        exact hp.elim
    have haS : a.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, has⟩
    have hlt : v.val < a.succ.val := ha ▸ τ.parent_lt a
    exact (not_lt_of_ge (hmax a.succ haS)) hlt
  have hout : v ≠ τ.markedVertex := by
    intro h
    have hx : (τ.component τ.markedVertex).boundary.Nonempty := ⟨τ.mark.val, τ.mark.property⟩
    rw [← h, hb] at hx
    exact hx.ne_empty rfl
  have hconst : ∃ x, ∀ z ∈ (τ.component v).source, (τ.component v).toFun z = x := by
    rw [hu]
    exact ⟨u.val OnePoint.infty,
      fun z _ ↦ vertexSphere_constant_of_energy_le G hJ τ hE hu z _⟩
  have hstable := T.property v hconst
  change 3 ≤ (if v = τ.markedVertex then 1 else 0) +
    ∑ a : Fin τ.nodes ⊕ Fin τ.nodes,
      if a.elim τ.parent Fin.succ = v then
        if (τ.component v).boundary.Nonempty ∧
          (τ.flag a : OnePoint ℂ) ∉ (τ.component v).boundary then 2 else 1
      else 0 at hstable
  have hempty : ¬ (τ.component v).boundary.Nonempty := by simp [hb]
  simp only [hout, ite_false, zero_add, hempty, false_and] at hstable
  have hflag : (∑ a : Fin τ.nodes ⊕ Fin τ.nodes,
      if a.elim τ.parent Fin.succ = v then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single (Sum.inr j)]
    · simp [hj]
    · intro a _ ha
      cases a with
      | inl l => simp [hleaf l]
      | inr l =>
        have hneq : l.succ ≠ v := fun h ↦ ha
          (congrArg Sum.inr (Fin.succ_injective _ (h.trans hj.symm)))
        simp [hneq]
    · simp
  omega

omit [Fintype V] [DecidableEq E] in
/-- The actual original component maps are all discs once the physical
stable energy is at most `2π`. -/
theorem graphVertexNativeStable_exists_disc_components
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : StableMarkedDisc G.vertexConstraint J)
    (hE : T.val.energy (sphereProductForm (Dart E)) ≤ 2 * Real.pi) :
    ∀ v, ∃ d : HolomorphicDisc (sphereProductModel (Dart E)) G.vertexConstraint J,
      T.val.component v = .disc d := by
  intro v
  cases h : T.val.component v with
  | disc d => exact ⟨d, rfl⟩
  | sphere u => exact (graphVertexNativeStable_no_sphere G hJ T hE v u h).elim

omit [Fintype V] [DecidableEq E] in
private theorem vertexTree_flag_mem_boundary
    (T : MarkedDiscTree G.vertexConstraint J)
    (d : Fin (T.nodes + 1) → HolomorphicDisc (sphereProductModel (Dart E)) G.vertexConstraint J)
    (hd : ∀ v, T.component v = .disc (d v)) (a : Fin T.nodes ⊕ Fin T.nodes) :
    (T.flag a : OnePoint ℂ) ∈ (T.component (a.elim T.parent Fin.succ)).boundary := by
  have h (j : Fin T.nodes) := T.disc_attaches_at_boundary j
    ((hd j.succ).symm ▸ vertexDisc_boundary_nonempty G (d j.succ))
  rcases a with j | j
  · exact (T.boundary_iff j).2 (h j)
  · exact h j

omit [Fintype V] [DecidableEq E] in
private def vertexTreeSpecialCount
    (T : MarkedDiscTree G.vertexConstraint J) (v : Fin (T.nodes + 1)) : ℕ :=
  (if v = T.markedVertex then 1 else 0) +
    ∑ a : Fin T.nodes ⊕ Fin T.nodes, if a.elim T.parent Fin.succ = v then 1 else 0

omit [Fintype V] [DecidableEq E] in
private theorem vertexTree_sum_specialCount
    (T : MarkedDiscTree G.vertexConstraint J) :
    ∑ v, vertexTreeSpecialCount G T v = 2 * T.nodes + 1 := by
  have hf : (∑ v : Fin (T.nodes + 1), ∑ a : Fin T.nodes ⊕ Fin T.nodes,
      if a.elim T.parent Fin.succ = v then (1 : ℕ) else 0) = 2 * T.nodes := by
    rw [Finset.sum_comm]
    simp [two_mul]
  simp only [vertexTreeSpecialCount, Finset.sum_add_distrib]
  rw [hf]
  simp [Nat.add_comm]

omit [Fintype V] [DecidableEq E] in
private theorem vertexTree_one_le_specialCount
    (T : MarkedDiscTree G.vertexConstraint J) (hn : 0 < T.nodes)
    (v : Fin (T.nodes + 1)) : 1 ≤ vertexTreeSpecialCount G T v := by
  have hv : ∃ a : Fin T.nodes ⊕ Fin T.nodes, a.elim T.parent Fin.succ = v := by
    refine Fin.cases ?_ (fun j ↦ ⟨Sum.inr j, rfl⟩) v
    let j : Fin T.nodes := ⟨0, hn⟩
    have hp : T.parent j = 0 := by
      apply Fin.ext
      have ht : (T.parent j).val < 1 := T.parent_lt j
      simpa only [Fin.val_zero] using Nat.lt_one_iff.mp ht
    exact ⟨Sum.inl j, hp⟩
  obtain ⟨a, ha⟩ := hv
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun b : Fin T.nodes ⊕ Fin T.nodes ↦
      if b.elim T.parent Fin.succ = v then (1 : ℕ) else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  rw [ha, ite_eq_left rfl] at h
  unfold vertexTreeSpecialCount
  omega

omit [DecidableEq E] in
include φ in
/-- Stability, physical quantization, and the original single marked
flag force an area-`2π` stable tree to have no nodes at all. The statement
holds for every tame structure on the original graph product. -/
theorem graphVertexNativeStable_nodes_eq_zero
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : StableMarkedDisc G.vertexConstraint J)
    (hE : T.val.energy (sphereProductForm (Dart E)) = 2 * Real.pi) :
    T.val.nodes = 0 := by
  choose d hd using graphVertexNativeStable_exists_disc_components G hJ T hE.le
  have hsum : ∑ v, (d v).val.area (sphereProductForm (Dart E)) = 2 * Real.pi := by
    simpa only [MarkedDiscTree.energy, hd, StableDiscComponent.area] using hE
  obtain ⟨live, _, _, hghost⟩ := graphVertexDiscFamily_unique_nonconstant_at_two_pi G φ hJ d hsum
  have hs (v : Fin (T.val.nodes + 1)) (hv : v ≠ live) :
      3 ≤ vertexTreeSpecialCount G T.val v := by
    have hc : ∃ x, ∀ z ∈ (T.val.component v).source, (T.val.component v).toFun z = x := by
      rw [hd v]
      refine ⟨(d v).val 0, ?_⟩
      rintro z ⟨w, hw, rfl⟩
      change (d v).val w = (d v).val 0
      by_contra hn
      exact hghost v hv ⟨⟨w, hw⟩, ⟨0, mem_closedBall_self zero_le_one⟩, hn⟩
    have hb (a : Fin T.val.nodes ⊕ Fin T.val.nodes) :
        (if a.elim T.val.parent Fin.succ = v then
          if (T.val.component v).boundary.Nonempty ∧
            (T.val.flag a : OnePoint ℂ) ∉ (T.val.component v).boundary then 2 else 1
        else 0) =
          if a.elim T.val.parent Fin.succ = v then (1 : ℕ) else 0 := by
      by_cases ha : a.elim T.val.parent Fin.succ = v
      · have hf : (T.val.flag a : OnePoint ℂ) ∈ (T.val.component v).boundary :=
          ha ▸ vertexTree_flag_mem_boundary G T.val d hd a
        simp [ha, hf]
      · simp [ha]
    have ht := T.property v hc
    change 3 ≤ (if v = T.val.markedVertex then 1 else 0) +
      ∑ a : Fin T.val.nodes ⊕ Fin T.val.nodes,
        if a.elim T.val.parent Fin.succ = v then
          if (T.val.component v).boundary.Nonempty ∧
            (T.val.flag a : OnePoint ℂ) ∉ (T.val.component v).boundary then 2 else 1
        else 0 at ht
    simpa only [hb, vertexTreeSpecialCount] using ht
  by_contra hn
  have hn' : 0 < T.val.nodes := Nat.pos_of_ne_zero hn
  let f (v : Fin (T.val.nodes + 1)) : ℕ := if v = live then 1 else 3
  have hle : (∑ v, f v) ≤ ∑ v, vertexTreeSpecialCount G T.val v := by
    apply Finset.sum_le_sum
    intro v _
    by_cases hv : v = live
    · subst v
      simpa only [f, ite_true] using vertexTree_one_le_specialCount G T.val hn' live
    · simpa only [f, hv, ite_false] using hs v hv
  have hrest : (∑ v ∈ (Finset.univ : Finset (Fin (T.val.nodes + 1))).erase live, f v) =
      3 * T.val.nodes := by
    calc
      _ = ∑ _v ∈ (Finset.univ : Finset (Fin (T.val.nodes + 1))).erase live, (3 : ℕ) := by
        apply Finset.sum_congr rfl
        intro v hv
        simp only [f, Finset.ne_of_mem_erase hv, ite_false]
      _ = 3 * T.val.nodes := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ live)]
        simp [Nat.mul_comm]
  have htotal := Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ live)
  rw [hrest, show f live = 1 by simp [f]] at htotal
  rw [← htotal, vertexTree_sum_specialCount G] at hle
  omega

omit [DecidableEq E] in
include φ in
/-- Recover the actual surviving root disc and the actual original mark.
Its area, full relative class and evaluation are those of the original
stable tree; no new disc representative is substituted. -/
theorem graphVertexNativeStable_single_disc
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : StableMarkedDisc G.vertexConstraint J)
    (hE : T.val.energy (sphereProductForm (Dart E)) = 2 * Real.pi) :
    ∃ (u : HolomorphicDisc (sphereProductModel (Dart E)) G.vertexConstraint J) (w : Circle),
      T.val.component 0 = .disc u ∧
      u.val.area (sphereProductForm (Dart E)) = 2 * Real.pi ∧
      T.val.relClass = u.val.relClass ∧
      (T.val.mark : OnePoint ℂ) = ((w : ℂ) : OnePoint ℂ) ∧
      T.val.eval = u.val.eval w := by
  have hn := graphVertexNativeStable_nodes_eq_zero G φ hJ T hE
  obtain ⟨u, hu⟩ := graphVertexNativeStable_exists_disc_components G hJ T hE.le 0
  have hv (v : Fin (T.val.nodes + 1)) : v = 0 := by
    apply Fin.ext
    have ht := v.isLt
    simp only [Fin.val_zero]
    omega
  have hall (v : Fin (T.val.nodes + 1)) : T.val.component v = .disc u := by
    rw [hv v, hu]
  have harea : u.val.area (sphereProductForm (Dart E)) = 2 * Real.pi := by
    have h := hE
    simp only [MarkedDiscTree.energy, hall, StableDiscComponent.area] at h
    simpa [hn] using h
  have hclass : T.val.relClass = u.val.relClass := by
    simp only [MarkedDiscTree.relClass, hall, StableDiscComponent.relClass]
    simp [hn]
  have hm : (T.val.mark : OnePoint ℂ) ∈ (StableDiscComponent.disc u).boundary := by
    simpa only [hall] using T.val.mark.property
  obtain ⟨z, hz, hmark⟩ := hm
  let w : Circle := ⟨z, hz⟩
  refine ⟨u, w, hu, harea, hclass, hmark.symm, ?_⟩
  apply Subtype.ext
  change (T.val.component T.val.markedVertex).toFun T.val.mark = u.val z
  rw [← hmark, hall]
  rfl


/-- The actual native total Maslov-two condition forces no sphere
components, including ghosts, in the original stable tree. -/
theorem graphVertexNativeStable_maslov_two_no_sphere
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : StableMarkedDisc G.vertexConstraint J)
    (hμ : mixedStageDiscMaslov G φ none T.val.relClass = 2) :
    ∀ v u, T.val.component v ≠ .sphere u :=
  graphVertexNativeStable_no_sphere G hJ T
    ((graphVertexNativeTree_maslov_two_iff_energy_two_pi G φ T.val).1 hμ).le

/-- Actual native total Maslov two leaves exactly the original single
root disc, with no nodes on the original one-marked stable carrier. -/
theorem graphVertexNativeStable_maslov_two_nodes_eq_zero
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : StableMarkedDisc G.vertexConstraint J)
    (hμ : mixedStageDiscMaslov G φ none T.val.relClass = 2) :
    T.val.nodes = 0 :=
  graphVertexNativeStable_nodes_eq_zero G φ hJ T
    ((graphVertexNativeTree_maslov_two_iff_energy_two_pi G φ T.val).1 hμ)

/-- The actual native Maslov-two tree retains its own original root,
boundary mark, full relative class and evaluation, with no new representative. -/
theorem graphVertexNativeStable_maslov_two_single_disc
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : StableMarkedDisc G.vertexConstraint J)
    (hμ : mixedStageDiscMaslov G φ none T.val.relClass = 2) :
    ∃ (u : HolomorphicDisc (sphereProductModel (Dart E)) G.vertexConstraint J)
      (w : Circle), T.val.component 0 = .disc u ∧
      mixedStageDiscMaslov G φ none u.val.relClass = 2 ∧
      u.val.area (sphereProductForm (Dart E)) = 2 * Real.pi ∧
      T.val.relClass = u.val.relClass ∧
      (T.val.mark : OnePoint ℂ) = ((w : ℂ) : OnePoint ℂ) ∧
      T.val.eval = u.val.eval w := by
  obtain ⟨u, w, hu, ha, hc, hm, he⟩ := graphVertexNativeStable_single_disc G φ hJ T
    ((graphVertexNativeTree_maslov_two_iff_energy_two_pi G φ T.val).1 hμ)
  exact ⟨u, w, hu, (graphVertexDisc_area_eq_two_pi_iff G φ u.val).1 ha, ha, hc, hm, he⟩

/-- The same original root and original mark define an actual marked
representative in the stable tree's unchanged full integral class. -/
theorem graphVertexNativeStable_maslov_two_marked_representative
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : StableMarkedDisc G.vertexConstraint J)
    (hμ : mixedStageDiscMaslov G φ none T.val.relClass = 2) :
    ∃ r : MarkedDisc J 1 T.val.relClass,
      T.val.component 0 = .disc r.map ∧
      (((r.mark 0 : ℂ)) : OnePoint ℂ) = T.val.mark ∧
      r.map.val.eval (r.mark 0) = T.val.eval := by
  obtain ⟨u, w, hu, _, _, hc, hw, he⟩ :=
    graphVertexNativeStable_maslov_two_single_disc G φ hJ T hμ
  let r : MarkedDisc J 1 T.val.relClass :=
    { map := u
      class_eq := hc.symm
      mark := ⟨fun _ ↦ w, fun _ _ _ ↦ Subsingleton.elim _ _⟩ }
  exact ⟨r, hu, hw.symm, he.symm⟩

/-- The actual native evaluation fibre contains the same original stable
tree's full class at its original evaluation, represented by its unchanged root. -/
theorem graphVertexNativeStable_maslov_two_original_fibre
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : StableMarkedDisc G.vertexConstraint J)
    (hμ : mixedStageDiscMaslov G φ none T.val.relClass = 2) :
    ∃ u : MaslovTwoEvaluationFiber J (mixedStageDiscMaslov G φ none) T.val.eval,
      u.1.val = T.val.relClass := by
  obtain ⟨r, _, _, he⟩ := graphVertexNativeStable_maslov_two_marked_representative G φ hJ T hμ
  exact ⟨⟨⟨T.val.relClass, hμ⟩, Quotient.mk _ r, he⟩, rfl⟩

/-- The full original relative class of a native Maslov-two round
vertex tree is the diagonal insertion at its own original marked evaluation. -/
theorem graphVertexNativeStable_round_class
    (T : StableMarkedDisc G.vertexConstraint (potentialProductStructure (Dart E)))
    (hμ : mixedStageDiscMaslov G φ none T.val.relClass = 2) :
    ∃ v i, T.val.relClass = graphVertexDiscClass G φ v i T.val.eval := by
  obtain ⟨u, _, _, hu, _, hc, _, _⟩ := graphVertexNativeStable_maslov_two_single_disc G φ
    (productStructure_compatible (Dart E)).tames T hμ
  obtain ⟨v, i, hi⟩ := graphVertexNative_round_class G φ u hu T.val.eval
  exact ⟨v, i, hc.trans hi⟩

/-- The actual original root of a native Maslov-two round tree has one
moving vertex projection, inserted at the original stable marked evaluation.
Every other original vertex projection is constant on the closed source. -/
theorem graphVertexNativeStable_round_single_factor
    (T : StableMarkedDisc G.vertexConstraint (potentialProductStructure (Dart E)))
    (hμ : mixedStageDiscMaslov G φ none T.val.relClass = 2) :
    ∃ (u : HolomorphicDisc (sphereProductModel (Dart E)) G.vertexConstraint
        (potentialProductStructure (Dart E))) (v : V) (i : Fin 3),
      T.val.component 0 = .disc u ∧
      T.val.relClass = graphVertexDiscClass G φ v i T.val.eval ∧
      EqOn u.val (vertexDiscInsertion G φ v T.val.eval
        (vertexDiscProjection G φ v u.val)) closedDisc ∧
      ∀ v', v' ≠ v → ¬ (vertexDiscProjection G φ v' u.val).Nonconstant := by
  obtain ⟨u, w, hu, hm, _, hc, _, he⟩ := graphVertexNativeStable_maslov_two_single_disc G φ
    (productStructure_compatible (Dart E)).tames T hμ
  obtain ⟨v, i, hi, hmap, hrest⟩ := graphVertexNative_round_single_factor G φ u hm w
  refine ⟨u, v, i, hu, ?_, ?_, hrest⟩
  · rw [he]
    exact hc.trans hi
  · rw [he]
    exact hmap

end JainFirst.Pairwise.GraphCoefficients
