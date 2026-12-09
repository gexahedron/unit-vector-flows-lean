module

public import JainFirst.Floer.GraphStageDiscEnergy
public import JainFirst.Floer.GraphStageDiscSupport
public import JainFirst.Floer.StableDiscs
public import JainFirst.Floer.GraphStageSphereArea

/-!
# No bubbles in an original one-marked graph-stage tree of area `2π`

The carrier is the existing `StableMarkedDisc`: actual holomorphic disc and
sphere maps, the original nodal flags, and the original stability inequality.
Physical energy excludes nonconstant sphere components. A terminal sphere
would then be an unstable constant ghost, so all components are discs.
The `2π` disc gap leaves one nonconstant disc, and counting the original
boundary flags with the single outer mark eliminates every remaining node.

For the round structure the actual surviving root map is the hemisphere
normal form already proved, with the original total relative class and
the original stable marked evaluation. No Gromov extraction or smooth
Fredholm compactification is claimed by this stable-tree reduction.
-/

public noncomputable section

open CategoryTheory Classical Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer.V4

open JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients
open JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type} [Fintype E]
  {J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}

private theorem stageSphere_area_zero_of_constant (u : HolomorphicSphere J)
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

private theorem stageComponent_area_nonneg (s : Finset E)
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (c : StableDiscComponent (edgeStage s) J) :
    0 ≤ c.area (sphereProductForm (Dart E)) := by
  cases c with
  | disc d => exact d.area_nonneg hJ
  | sphere u =>
    change 0 ≤ u.area (sphereProductForm (Dart E))
    by_cases hu : ∃ x y, u.val x ≠ u.val y
    · exact (JainFirst.Unconditional.CrossBlock.holomorphicSphere_area_pos u hJ hu).le
    · push Not at hu
      rw [stageSphere_area_zero_of_constant u hu]

private theorem stageDisc_boundary_nonempty (s : Finset E)
    (d : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s) J) :
    (StableDiscComponent.disc d).boundary.Nonempty := by
  refine ⟨((1 : ℂ) : OnePoint ℂ), (1 : ℂ), ?_, rfl⟩
  simp

private theorem stageSphere_constant_of_energy_le (s : Finset E)
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : MarkedDiscTree (edgeStage s) J)
    (hE : T.energy (sphereProductForm (Dart E)) ≤ 2 * Real.pi)
    {v : Fin (T.nodes + 1)} {u : HolomorphicSphere J}
    (hu : T.component v = .sphere u) : ∀ x y, u.val x = u.val y := by
  intro x y
  by_contra hxy
  have hle : (T.component v).area (sphereProductForm (Dart E)) ≤
      T.energy (sphereProductForm (Dart E)) :=
    Finset.single_le_sum (fun j _ ↦ stageComponent_area_nonneg s hJ (T.component j))
      (Finset.mem_univ v)
  rw [hu] at hle
  have hgap := graphStageSphere_four_pi_le_area_of_tame hJ u ⟨x, y, hxy⟩
  change u.area (sphereProductForm (Dart E)) ≤ _ at hle
  linarith [Real.pi_pos]

/-- No sphere component, including a constant sphere ghost, can occur in
the original stable one-marked tree below or at the first disc area. -/
theorem graphStageStable_no_sphere (s : Finset E)
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : StableMarkedDisc (edgeStage s) J)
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
          h.symm ▸ stageDisc_boundary_nonempty s d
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
      fun z _ ↦ stageSphere_constant_of_energy_le s hJ τ hE hu z _⟩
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

/-- The actual original component maps are all discs once the physical
stable energy is at most `2π`. -/
theorem graphStageStable_exists_disc_components (s : Finset E)
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : StableMarkedDisc (edgeStage s) J)
    (hE : T.val.energy (sphereProductForm (Dart E)) ≤ 2 * Real.pi) :
    ∀ v, ∃ d : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s) J,
      T.val.component v = .disc d := by
  intro v
  cases h : T.val.component v with
  | disc d => exact ⟨d, rfl⟩
  | sphere u => exact (graphStageStable_no_sphere s hJ T hE v u h).elim

private theorem stageTree_flag_mem_boundary (s : Finset E)
    (T : MarkedDiscTree (edgeStage s) J)
    (d : Fin (T.nodes + 1) → HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s) J)
    (hd : ∀ v, T.component v = .disc (d v)) (a : Fin T.nodes ⊕ Fin T.nodes) :
    (T.flag a : OnePoint ℂ) ∈ (T.component (a.elim T.parent Fin.succ)).boundary := by
  have h (j : Fin T.nodes) := T.disc_attaches_at_boundary j
    ((hd j.succ).symm ▸ stageDisc_boundary_nonempty s (d j.succ))
  rcases a with j | j
  · exact (T.boundary_iff j).2 (h j)
  · exact h j

private def stageTreeSpecialCount {s : Finset E}
    (T : MarkedDiscTree (edgeStage s) J) (v : Fin (T.nodes + 1)) : ℕ :=
  (if v = T.markedVertex then 1 else 0) +
    ∑ a : Fin T.nodes ⊕ Fin T.nodes, if a.elim T.parent Fin.succ = v then 1 else 0

private theorem stageTree_sum_specialCount {s : Finset E}
    (T : MarkedDiscTree (edgeStage s) J) :
    ∑ v, stageTreeSpecialCount T v = 2 * T.nodes + 1 := by
  have hf : (∑ v : Fin (T.nodes + 1), ∑ a : Fin T.nodes ⊕ Fin T.nodes,
      if a.elim T.parent Fin.succ = v then (1 : ℕ) else 0) = 2 * T.nodes := by
    rw [Finset.sum_comm]
    simp [two_mul]
  simp only [stageTreeSpecialCount, Finset.sum_add_distrib]
  rw [hf]
  simp [Nat.add_comm]

private theorem stageTree_one_le_specialCount {s : Finset E}
    (T : MarkedDiscTree (edgeStage s) J) (hn : 0 < T.nodes)
    (v : Fin (T.nodes + 1)) : 1 ≤ stageTreeSpecialCount T v := by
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
  unfold stageTreeSpecialCount
  omega

/-- Stability, physical quantization, and the original single marked
flag force an area-`2π` stable tree to have no nodes at all. The statement
holds for every tame structure on the original graph product. -/
theorem graphStageStable_nodes_eq_zero (s : Finset E)
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : StableMarkedDisc (edgeStage s) J)
    (hE : T.val.energy (sphereProductForm (Dart E)) = 2 * Real.pi) :
    T.val.nodes = 0 := by
  choose d hd using graphStageStable_exists_disc_components s hJ T hE.le
  have hsum : ∑ v, (d v).val.area (sphereProductForm (Dart E)) = 2 * Real.pi := by
    simpa only [MarkedDiscTree.energy, hd, StableDiscComponent.area] using hE
  obtain ⟨live, _, _, hghost⟩ := graphStageDiscFamily_unique_nonconstant_at_two_pi s hJ d hsum
  have hs (v : Fin (T.val.nodes + 1)) (hv : v ≠ live) :
      3 ≤ stageTreeSpecialCount T.val v := by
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
          ha ▸ stageTree_flag_mem_boundary s T.val d hd a
        simp [ha, hf]
      · simp [ha]
    have ht := T.property v hc
    change 3 ≤ (if v = T.val.markedVertex then 1 else 0) +
      ∑ a : Fin T.val.nodes ⊕ Fin T.val.nodes,
        if a.elim T.val.parent Fin.succ = v then
          if (T.val.component v).boundary.Nonempty ∧
            (T.val.flag a : OnePoint ℂ) ∉ (T.val.component v).boundary then 2 else 1
        else 0 at ht
    simpa only [hb, stageTreeSpecialCount] using ht
  by_contra hn
  have hn' : 0 < T.val.nodes := Nat.pos_of_ne_zero hn
  let f (v : Fin (T.val.nodes + 1)) : ℕ := if v = live then 1 else 3
  have hle : (∑ v, f v) ≤ ∑ v, stageTreeSpecialCount T.val v := by
    apply Finset.sum_le_sum
    intro v _
    by_cases hv : v = live
    · subst v
      simpa only [f, ite_true] using stageTree_one_le_specialCount T.val hn' live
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
  rw [← htotal, stageTree_sum_specialCount] at hle
  omega

/-- Recover the actual surviving root disc and the actual original mark.
Its area, full relative class and evaluation are those of the original
stable tree; no new disc representative is substituted. -/
theorem graphStageStable_single_disc (s : Finset E)
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : StableMarkedDisc (edgeStage s) J)
    (hE : T.val.energy (sphereProductForm (Dart E)) = 2 * Real.pi) :
    ∃ (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s) J) (w : Circle),
      T.val.component 0 = .disc u ∧
      u.val.area (sphereProductForm (Dart E)) = 2 * Real.pi ∧
      T.val.relClass = u.val.relClass ∧
      (T.val.mark : OnePoint ℂ) = ((w : ℂ) : OnePoint ℂ) ∧
      T.val.eval = u.val.eval w := by
  have hn := graphStageStable_nodes_eq_zero s hJ T hE
  obtain ⟨u, hu⟩ := graphStageStable_exists_disc_components s hJ T hE.le 0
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

/-- No actual one-marked stable tree at the fully replaced stage has
energy `2π`, for any tame target structure. -/
theorem graphStageStable_univ_energy_ne_two_pi_of_tame
    (hJ : (sphereProductForm (Dart E)).Tames J)
    (T : StableMarkedDisc (edgeStage (Finset.univ : Finset E)) J) :
    T.val.energy (sphereProductForm (Dart E)) ≠ 2 * Real.pi := by
  intro hE
  obtain ⟨u, _, _, harea, _, _, _⟩ :=
    graphStageStable_single_disc Finset.univ hJ T hE
  exact graphStageDisc_univ_area_ne_two_pi_of_tame hJ u harea

section Round

variable [DecidableEq E]

/-- The full original class of a minimal round stable stage tree is one
actual hemisphere class at its original marked evaluation point. -/
theorem graphStageStable_round_hemisphere_class (s : Finset E)
    (T : StableMarkedDisc (edgeStage s) (potentialProductStructure (Dart E)))
    (hE : T.val.energy (sphereProductForm (Dart E)) = 2 * Real.pi) :
    ∃ (e : E) (he : e ∉ s) (b k : Bool),
      T.val.relClass = graphStageDiscClass s e he b k T.val.eval := by
  obtain ⟨u, _, _, harea, hclass, _, _⟩ := graphStageStable_single_disc s
    (productStructure_compatible (Dart E)).tames T hE
  obtain ⟨e, he, b, k, hk⟩ := graphStageDisc_degreeOne_support s u
    ((graphStageDisc_area_eq_two_pi_iff s u.val).1 harea) T.val.eval
  exact ⟨e, he, b, k, hclass.trans hk⟩

/-- The original root map of a minimal round stable tree is its literal
one-coordinate Blaschke hemisphere. The complement is the same original
stable marked evaluation and the equality retains the entire closed map. -/
theorem graphStageStable_round_normalForm (s : Finset E)
    (T : StableMarkedDisc (edgeStage s) (potentialProductStructure (Dart E)))
    (hE : T.val.energy (sphereProductForm (Dart E)) = 2 * Real.pi) :
    ∃ (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
        (potentialProductStructure (Dart E)))
      (e : E) (he : e ∉ s) (b k : Bool) (c : Circle) (a : Complex.UnitDisc),
      T.val.component 0 = .disc u ∧
      T.val.relClass = graphStageDiscClass s e he b k T.val.eval ∧
      EqOn u.val
        (fun z ↦ Function.update T.val.eval.val (e,b)
          (OnePoint.homeomorphSphere ((EquatorDisc.standard k c) (blaschkeFactor (a : ℂ) z))))
        closedDisc := by
  obtain ⟨u, w, hu, harea, hclass, _, heval⟩ := graphStageStable_single_disc s
    (productStructure_compatible (Dart E)).tames T hE
  obtain ⟨e, he, b, k, c, a, hk, hmap⟩ := graphStageDisc_areaTwoPi_normalForm s u harea w
  refine ⟨u, e, he, b, k, c, a, hu, ?_, ?_⟩
  · rw [heval]
    exact hclass.trans hk
  · rw [heval]
    exact hmap

end Round

end JainFirst.Floer.V4
