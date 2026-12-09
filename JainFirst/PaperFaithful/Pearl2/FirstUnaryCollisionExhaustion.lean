module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryStableTree
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBoundaryTree

/-!
# Shape of every two-marked Maslov-two stable limit

The area of the actual native tree rules out both live and ghost spheres.
The total count of flags then permits at most one extra disc, which must
be a constant ghost carrying the two actual exterior marks.
-/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped BigOperators Classical Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

open FirstUnaryStableTree (NativeTree Component sphere_constant_of_energy_le boundary_nonempty energy_eq_relativeArea)
open FirstUnaryBoundaryTree (EdgeFlag edgeVertex flagCount sum_flagCount one_le_flagCount)
open MorseCarriers
open FirstUnaryCarrier (unstableSet_minimum)
open TriangleNullaryCarrier

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace TwoMarkedStableDisc

variable (U : TwoMarkedStableDisc)

/-- A stable sphere branch must carry positive energy. A terminal sphere has one nodal flag
and neither boundary mark, so a tree of constant spheres cannot be stable. -/
theorem no_sphere_of_energy_le (henergy : U.tree.energy trineProductForm ≤ 2 * Real.pi) :
    ∀ v u, U.tree.component v ≠ .sphere u := by
  classical
  let T := U.tree
  let S := (Finset.univ : Finset (Fin (T.nodes + 1))).filter
    (fun v ↦ ∃ u, T.component v = .sphere u)
  intro v₀ u₀ hv₀
  have hS : S.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, hv₀⟩⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image S Fin.val hS
  obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hv).2
  have hb : (T.component v).boundary = ∅ := by rw [hu, StableDiscComponent.boundary]
  have hvroot : v ≠ 0 := by
    intro h
    have hnon := T.root_disc
    rw [← h, hb] at hnon
    exact hnon.ne_empty rfl
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hvroot
  have hleaf (k : Fin T.nodes) : T.parent k ≠ v := by
    intro hk
    have hks : ∃ s, T.component k.succ = .sphere s := by
      cases h : T.component k.succ with
      | sphere s => exact ⟨s, rfl⟩
      | disc d =>
        have hnb : (T.component k.succ).boundary.Nonempty := h.symm ▸ boundary_nonempty d
        have hp := (T.boundary_iff k).2 (T.disc_attaches_at_boundary k hnb)
        rw [hk, hb] at hp
        exact hp.elim
    have hkS : k.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hks⟩
    have hlt : v.val < k.succ.val := hk ▸ T.parent_lt k
    exact (not_lt_of_ge (hmax k.succ hkS)) hlt
  have hout : v ≠ T.markedVertex := by
    intro h
    have hx : (T.component T.markedVertex).boundary.Nonempty := ⟨T.mark.val, T.mark.property⟩
    rw [← h, hb] at hx
    exact hx.ne_empty rfl
  have hin : v ≠ U.secondVertex := by
    intro h
    have hx : (T.component U.secondVertex).boundary.Nonempty := ⟨U.secondMark.val, U.secondMark.property⟩
    rw [← h, hb] at hx
    exact hx.ne_empty rfl
  have hconst : ∃ x, ∀ z ∈ (T.component v).source, (T.component v).toFun z = x := by
    rw [hu]
    exact ⟨u.val OnePoint.infty, fun z _ ↦ sphere_constant_of_energy_le T henergy hu z _⟩
  have hstable := U.stable v hconst
  change 3 ≤ (if v = T.markedVertex then 1 else 0) + (if v = U.secondVertex then 1 else 0) +
    ∑ e : FirstUnaryBoundaryTree.EdgeFlag T.nodes,
      if edgeVertex T.parent e = v then
        if (T.component v).boundary.Nonempty ∧
          (T.flag e : OnePoint ℂ) ∉ (T.component v).boundary then 2 else 1
      else 0 at hstable
  have hempty : ¬ (T.component v).boundary.Nonempty := by simp [hb]
  simp only [hout, hin, ite_false, zero_add, hempty, false_and] at hstable
  have hflag : (∑ e : FirstUnaryBoundaryTree.EdgeFlag T.nodes,
    if edgeVertex T.parent e = v then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single (Sum.inr j)]
    · simp [edgeVertex, hj]
    · intro e _ he
      cases e with
      | inl k => simp [edgeVertex, hleaf k]
      | inr k =>
        have hneq : k.succ ≠ v := fun h ↦ he (congrArg Sum.inr (Fin.succ_injective _ (h.trans hj.symm)))
        simp [edgeVertex, hneq]
    · simp
  omega

/-- At total Maslov two every actual component, including a possible ghost, is a disc. -/
theorem disc_components (hμ : trineRelativeMaslov U.tree.relClass = 2) :
    ∀ v, ∃ d : TrineDisc, U.tree.component v = .disc d := by
  have hE : U.tree.energy trineProductForm ≤ 2 * Real.pi := by
    rw [energy_eq_relativeArea, trineRelativeArea_eq_pi_mul_maslov, hμ]
    norm_num [mul_comm]
  intro v
  cases h : U.tree.component v with
  | disc d => exact ⟨d, rfl⟩
  | sphere s => exact (U.no_sphere_of_energy_le hE v s h).elim

private theorem disc_relClass_sum (d : Fin (U.tree.nodes + 1) → TrineDisc)
    (hd : ∀ v, U.tree.component v = .disc (d v)) :
    U.tree.relClass = ∑ v, (d v).val.relClass := by
  rw [MarkedDiscTree.relClass]
  apply Finset.sum_congr rfl
  intro v _
  rw [hd]
  rfl

/-- The unique positive component has a diagonal label, and every other
component is physically constant. The sum is the original native class. -/
theorem unique_live_disc (hμ : trineRelativeMaslov U.tree.relClass = 2) :
    ∃ (d : Fin (U.tree.nodes + 1) → TrineDisc) (v : Fin (U.tree.nodes + 1)) (i : Fin 3),
      (∀ w, U.tree.component w = .disc (d w)) ∧ (d v).val.Nonconstant ∧
      (d v).val.relClass = trineDiagonalBasis i ∧
      (∀ w, w ≠ v → ¬ (d w).val.Nonconstant) ∧ U.tree.relClass = trineDiagonalBasis i := by
  choose d hd using U.disc_components hμ
  have hsum := U.disc_relClass_sum d hd
  obtain ⟨v, i, hnc, hclass, hconst⟩ := triangleDiscFamily_maslovTwo_unique_nonconstant d
    (hsum ▸ hμ)
  refine ⟨d, v, i, hd, hnc, hclass, hconst, hsum.trans ?_⟩
  rw [Finset.sum_eq_single v, hclass]
  · intro w _ hw
    exact Floer.V4.disc_relClass_eq_zero_of_not_nonconstant (d w).val (hconst w hw)
  · simp

private theorem flag_on_boundary (d : Fin (U.tree.nodes + 1) → TrineDisc)
    (hd : ∀ v, U.tree.component v = .disc (d v)) (e : EdgeFlag U.tree.nodes) :
    (U.tree.flag e : OnePoint ℂ) ∈ (U.tree.component (edgeVertex U.tree.parent e)).boundary := by
  have h (j : Fin U.tree.nodes) := U.tree.disc_attaches_at_boundary j
    ((hd j.succ).symm ▸ boundary_nonempty (d j.succ))
  rcases e with j | j
  · exact (U.tree.boundary_iff j).2 (h j)
  · exact h j

private def specialCount (v : Fin (U.tree.nodes + 1)) : ℕ :=
  (if v = U.tree.markedVertex then 1 else 0) + (if v = U.secondVertex then 1 else 0) +
    flagCount (edgeVertex U.tree.parent) v

private theorem sum_specialCount : ∑ v, U.specialCount v = 2 * U.tree.nodes + 2 := by
  simp only [specialCount, Finset.sum_add_distrib, sum_flagCount, Fintype.card_sum, Fintype.card_fin]
  simp [two_mul, add_comm]

private theorem ghost_count (d : Fin (U.tree.nodes + 1) → TrineDisc)
    (hd : ∀ v, U.tree.component v = .disc (d v)) (v : Fin (U.tree.nodes + 1))
    (hconst : ¬ (d v).val.Nonconstant) : 3 ≤ U.specialCount v := by
  have hc : ∃ x, ∀ z ∈ (U.tree.component v).source, (U.tree.component v).toFun z = x := by
    rw [hd]
    refine ⟨(d v).val 0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    by_contra h
    exact hconst ⟨⟨z, hz⟩, ⟨0, Metric.mem_closedBall_self zero_le_one⟩, h⟩
  have hh := U.stable v hc
  have hflags : (∑ e : EdgeFlag U.tree.nodes,
      if edgeVertex U.tree.parent e = v then
        if (U.tree.component v).boundary.Nonempty ∧
            (U.tree.flag e : OnePoint ℂ) ∉ (U.tree.component v).boundary then 2 else 1 else 0) =
      flagCount (edgeVertex U.tree.parent) v := by
    unfold flagCount
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : edgeVertex U.tree.parent e = v
    · have hb := U.flag_on_boundary d hd e
      rw [he] at hb
      simp [he, hb]
    · simp [he]
  rw [hflags] at hh
  exact hh

private theorem edge_incident_of_nonzero (hn : 0 < U.tree.nodes) (v : Fin (U.tree.nodes + 1)) :
    1 ≤ flagCount (edgeVertex U.tree.parent) v := by
  refine Fin.cases ?_ (fun j ↦ one_le_flagCount (Sum.inr j) rfl) v
  let j : Fin U.tree.nodes := ⟨0, hn⟩
  have hp : U.tree.parent j = 0 := by
    apply Fin.ext
    have hj : (U.tree.parent j).val < 1 := U.tree.parent_lt j
    exact Nat.lt_one_iff.mp hj
  exact one_le_flagCount (Sum.inl j) hp

/-- The full native two-marked stable class has at most one boundary node. -/
theorem nodes_le_one (hμ : trineRelativeMaslov U.tree.relClass = 2) : U.tree.nodes ≤ 1 := by
  by_cases hn : U.tree.nodes = 0
  · simp [hn]
  obtain ⟨d, live, i, hd, _, _, hconst, _⟩ := U.unique_live_disc hμ
  let f (v : Fin (U.tree.nodes + 1)) : ℕ := if v = live then 1 else 3
  have hle : (∑ v, f v) ≤ ∑ v, U.specialCount v := by
    apply Finset.sum_le_sum
    intro v _
    rcases eq_or_ne v live with rfl | hne
    · have he := U.edge_incident_of_nonzero (Nat.pos_of_ne_zero hn) v
      simp only [f, ite_true, specialCount]
      omega
    · simpa only [f, hne, ite_false] using U.ghost_count d hd v (hconst v hne)
  have hsub : (∑ v ∈ (Finset.univ : Finset (Fin (U.tree.nodes + 1))).erase live, f v) =
      3 * U.tree.nodes := by
    calc
      _ = ∑ _v ∈ (Finset.univ : Finset (Fin (U.tree.nodes + 1))).erase live, (3 : ℕ) := by
        apply Finset.sum_congr rfl
        intro v hv
        simp only [f, Finset.ne_of_mem_erase hv, ite_false]
      _ = 3 * U.tree.nodes := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ live)]
        simp [Nat.mul_comm]
  have hsum := Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ live)
  rw [hsub, show f live = 1 by simp [f]] at hsum
  rw [← hsum, U.sum_specialCount] at hle
  omega

private theorem parent_eq_root_of_nodes_one (hn : U.tree.nodes = 1) (j : Fin U.tree.nodes) :
    U.tree.parent j = 0 := by
  have hl : j.val < U.tree.nodes := j.isLt
  have hj : j.val = 0 := Nat.lt_one_iff.mp (hl.trans_le (le_of_eq hn))
  have hlt : (U.tree.parent j).val < j.val + 1 := U.tree.parent_lt j
  apply Fin.ext
  change (U.tree.parent j).val = 0
  omega

private theorem edgeCount_of_nodes_one (hn : U.tree.nodes = 1) (v : Fin (U.tree.nodes + 1)) :
    flagCount (edgeVertex U.tree.parent) v = 1 := by
  let j : Fin U.tree.nodes := ⟨0, by omega⟩
  let _ : Unique (Fin U.tree.nodes) := ⟨⟨j⟩, fun k ↦ Fin.ext (by have := k.isLt; omega)⟩
  have hp : U.tree.parent j = 0 := U.parent_eq_root_of_nodes_one hn j
  have hv : v = 0 ∨ v = j.succ := by
    by_cases hh : v = 0
    · exact Or.inl hh
    · have hl : 0 < v := Fin.pos_iff_ne_zero.mpr hh
      exact Or.inr (Fin.ext (by
        have hlt := v.isLt
        have hj : j.succ.val = 1 := rfl
        change 0 < v.val at hl
        omega))
  unfold flagCount
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
  change (if U.tree.parent j = v then 1 else 0) + (if j.succ = v then 1 else 0) = 1
  rw [hp]
  rcases hv with rfl | rfl
  · simp [Fin.succ_ne_zero]
  · simp [Ne.symm (Fin.succ_ne_zero j)]

/-- If an arbitrary stable Maslov-two tree has a node, both exterior marks
lie on the single constant component. The sole other component is the
holomorphic disc of the full original diagonal class. -/
theorem marks_on_ghost_of_nodes_one (hμ : trineRelativeMaslov U.tree.relClass = 2)
    (hn : U.tree.nodes = 1) :
    ∃ (ghost live : Fin (U.tree.nodes + 1)) (g d : TrineDisc) (i : Fin 3),
      ghost ≠ live ∧ U.tree.component ghost = .disc g ∧ U.tree.component live = .disc d ∧
      ¬ g.val.Nonconstant ∧ d.val.Nonconstant ∧
      U.tree.markedVertex = ghost ∧ U.secondVertex = ghost ∧
      d.val.relClass = trineDiagonalBasis i ∧ U.tree.relClass = trineDiagonalBasis i := by
  obtain ⟨d, live, i, hd, hlive, hlc, hconst, hclass⟩ := U.unique_live_disc hμ
  let j : Fin U.tree.nodes := ⟨0, by omega⟩
  have hg : ∃ ghost : Fin (U.tree.nodes + 1), ghost ≠ live := by
    by_cases h : live = 0
    · exact ⟨j.succ, h.symm ▸ Fin.succ_ne_zero j⟩
    · exact ⟨0, Ne.symm h⟩
  obtain ⟨ghost, hne⟩ := hg
  have h := U.ghost_count d hd ghost (hconst ghost hne)
  unfold specialCount at h
  rw [U.edgeCount_of_nodes_one hn ghost] at h
  have hout : ghost = U.tree.markedVertex := by
    by_contra ht
    simp only [ht, ite_false, zero_add] at h
    split at h <;> omega
  have hin : ghost = U.secondVertex := by
    by_contra ht
    have ht' : U.tree.markedVertex ≠ U.secondVertex := fun he ↦ ht (hout.trans he)
    simp [hout, ht'] at h
  exact ⟨ghost, live, d ghost, d live, i, hne, hd ghost, hd live, hconst ghost hne,
    hlive, hout.symm, hin.symm, hlc, hclass⟩

private theorem boundary_subset_source (c : Component) : c.boundary ⊆ c.source := by
  cases c with
  | sphere u => exact Set.empty_subset _
  | disc d =>
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, Metric.sphere_subset_closedBall ha, rfl⟩

private theorem constant_component_on_source {v} {d : TrineDisc}
    (hdisc : U.tree.component v = .disc d) (hconst : ¬ d.val.Nonconstant)
    {a b : OnePoint ℂ} (ha : a ∈ (U.tree.component v).source)
    (hb : b ∈ (U.tree.component v).source) :
    (U.tree.component v).toFun a = (U.tree.component v).toFun b := by
  rw [hdisc] at ha hb ⊢
  obtain ⟨z, hz, rfl⟩ := ha
  obtain ⟨w, hw, rfl⟩ := hb
  by_contra h
  exact hconst ⟨⟨z, hz⟩, ⟨w, hw⟩, h⟩

/-- When a stable unary limit is rooted at its output mark, its whole
one-node positive leaf is an actual nullary carrier. Its exact original
node, map, and integral class survive the comparison. -/
theorem actual_nullary_leaf_of_nodes_one
    (hμ : trineRelativeMaslov U.tree.relClass = 2) (hn : U.tree.nodes = 1)
    (hroot : U.tree.markedVertex = 0)
    (output : BackwardEdge trineShearMorseField U.tree.eval (trineShearMorsePoint 0)) :
    ∃ (j : Fin U.tree.nodes) (i : Fin 3) (r : TriangleNullaryCarrier.Raw (trineDiagonalBasis i)),
      U.tree.component j.succ = .disc r.disc.map ∧
      (U.tree.flag (.inr j) : OnePoint ℂ) = ((r.disc.mark 0 : ℂ) : OnePoint ℂ) ∧
      U.tree.relClass = trineDiagonalBasis i ∧
      (Quotient.mk _ r : TriangleNullaryCarrier.ClassFibre (trineDiagonalBasis i)) =
        Quotient.mk _ (normalizedRaw i) := by
  obtain ⟨ghost, live, g, d, i, hne, hg, hd, hconst, _, hm, _, hclass, htotal⟩ :=
    U.marks_on_ghost_of_nodes_one hμ hn
  have hg0 : ghost = 0 := hm.symm.trans hroot
  have hl0 : live ≠ 0 := fun h ↦ hne (hg0.trans h.symm)
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hl0
  have hp : U.tree.parent j = ghost := (U.parent_eq_root_of_nodes_one hn j).trans hg0.symm
  have hdisc : U.tree.component j.succ = .disc d := hj.symm ▸ hd
  let parentFlag := (U.tree.flag (.inl j) : OnePoint ℂ)
  let rootMark := (U.tree.mark : OnePoint ℂ)
  have hparent : parentFlag ∈ (U.tree.component ghost).source := hp ▸ (U.tree.flag (.inl j)).property
  have hmark : rootMark ∈ (U.tree.component ghost).source :=
    hm ▸ boundary_subset_source _ U.tree.mark.property
  have hnode : (U.tree.component (U.tree.parent j)).toFun parentFlag = U.tree.eval.val := by
    change (U.tree.component (U.tree.parent j)).toFun parentFlag =
      (U.tree.component U.tree.markedVertex).toFun rootMark
    rw [hp, hm]
    exact U.constant_component_on_source hg hconst hparent hmark
  have heval : U.tree.eval = Incidence.axialBasePoint := by
    have h := Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
      isPreconnected_Iic output (Iic_mem_atBot 0))
    rw [unstableSet_minimum, mem_singleton_iff, trineShearMorsePoint_zero] at h
    exact h
  have hb := U.tree.disc_attaches_at_boundary j (hdisc.symm ▸ boundary_nonempty d)
  have hb' := FirstUnaryStableTree.Tree.boundary_mem_of_disc hdisc hb
  let m := FirstUnaryStableTree.Tree.boundaryPoint hb'
  have hm' : ((m : ℂ) : OnePoint ℂ) = U.tree.flag (.inr j) :=
    FirstUnaryStableTree.Tree.coe_boundaryPoint hb'
  let a : OneMarkedDisc (trineDiagonalBasis i) :=
    ⟨d, hclass, ⟨fun _ ↦ m, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  have ha : a.map.val.eval (a.mark 0) = Incidence.axialBasePoint := by
    apply Subtype.ext
    change d.val m = Incidence.axialBasePoint.val
    calc
      _ = (U.tree.component j.succ).toFun (U.tree.flag (.inr j)) :=
        (FirstUnaryStableTree.Tree.toFun_eq_disc hdisc (m : ℂ)).symm.trans (congrArg _ hm')
      _ = (U.tree.component (U.tree.parent j)).toFun parentFlag := (U.tree.node_eq j).symm
      _ = U.tree.eval.val := hnode
      _ = _ := congrArg Subtype.val heval
  let r := TriangleNullaryCarrier.Raw.attach a ha
  refine ⟨j, i, r, hdisc, hm'.symm, htotal, ?_⟩
  let := triangleClassFibreUnique i Incidence.axialBasePoint
  exact (classEquivDisc _).injective (Subsingleton.elim _ _)

end TwoMarkedStableDisc

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
