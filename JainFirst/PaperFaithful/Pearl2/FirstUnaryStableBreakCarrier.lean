module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryStableTree
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryBreaks
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryStrings
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryStableTree
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBreaks
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBoundaryTree

/-!
# The stable first-entry carrier with complete outer Morse breaks

The actual fixed-structure disc-and-sphere tree is allowed to attach its outer
rays at intermediate critical points. A finite chain of nonconstant complete
Morse trajectories connects these limits to the prescribed ends.
-/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped BigOperators Classical ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryStableBreakCarrier

open FirstUnaryCarrier MorseCarriers
open FirstUnaryBoundaryTree (EdgeFlag edgeVertex flagCount)
open FirstUnaryStableTree (Component NativeTree energy_eq_relativeArea)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- A finite descending chain of actual complete gradient trajectories. Each nontrivial
segment has distinct critical ends, so there are no artificial constant break levels. -/
inductive Chain : Fin 4 → Fin 4 → Type
  | stay (i : Fin 4) : Chain i i
  | step {i j k : Fin 4} (hne : i ≠ j)
      (trajectory : CompleteTrajectory trineShearMorseField
        (trineShearMorsePoint i) (trineShearMorsePoint j)) (remaining : Chain j k) : Chain i k

namespace Chain

theorem end_le_start {i j : Fin 4} : Chain i j → j.val ≤ i.val
  | .stay _ => le_rfl
  | .step h trajectory remaining => (end_le_start remaining).trans
      (FirstUnaryBreaks.critical_lt_of_trajectory h trajectory).le

theorem eq_stay {i : Fin 4} (c : Chain i i) : c = .stay i := by
  cases c with
  | stay => rfl
  | step h trajectory remaining =>
    exact ((not_lt_of_ge remaining.end_le_start)
      (FirstUnaryBreaks.critical_lt_of_trajectory h trajectory)).elim

end Chain

/-- A stable native holomorphic tree with both physical outer marks, half-rays at
their actual endpoints, and complete descending trajectories outside those rays. -/
structure Tree where
  tree : NativeTree
  inputVertex : Fin (tree.nodes + 1)
  inputMark : (tree.component inputVertex).boundary
  input_distinct_flags : ∀ e : EdgeFlag tree.nodes,
    edgeVertex tree.parent e = inputVertex → (tree.flag e : OnePoint ℂ) ≠ inputMark
  marks_distinct : tree.markedVertex = inputVertex → (tree.mark : OnePoint ℂ) ≠ inputMark
  stable : ∀ v, (∃ x, ∀ z ∈ (tree.component v).source, (tree.component v).toFun z = x) →
    3 ≤ (if v = tree.markedVertex then 1 else 0) + (if v = inputVertex then 1 else 0) +
      ∑ e : EdgeFlag tree.nodes,
        if edgeVertex tree.parent e = v then
          if (tree.component v).boundary.Nonempty ∧
            (tree.flag e : OnePoint ℂ) ∉ (tree.component v).boundary then 2 else 1
        else 0
  outputCritical : Fin 4
  inputCritical : Fin 4
  output : BackwardEdge trineShearMorseField tree.eval (trineShearMorsePoint outputCritical)
  input : ForwardEdge trineShearMorseField
    ⟨(tree.component inputVertex).toFun inputMark,
      (tree.component inputVertex).eval_mem inputMark.property⟩ (trineShearMorsePoint inputCritical)
  before : Chain 0 outputCritical
  after : Chain inputCritical 1

namespace Tree

variable (U : Tree)

@[expose] def inputEval : TrineLevel :=
  ⟨(U.tree.component U.inputVertex).toFun U.inputMark,
    (U.tree.component U.inputVertex).eval_mem U.inputMark.property⟩

theorem outputCritical_eq : U.outputCritical = 0 := by
  apply Fin.ext
  have h := U.before.end_le_start
  omega

theorem one_le_inputCritical : 1 ≤ U.inputCritical.val := U.after.end_le_start

private def outputAtMinimum : BackwardEdge trineShearMorseField U.tree.eval (trineShearMorsePoint 0) :=
  U.outputCritical_eq ▸ U.output

private theorem ends_ne : U.tree.eval ≠ U.inputEval := by
  have hu : U.tree.eval ∈ trineShearMorseField_adapted.flow.unstableSet (trineShearMorsePoint 0) :=
    Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
      isPreconnected_Iic U.outputAtMinimum (Iic_mem_atBot 0))
  have hs : U.inputEval ∈ trineShearMorseField_adapted.flow.stableSet
      (trineShearMorsePoint U.inputCritical) :=
    Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
      isPreconnected_Ici U.input (Ici_mem_atTop 0))
  rw [unstableSet_minimum, mem_singleton_iff] at hu
  intro h
  rw [← h, hu] at hs
  have hstay : trineShearMorsePoint 0 ∈ trineShearMorseField_adapted.flow.stableSet
      (trineShearMorsePoint 0) :=
    Flow.self_mem_stableSet_iff.2 (fun t ↦ trineShearMorseField_adapted.flow_apply_of_mfderiv_eq_zero
      (trineShearMorsePoint_critical 0) t)
  have hpoints : trineShearMorsePoint 0 ≠ trineShearMorsePoint U.inputCritical := by
    intro he
    have hi := congrArg (manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) trineShearMorseFunction) he
    rw [trineShearMorsePoint_index, trineShearMorsePoint_index] at hi
    have hk := U.one_le_inputCritical
    omega
  exact Set.disjoint_left.mp (Flow.disjoint_stableSet hpoints) hstay hs

private theorem no_sphere (hμ : trineRelativeMaslov U.tree.relClass = 2) :
    ∀ v u, U.tree.component v ≠ .sphere u := by
  let T := U.tree
  let sphereVertices := (Finset.univ : Finset (Fin (T.nodes + 1))).filter
    (fun v ↦ ∃ u, T.component v = .sphere u)
  have henergy : T.energy trineProductForm ≤ 2 * Real.pi := by
    rw [energy_eq_relativeArea, trineRelativeArea_eq_pi_mul_maslov, hμ]
    norm_num [mul_comm]
  intro v₀ u₀ hv₀
  have hS : sphereVertices.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, hv₀⟩⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image sphereVertices Fin.val hS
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
        have hnb : (T.component k.succ).boundary.Nonempty :=
          h.symm ▸ FirstUnaryStableTree.boundary_nonempty d
        have hp := (T.boundary_iff k).2 (T.disc_attaches_at_boundary k hnb)
        rw [hk, hb] at hp
        exact hp.elim
    have hm : k.succ ∈ sphereVertices := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hks⟩
    have hlt : v.val < k.succ.val := hk ▸ T.parent_lt k
    exact (not_lt_of_ge (hmax k.succ hm)) hlt
  have not_marked (w : Fin (T.nodes + 1)) (hw : (T.component w).boundary.Nonempty) : v ≠ w := by
    intro h
    rw [← h, hb] at hw
    exact hw.ne_empty rfl
  have hout := not_marked T.markedVertex ⟨T.mark.val, T.mark.property⟩
  have hin := not_marked U.inputVertex ⟨U.inputMark.val, U.inputMark.property⟩
  have hconst : ∃ x, ∀ z ∈ (T.component v).source, (T.component v).toFun z = x := by
    rw [hu]
    exact ⟨u.val OnePoint.infty, fun z _ ↦
      FirstUnaryStableTree.sphere_constant_of_energy_le T henergy hu z _⟩
  have hstable := U.stable v hconst
  change 3 ≤ (if v = T.markedVertex then 1 else 0) + (if v = U.inputVertex then 1 else 0) +
    ∑ e : EdgeFlag T.nodes,
      if edgeVertex T.parent e = v then
        if (T.component v).boundary.Nonempty ∧
          (T.flag e : OnePoint ℂ) ∉ (T.component v).boundary then 2 else 1
      else 0 at hstable
  have hEmpty : ¬ (T.component v).boundary.Nonempty := by simp [hb]
  simp only [hout, hin, ite_false, zero_add, hEmpty, false_and] at hstable
  have hflag : flagCount (edgeVertex T.parent) v = 1 := by
    unfold flagCount
    rw [Finset.sum_eq_single (Sum.inr j)]
    · simp [edgeVertex, hj]
    · intro e _ he
      cases e with
      | inl k => simp [edgeVertex, hleaf k]
      | inr k =>
        have hneq : k.succ ≠ v := fun h ↦ he (congrArg Sum.inr (Fin.succ_injective _ (h.trans hj.symm)))
        simp [edgeVertex, hneq]
    · simp
  change 3 ≤ flagCount (edgeVertex T.parent) v at hstable
  omega

private theorem exists_disc (hμ : trineRelativeMaslov U.tree.relClass = 2) :
    ∀ v, ∃ d : TrineDisc, U.tree.component v = .disc d := by
  intro v
  cases h : U.tree.component v with
  | disc d => exact ⟨d, rfl⟩
  | sphere u => exact (U.no_sphere hμ v u h).elim

private theorem flag_mem_boundary (d : Fin (U.tree.nodes + 1) → TrineDisc)
    (hd : ∀ v, U.tree.component v = .disc (d v)) (e : EdgeFlag U.tree.nodes) :
    (U.tree.flag e : OnePoint ℂ) ∈ (U.tree.component (edgeVertex U.tree.parent e)).boundary := by
  have h (j : Fin U.tree.nodes) := U.tree.disc_attaches_at_boundary j
    ((hd j.succ).symm ▸ FirstUnaryStableTree.boundary_nonempty (d j.succ))
  rcases e with j | j
  · exact (U.tree.boundary_iff j).2 (h j)
  · exact h j

private theorem const_on_component {c : Component} {d : TrineDisc} (hd : c = .disc d)
    (hnc : ¬ d.val.Nonconstant) : ∃ x, ∀ z ∈ c.source, c.toFun z = x := by
  rw [hd]
  refine ⟨d.val 0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  by_contra hz0
  exact hnc ⟨⟨z, hz⟩, ⟨0, Metric.mem_closedBall_self zero_le_one⟩, hz0⟩

private theorem boundary_subset_source (c : Component) : c.boundary ⊆ c.source := by
  cases c with
  | disc d =>
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, Metric.sphere_subset_closedBall hz, rfl⟩
  | sphere u => exact Set.empty_subset _

private def specialCount (v : Fin (U.tree.nodes + 1)) : ℕ :=
  (if v = U.tree.markedVertex then 1 else 0) + (if v = U.inputVertex then 1 else 0) +
    flagCount (edgeVertex U.tree.parent) v

private theorem sum_specialCount : ∑ v, U.specialCount v = 2 * U.tree.nodes + 2 := by
  simp [specialCount, Finset.sum_add_distrib, FirstUnaryBoundaryTree.sum_flagCount, Nat.two_mul]
  omega

private theorem specialCount_of_constant (d : Fin (U.tree.nodes + 1) → TrineDisc)
    (hd : ∀ v, U.tree.component v = .disc (d v)) (v : Fin (U.tree.nodes + 1))
    (hnc : ¬ (d v).val.Nonconstant) : 3 ≤ U.specialCount v := by
  have h := U.stable v (const_on_component (hd v) hnc)
  have hflags : (∑ e : EdgeFlag U.tree.nodes,
      if edgeVertex U.tree.parent e = v then
        if (U.tree.component v).boundary.Nonempty ∧
          (U.tree.flag e : OnePoint ℂ) ∉ (U.tree.component v).boundary then 2 else 1
      else 0) = flagCount (edgeVertex U.tree.parent) v := by
    unfold flagCount
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : edgeVertex U.tree.parent e = v
    · have hb := U.flag_mem_boundary d hd e
      rw [he] at hb
      simp [he, hb]
    · simp [he]
  rw [hflags] at h
  exact h

private theorem one_le_edge_flags (hn : 0 < U.tree.nodes) (v : Fin (U.tree.nodes + 1)) :
    1 ≤ flagCount (edgeVertex U.tree.parent) v := by
  refine Fin.cases ?_ (fun j ↦ FirstUnaryBoundaryTree.one_le_flagCount (Sum.inr j) rfl) v
  let j : Fin U.tree.nodes := ⟨0, hn⟩
  have hp : U.tree.parent j = 0 := by
    apply Fin.ext
    have ht : (U.tree.parent j).val < 1 := U.tree.parent_lt j
    simpa only [Fin.val_zero] using Nat.lt_one_iff.mp ht
  exact FirstUnaryBoundaryTree.one_le_flagCount (Sum.inl j) hp

/-- The stable native tree still reduces to one disc when the outer trajectories
are allowed to break through arbitrary labelled critical points. -/
theorem nodes_eq_zero (hμ : trineRelativeMaslov U.tree.relClass = 2) : U.tree.nodes = 0 := by
  let d (v : Fin (U.tree.nodes + 1)) := (U.exists_disc hμ v).choose
  have hd (v : Fin (U.tree.nodes + 1)) : U.tree.component v = .disc (d v) :=
    (U.exists_disc hμ v).choose_spec
  have hc : (∑ v, (d v).val.relClass) = U.tree.relClass := by
    unfold MarkedDiscTree.relClass
    apply Finset.sum_congr rfl
    intro v _
    rw [hd]
    rfl
  obtain ⟨live, _, _, _, hghost⟩ := triangleDiscFamily_maslovTwo_unique_nonconstant d (hc.symm ▸ hμ)
  by_contra hn
  have hn' := Nat.pos_of_ne_zero hn
  have hf := U.one_le_edge_flags hn' live
  have hRest : 3 * U.tree.nodes ≤
      ∑ v ∈ (Finset.univ : Finset (Fin (U.tree.nodes + 1))).erase live, U.specialCount v := by
    calc
      _ = ∑ _v ∈ (Finset.univ : Finset (Fin (U.tree.nodes + 1))).erase live, (3 : ℕ) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ live)]
        simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun v hv ↦
        U.specialCount_of_constant d hd v (hghost v (Finset.ne_of_mem_erase hv))
  have hsplit := Finset.sum_erase_add (s := Finset.univ) U.specialCount (Finset.mem_univ live)
  rw [U.sum_specialCount] at hsplit
  have hCost : 1 ≤ U.specialCount live := by unfold specialCount; omega
  have hn1 : U.tree.nodes = 1 := by omega
  have hMax : U.specialCount live ≤ 1 := by omega
  have hOut : U.tree.markedVertex ≠ live := by
    intro he
    have hbound : 2 ≤ U.specialCount live := by
      unfold specialCount
      rw [ite_eq_left he.symm]
      omega
    omega
  have hIn : U.inputVertex ≠ live := by
    intro he
    have hbound : 2 ≤ U.specialCount live := by
      unfold specialCount
      rw [ite_eq_left he.symm]
      omega
    omega
  have hVertex : U.tree.markedVertex = U.inputVertex := by
    apply Fin.ext
    have ho : U.tree.markedVertex.val ≠ live.val := fun he ↦ hOut (Fin.ext he)
    have hi : U.inputVertex.val ≠ live.val := fun he ↦ hIn (Fin.ext he)
    have hO := U.tree.markedVertex.isLt
    have hI := U.inputVertex.isLt
    have hL := live.isLt
    omega
  obtain ⟨x, hx⟩ := const_on_component (hd U.tree.markedVertex) (hghost _ hOut)
  have hInSource : U.inputMark.val ∈ (U.tree.component U.tree.markedVertex).source :=
    (congrArg (fun v ↦ (U.tree.component v).source) hVertex).symm ▸
      boundary_subset_source _ U.inputMark.property
  apply U.ends_ne
  apply Subtype.ext
  calc
    _ = x := hx _ (boundary_subset_source _ U.tree.mark.property)
    _ = (U.tree.component U.tree.markedVertex).toFun U.inputMark := (hx _ hInSource).symm
    _ = _ := congrArg (fun v ↦ (U.tree.component v).toFun U.inputMark) hVertex

private theorem exists_two_marked_disc (hμ : trineRelativeMaslov U.tree.relClass = 2) :
    ∃ d : TwoMarkedDisc U.tree.relClass,
      markedEval d 0 = U.tree.eval ∧ markedEval d 1 = U.inputEval := by
  let d := (U.exists_disc hμ 0).choose
  have hd : U.tree.component 0 = .disc d := (U.exists_disc hμ 0).choose_spec
  have hnodes := U.nodes_eq_zero hμ
  have hr (v : Fin (U.tree.nodes + 1)) : v = 0 := by
    apply Fin.ext
    have hv := v.isLt
    omega
  have hclass : d.val.relClass = U.tree.relClass := by
    have hs : (Finset.univ : Finset (Fin (U.tree.nodes + 1))) = {0} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ 0, fun v _ ↦ hr v⟩
    rw [MarkedDiscTree.relClass, hs, Finset.sum_singleton, hd]
    rfl
  have hout := (congrArg U.tree.component (hr U.tree.markedVertex)).trans hd
  have hin := (congrArg U.tree.component (hr U.inputVertex)).trans hd
  let first := FirstUnaryStableTree.Tree.boundaryPoint
    (FirstUnaryStableTree.Tree.boundary_mem_of_disc hout U.tree.mark.property)
  let second := FirstUnaryStableTree.Tree.boundaryPoint
    (FirstUnaryStableTree.Tree.boundary_mem_of_disc hin U.inputMark.property)
  have hfirst : (first.val : OnePoint ℂ) = U.tree.mark :=
    FirstUnaryStableTree.Tree.coe_boundaryPoint _
  have hsecond : (second.val : OnePoint ℂ) = U.inputMark :=
    FirstUnaryStableTree.Tree.coe_boundaryPoint _
  have hne : first ≠ second := by
    intro h
    apply U.marks_distinct ((hr _).trans (hr _).symm)
    exact hfirst.symm.trans ((congrArg (fun p : discBoundary ↦ (p.val : OnePoint ℂ)) h).trans hsecond)
  let mark : Fin 2 → discBoundary := Fin.cases first (fun _ ↦ second)
  have hmark : Injective mark := by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hne h).elim
    · exact (hne h.symm).elim
    · rfl
  let marked : TwoMarkedDisc U.tree.relClass := ⟨d, hclass, ⟨mark, hmark⟩⟩
  refine ⟨marked, Subtype.ext ?_, Subtype.ext ?_⟩
  · exact (FirstUnaryStableTree.Tree.toFun_eq_disc hout _).symm.trans (congrArg _ hfirst)
  · exact (FirstUnaryStableTree.Tree.toFun_eq_disc hin _).symm.trans (congrArg _ hsecond)

/-- The second ray reaches the prescribed index-one endpoint directly. Higher
possible intermediate critical points are excluded by the literal axial boundary. -/
theorem inputCritical_eq (hμ : trineRelativeMaslov U.tree.relClass = 2) : U.inputCritical = 1 := by
  obtain ⟨d, hfirst, hsecond⟩ := U.exists_two_marked_disc hμ
  have hle := FirstUnaryBreaks.marked_eval_limit_le_one d hμ
    (hfirst.symm ▸ U.outputAtMinimum) U.inputCritical (hsecond.symm ▸ U.input)
  apply Fin.ext
  have hge := U.one_le_inputCritical
  omega

/-- Collapse only the break labels. The native tree, ordered marks and all their
attachment equations are carried over literally. -/
def collapse (hμ : trineRelativeMaslov U.tree.relClass = 2) : FirstUnaryStableTree.Tree :=
  ⟨U.tree, U.inputVertex, U.inputMark, U.input_distinct_flags, U.marks_distinct,
    U.stable, U.outputAtMinimum, U.inputCritical_eq hμ ▸ U.input⟩

private theorem curve_transport_limit {s : Set ℝ} {hzero : 0 ∈ s} {F : Filter ℝ} {p : TrineLevel}
    {i j : Fin 4} (h : i = j)
    (u : HalfTrajectory trineShearMorseField s hzero F p (trineShearMorsePoint i)) :
    (h ▸ u : HalfTrajectory trineShearMorseField s hzero F p (trineShearMorsePoint j)).curve =
      u.curve := by
  subst j
  rfl

theorem collapse_rays (hμ : trineRelativeMaslov U.tree.relClass = 2) :
    (U.collapse hμ).output.curve = U.output.curve ∧ (U.collapse hμ).input.curve = U.input.curve :=
  ⟨curve_transport_limit U.outputCritical_eq U.output,
    curve_transport_limit (U.inputCritical_eq hμ) U.input⟩

end Tree

/-- Permit breaks in an unbroken stable configuration by taking the empty chains at both ends. -/
@[expose] def ofUnbroken (U : FirstUnaryStableTree.Tree) : Tree :=
  ⟨U.tree, U.inputVertex, U.inputMark, U.input_distinct_flags, U.marks_distinct,
    U.stable, 0, 1, U.output, U.input, .stay 0, .stay 1⟩

theorem collapse_ofUnbroken (U : FirstUnaryStableTree.Tree)
    (hμ : trineRelativeMaslov U.tree.relClass = 2) : (ofUnbroken U).collapse hμ = U := by
  cases U
  rfl

theorem ofUnbroken_collapse (U : Tree) (hμ : trineRelativeMaslov U.tree.relClass = 2) :
    ofUnbroken (U.collapse hμ) = U := by
  have hleft := U.outputCritical_eq
  have hright := U.inputCritical_eq hμ
  obtain ⟨T, v, m, hflags, hmarks, hstable, i, j, out, input, before, after⟩ := U
  change i = 0 at hleft
  change j = 1 at hright
  subst i
  subst j
  have hb := before.eq_stay
  have ha := after.eq_stay
  subst before
  subst after
  rfl

abbrev ClassTree (B : IntegralTrineRelativeSecondHomology) := {U : Tree // U.tree.relClass = B}

/-- Exact inverse maps on parametrized configurations. Both complete break chains
are empty after the geometric reduction. -/
def classTreeEquiv {B : IntegralTrineRelativeSecondHomology} (hμ : trineRelativeMaslov B = 2) :
    ClassTree B ≃ FirstUnaryStableTree.ClassTree B where
  toFun U := ⟨U.val.collapse (U.property.symm ▸ hμ), U.property⟩
  invFun U := ⟨ofUnbroken U.val, U.property⟩
  left_inv U := Subtype.ext (ofUnbroken_collapse U.val (U.property.symm ▸ hμ))
  right_inv U := Subtype.ext (collapse_ofUnbroken U.val (U.property.symm ▸ hμ))

/-- The physical source equivalence after the entire branch has reduced to one disc.
The native quotient here uses the usual disc automorphisms with preserved rays. -/
def reparametrization {B : IntegralTrineRelativeSecondHomology} (hμ : trineRelativeMaslov B = 2) :
    Setoid (ClassTree B) :=
  (FirstUnaryStableTree.ClassTree.reparametrization hμ).comap (classTreeEquiv hμ)

theorem reparametrization_iff {B : IntegralTrineRelativeSecondHomology} (hμ : trineRelativeMaslov B = 2)
    (U V : ClassTree B) :
    reparametrization hμ U V ↔
      (FirstUnaryStableTree.ClassTree.recoverRaw hμ (classTreeEquiv hμ U)).disc.Reparametrized
        (FirstUnaryStableTree.ClassTree.recoverRaw hμ (classTreeEquiv hμ V)).disc ∧
      U.val.output.curve = V.val.output.curve ∧ U.val.input.curve = V.val.input.curve := by
  change FirstUnaryStableTree.ClassTree.reparametrization hμ (classTreeEquiv hμ U)
    (classTreeEquiv hμ V) ↔ _
  rw [FirstUnaryStableTree.ClassTree.reparametrization_iff]
  have hr (W : ClassTree B) : (classTreeEquiv hμ W).val.output.curve = W.val.output.curve ∧
      (classTreeEquiv hμ W).val.input.curve = W.val.input.curve :=
    W.val.collapse_rays (W.property.symm ▸ hμ)
  simp only [(hr U).1, (hr U).2, (hr V).1, (hr V).2]

abbrev ClassFibre {B : IntegralTrineRelativeSecondHomology} (hμ : trineRelativeMaslov B = 2) :=
  Quotient (reparametrization hμ)

def classEquivStable {B : IntegralTrineRelativeSecondHomology} (hμ : trineRelativeMaslov B = 2) :
    ClassFibre hμ ≃ FirstUnaryStableTree.ClassFibre hμ :=
  Quotient.congr (classTreeEquiv hμ) (fun _ _ ↦ Iff.rfl)

abbrev Fibre := Σ B : {B : IntegralTrineRelativeSecondHomology // trineRelativeMaslov B = 2},
  ClassFibre B.property

/-- The same actual one-disc quotient before applying the diagonal class classification. -/
def equivRaw : Fibre ≃ AllMaslovTwoFibre :=
  Equiv.sigmaCongrRight fun B ↦ (classEquivStable B.property).trans
    (FirstUnaryStableTree.classEquivRaw B.property)

/-- The stable and potentially broken source and the unbroken strings identify by
their actual one-disc configurations. -/
def equivUnbrokenStrings : Fibre ≃ FirstUnaryStrings.Fibre :=
  equivRaw.trans FirstUnaryStrings.equivRaw.symm

theorem equivUnbrokenStrings_relClass (U : Fibre) :
    (equivUnbrokenStrings U).2.val.relClass = U.1.val := by
  have h := FirstUnaryStrings.equivRaw_relClass (equivUnbrokenStrings U)
  change _ = (FirstUnaryStrings.equivRaw (FirstUnaryStrings.equivRaw.symm (equivRaw U))).1.val at h
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- Exhaustive fixed-structure first-entry incidence with any finite chain of actual
outer breaks allowed in the source. -/
def equivIncidence : Fibre ≃ Σ i : Fin 3, Incidence.TwoMarkedIncidenceFibre i :=
  equivRaw.trans allMaslovTwoEquivIncidence

theorem equivIncidence_relClass (U : Fibre) :
    U.1.val = trineDiagonalBasis (equivIncidence U).1 :=
  allMaslovTwoEquivIncidence_class (equivRaw U)

theorem card_fibre : Nat.card Fibre = 3 :=
  (Nat.card_congr (Equiv.sigmaCongrRight fun B ↦ classEquivStable B.property)).trans
    FirstUnaryStableTree.card_fibre

end JainFirst.PaperFaithful.Pearl2.FirstUnaryStableBreakCarrier
