module

public import JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.Floer.Polygon
import Mathlib.Logic.Relation

/-!
# Contracting any set of sewn edges

The surviving edges retain their original order. A vertex fibre is the
connected component of the removed-edge subgraph. The input bijection is
built by the ordered one-edge splice at every contraction.
-/

public noncomputable section

open Function Set Relation
open scoped BigOperators

namespace JainFirst.NativeInterface.V2.DomainTree

open EdgeContraction

variable {O : Type}

/-- One parent-child join along an edge that is sewn at this corner. -/
def removedJoin (T : DomainTree O) (keep : Set (Fin T.edges))
    (v w : Fin (T.edges + 1)) : Prop :=
  ∃ e, e ∉ keep ∧ v = T.parent e ∧ w = e.succ

/-- Unoriented connectivity using the sewn edges only. -/
abbrev CollapsedConnected (T : DomainTree O) (keep : Set (Fin T.edges)) :=
  EqvGen (T.removedJoin keep)

/-- An input survives when no removed edge consumes that flag. -/
def keepsInput (T : DomainTree O) (keep : Set (Fin T.edges)) (x : T.InputFlag) : Prop :=
  ∀ e, e ∉ keep → T.nodalInput e ≠ x

abbrev KeptInput (T : DomainTree O) (keep : Set (Fin T.edges)) := {x : T.InputFlag // T.keepsInput keep x}

/-- Retaining an edge also retains its parent input flag. -/
def keptNodalInput {T : DomainTree O} (hT : T.Valid) {keep : Set (Fin T.edges)}
    (e : ↥keep) : T.KeptInput keep :=
  ⟨T.nodalInput e.val, fun _ hf h ↦ hf (nodalInput_injective hT h ▸ e.property)⟩

/-- A contraction records the actual quotient vertices, the ordered source flags,
and the identification of every retained node. -/
structure EdgeSetContraction (T : DomainTree O) (hT : T.Valid) (keep : Set (Fin T.edges)) where
  tree : DomainTree O
  valid : tree.Valid
  retained : Fin tree.edges ≃ ↥keep
  vertex : Fin (T.edges + 1) → Fin (tree.edges + 1)
  origin : Fin (tree.edges + 1) → Fin (T.edges + 1)
  origin_strictMono : StrictMono origin
  origin_zero : origin 0 = 0
  origin_succ : ∀ e, origin e.succ = (retained e).val.succ
  vertex_origin : ∀ v, vertex (origin v) = v
  parent : ∀ e, vertex (T.parent (retained e).val) = tree.parent e
  fibre : ∀ v w, vertex v = vertex w ↔ T.CollapsedConnected keep v w
  inputs : T.KeptInput keep ≃ tree.InputFlag
  input_vertex : ∀ x, (inputs x).1 = vertex x.val.1
  input_nodal : ∀ e, inputs (keptNodalInput hT (retained e)) = tree.nodalInput e
  input_labels : ∀ x, tree.inputLabels (inputs x) = T.inputLabels x.val
  input_order : ∀ x y, x.val.1 = y.val.1 → x.val.2.val < y.val.2.val →
    (inputs x).2.val < (inputs y).2.val
  output_labels : ∀ v, tree.outputLabels v = T.outputLabels (origin v)
  parent_arity : (∑ v, tree.arity v) - tree.edges = (∑ v, T.arity v) - T.edges

private theorem eq_of_eqvGen {α β : Type*} {r : α → α → Prop} (f : α → β)
    (hr : ∀ x y, r x y → f x = f y) {x y : α} (h : EqvGen r x y) : f x = f y := by
  induction h with
  | rel x y h => exact hr x y h
  | refl x => rfl
  | symm x y _ h => exact h.symm
  | trans x y z _ _ h₁ h₂ => exact h₁.trans h₂

private theorem eqvGen_of_steps {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hr : ∀ x y, r x y → EqvGen s (f x) (f y)) {x y : α} (h : EqvGen r x y) :
    EqvGen s (f x) (f y) := by
  induction h with
  | rel x y h => exact hr x y h
  | refl x => exact EqvGen.refl _
  | symm x y _ h => exact EqvGen.symm _ _ h
  | trans x y z _ _ h₁ h₂ => exact EqvGen.trans _ _ _ h₁ h₂

private def identityContraction (T : DomainTree O) (hT : T.Valid) (keep : Set (Fin T.edges))
    (hall : ∀ e, e ∈ keep) : EdgeSetContraction T hT keep where
  tree := T
  valid := hT
  retained := (Equiv.subtypeUnivEquiv hall).symm
  vertex := id
  origin := id
  origin_strictMono := strictMono_id
  origin_zero := rfl
  origin_succ _ := rfl
  vertex_origin _ := rfl
  parent _ := rfl
  fibre v w := by
    constructor
    · intro h
      change v = w at h
      subst w
      exact EqvGen.refl _
    · apply eq_of_eqvGen id
      intro x y h
      obtain ⟨e, he, _, _⟩ := h
      exact (he (hall e)).elim
  inputs := Equiv.subtypeUnivEquiv fun _ e he ↦ (he (hall e)).elim
  input_vertex _ := rfl
  input_nodal _ := rfl
  input_labels _ := rfl
  input_order _ _ _ h := h
  output_labels _ := rfl
  parent_arity := rfl

private def surviveOneEquiv {T : DomainTree O} (a : Fin T.edges) :
    T.KeptInput {e | e ≠ a} ≃ T.SurvivingInput a :=
  Equiv.subtypeEquivRight fun x ↦ by
    constructor
    · intro h
      exact (h a (by simp)).symm
    · intro h e he
      have hEq : e = a := by by_contra hne; exact he hne
      subst e
      exact h.symm

private theorem spliceParentIndex_strictMono {s c : ℕ} (hc : 1 ≤ c) :
    StrictMono (spliceParentIndex s c) := by
  intro a b hab
  unfold spliceParentIndex
  split_ifs <;> omega

private theorem contractInput_order {T : DomainTree O} (hT : T.Valid) (a : Fin T.edges)
    (x y : T.SurvivingInput a) (hv : x.val.1 = y.val.1) (hi : x.val.2.val < y.val.2.val) :
    (contractInput hT a x).2.val < (contractInput hT a y).2.val := by
  by_cases hc : x.val.1 = a.succ
  · rw [contractInput_slot_child hT a x hc, contractInput_slot_child hT a y (hv.symm.trans hc)]
    omega
  · by_cases hp : x.val.1 = T.parent a
    · rw [contractInput_slot_parent hT a x hp, contractInput_slot_parent hT a y (hv.symm.trans hp)]
      exact (spliceParentIndex_strictMono (childArity_pos hT a)) hi
    · rw [contractInput_slot_other hT a x hc hp, contractInput_slot_other hT a y
        (fun h ↦ hc (hv.trans h)) (fun h ↦ hp (hv.trans h))]
      exact hi

private theorem contractVertex_fibre {T : DomainTree O} (hT : T.Valid) (a : Fin T.edges)
    (v w : Fin (T.edges + 1)) :
    contractVertex hT a v = contractVertex hT a w ↔ T.CollapsedConnected {e | e ≠ a} v w := by
  constructor
  · intro h
    rcases (contractVertex_eq_iff hT a v w).mp h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact EqvGen.refl _
    · exact EqvGen.rel _ _ ⟨a, by simp, rfl, rfl⟩
    · exact EqvGen.symm _ _ (EqvGen.rel _ _ ⟨a, by simp, rfl, rfl⟩)
  · apply eq_of_eqvGen (contractVertex hT a)
    intro x y h
    obtain ⟨e, he, rfl, rfl⟩ := h
    have heq : e = a := by by_contra hne; exact he hne
    subst e
    exact (contractVertex_eq_iff hT a _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- The checked one-edge construction, with all source identifications. -/
def singleEdgeContraction {T : DomainTree O} (hT : T.Valid) (a : Fin T.edges)
    (merged : Domain (mergedArity a)) : EdgeSetContraction T hT {e | e ≠ a} where
  tree := contractEdge hT a merged
  valid := contractEdge_valid hT a merged
  retained := retainedEdges a
  vertex := contractVertex hT a
  origin v := (retainedVertices a v).val
  origin_strictMono := retainedVertices_strictMono a
  origin_zero := retainedVertices_zero a
  origin_succ := retainedVertices_succ a
  vertex_origin := contractVertex_retainedVertices hT a
  parent e := (contractEdge_parent hT a merged e).symm
  fibre := contractVertex_fibre hT a
  inputs := (surviveOneEquiv a).trans (contractInputEquiv hT a)
  input_vertex x := contractInput_vertex hT a (surviveOneEquiv a x)
  input_nodal e := (contractEdge_nodalInput hT a merged e).symm
  input_labels x := contractEdge_inputLabels hT a merged (surviveOneEquiv a x)
  input_order x y := contractInput_order hT a (surviveOneEquiv a x) (surviveOneEquiv a y)
  output_labels := contractEdge_outputLabels hT a merged
  parent_arity := contractEdge_parent_arity hT a merged

namespace EdgeSetContraction

variable {T : DomainTree O} {hT : T.Valid} {step keep : Set (Fin T.edges)}

/-- The final retained set, expressed in the edges of the intermediate tree. -/
abbrev pullbackKeep (A : EdgeSetContraction T hT step) (keep : Set (Fin T.edges)) :
    Set (Fin A.tree.edges) := {e | (A.retained e).val ∈ keep}

theorem vertex_child (A : EdgeSetContraction T hT step) (e : Fin A.tree.edges) :
    A.vertex (A.retained e).val.succ = e.succ :=
  (congrArg A.vertex (A.origin_succ e)).symm.trans (A.vertex_origin e.succ)

theorem vertex_surjective (A : EdgeSetContraction T hT step) : Surjective A.vertex :=
  fun v ↦ ⟨A.origin v, A.vertex_origin v⟩

theorem vertex_zero (A : EdgeSetContraction T hT step) : A.vertex 0 = 0 := by
  simpa only [A.origin_zero] using A.vertex_origin 0

theorem retained_strictMono (A : EdgeSetContraction T hT step) :
    StrictMono (fun e ↦ (A.retained e).val) := by
  intro e f h
  have h' := A.origin_strictMono (Fin.succ_lt_succ_iff.mpr h)
  simpa only [A.origin_succ, Fin.succ_lt_succ_iff] using h'

private def restrictRetained (A : EdgeSetContraction T hT step) (hsub : keep ⊆ step) :
    ↥(A.pullbackKeep keep) ≃ ↥keep :=
  Equiv.ofBijective (fun e ↦ ⟨(A.retained e.val).val, e.property⟩) (by
    constructor
    · intro e f h
      apply Subtype.ext
      apply A.retained.injective
      exact Subtype.ext (congrArg (fun x : ↥keep ↦ x.val) h)
    · intro e
      obtain ⟨f, hf⟩ := A.retained.surjective ⟨e.val, hsub e.property⟩
      have hv : (A.retained f).val = e.val := congrArg Subtype.val hf
      have hmem : (A.retained f).val ∈ keep := hv.symm ▸ e.property
      exact ⟨⟨f, hmem⟩, Subtype.ext hv⟩)

private def liftKeptInput (hsub : keep ⊆ step) (x : T.KeptInput keep) : T.KeptInput step :=
  ⟨x.val, fun e he ↦ x.property e (fun hk ↦ he (hsub hk))⟩

private def restrictInputMap (A : EdgeSetContraction T hT step) (hsub : keep ⊆ step)
    (x : T.KeptInput keep) : A.tree.KeptInput (A.pullbackKeep keep) := by
  refine ⟨A.inputs (liftKeptInput hsub x), ?_⟩
  intro e he hEq
  have hOrig := A.inputs.injective ((A.input_nodal e).trans hEq)
  exact x.property (A.retained e).val he (congrArg Subtype.val hOrig)

private def restrictInputs (A : EdgeSetContraction T hT step) (hsub : keep ⊆ step) :
    T.KeptInput keep ≃ A.tree.KeptInput (A.pullbackKeep keep) :=
  Equiv.ofBijective (restrictInputMap A hsub) (by
    constructor
    · intro x y h
      have hOrig : liftKeptInput hsub x = liftKeptInput hsub y :=
        A.inputs.injective (congrArg Subtype.val h)
      exact Subtype.ext (congrArg (fun z : T.KeptInput step ↦ z.val) hOrig)
    · intro y
      obtain ⟨x, hx⟩ := A.inputs.surjective y.val
      have hk : T.keepsInput keep x.val := by
        intro e he hEq
        by_cases hs : e ∈ step
        · obtain ⟨f, hf⟩ := A.retained.surjective ⟨e, hs⟩
          have hv : (A.retained f).val = e := congrArg Subtype.val hf
          have hfnot : f ∉ A.pullbackKeep keep := fun h ↦ he (hv ▸ h)
          have hOrig : keptNodalInput hT (A.retained f) = x :=
            Subtype.ext ((congrArg T.nodalInput hv).trans hEq)
          exact y.property f hfnot ((A.input_nodal f).symm.trans ((congrArg A.inputs hOrig).trans hx))
        · exact x.property e hs hEq
      refine ⟨⟨x.val, hk⟩, Subtype.ext ?_⟩
      exact hx)

private theorem compose_fibre (A : EdgeSetContraction T hT step) (hsub : keep ⊆ step)
    (B : EdgeSetContraction A.tree A.valid (A.pullbackKeep keep)) (v w : Fin (T.edges + 1)) :
    B.vertex (A.vertex v) = B.vertex (A.vertex w) ↔ T.CollapsedConnected keep v w := by
  have hmon : T.CollapsedConnected step ≤ T.CollapsedConnected keep :=
    EqvGen.mono fun _ _ h ↦ by
      obtain ⟨e, he, hx, hy⟩ := h
      exact ⟨e, fun hk ↦ he (hsub hk), hx, hy⟩
  have hrepBack (x : Fin (T.edges + 1)) : T.CollapsedConnected keep x (A.origin (A.vertex x)) :=
    hmon _ _ ((A.fibre _ _).mp (A.vertex_origin _).symm)
  constructor
  · intro h
    have hsmall := (B.fibre _ _).mp h
    have hlarge := eqvGen_of_steps A.origin (s := T.removedJoin keep) (fun _ _ hf ↦ by
      obtain ⟨f, hremoved, rfl, rfl⟩ := hf
      let e := (A.retained f).val
      have hd : T.CollapsedConnected keep (T.parent e) e.succ :=
        EqvGen.rel _ _ ⟨e, hremoved, rfl, rfl⟩
      have hleft : T.CollapsedConnected keep (A.origin (A.tree.parent f)) (T.parent e) :=
        hmon _ _ ((A.fibre _ _).mp ((A.vertex_origin _).trans (A.parent f).symm))
      have hright : T.CollapsedConnected keep e.succ (A.origin f.succ) :=
        hmon _ _ ((A.fibre _ _).mp ((A.vertex_child f).trans (A.vertex_origin _).symm))
      exact EqvGen.trans _ _ _ hleft (EqvGen.trans _ _ _ hd hright)) hsmall
    exact EqvGen.trans _ _ _ (hrepBack v)
      (EqvGen.trans _ _ _ hlarge (EqvGen.symm _ _ (hrepBack w)))
  · apply eq_of_eqvGen (B.vertex ∘ A.vertex)
    intro x y h
    obtain ⟨e, he, rfl, rfl⟩ := h
    by_cases hs : e ∈ step
    · obtain ⟨f, hf⟩ := A.retained.surjective ⟨e, hs⟩
      have hv : (A.retained f).val = e := congrArg Subtype.val hf
      have hn : f ∉ A.pullbackKeep keep := fun hk ↦ he (hv ▸ hk)
      have hparent : A.vertex (T.parent e) = A.tree.parent f :=
        (congrArg (A.vertex ∘ T.parent) hv).symm.trans (A.parent f)
      have hchild : A.vertex e.succ = f.succ :=
        (congrArg (fun j ↦ A.vertex j.succ) hv).symm.trans (A.vertex_child f)
      change B.vertex (A.vertex (T.parent e)) = B.vertex (A.vertex e.succ)
      rw [hparent, hchild]
      exact (B.fibre _ _).mpr (EqvGen.rel _ _ ⟨f, hn, rfl, rfl⟩)
    · exact congrArg B.vertex ((A.fibre _ _).mpr (EqvGen.rel _ _ ⟨e, hs, rfl, rfl⟩))

/-- Compose genuine contractions by restricting the original edge and flag equivalences. -/
def compose (A : EdgeSetContraction T hT step) (hsub : keep ⊆ step)
    (B : EdgeSetContraction A.tree A.valid (A.pullbackKeep keep)) : EdgeSetContraction T hT keep where
  tree := B.tree
  valid := B.valid
  retained := B.retained.trans (restrictRetained A hsub)
  vertex := B.vertex ∘ A.vertex
  origin := A.origin ∘ B.origin
  origin_strictMono := A.origin_strictMono.comp B.origin_strictMono
  origin_zero := by
    change A.origin (B.origin 0) = 0
    rw [B.origin_zero, A.origin_zero]
  origin_succ e := by
    change A.origin (B.origin e.succ) = (A.retained (B.retained e).val).val.succ
    rw [B.origin_succ, A.origin_succ]
  vertex_origin v := by
    change B.vertex (A.vertex (A.origin (B.origin v))) = v
    rw [A.vertex_origin, B.vertex_origin]
  parent e := by
    change B.vertex (A.vertex (T.parent (A.retained (B.retained e).val).val)) = B.tree.parent e
    rw [A.parent, B.parent]
  fibre := compose_fibre A hsub B
  inputs := (restrictInputs A hsub).trans B.inputs
  input_vertex x := by
    change (B.inputs (restrictInputs A hsub x)).1 = B.vertex (A.vertex x.val.1)
    rw [B.input_vertex]
    exact congrArg B.vertex (A.input_vertex (liftKeptInput hsub x))
  input_nodal e := by
    let old := (B.retained.trans (restrictRetained A hsub)) e
    have h : restrictInputs A hsub (keptNodalInput hT old) =
        keptNodalInput A.valid (B.retained e) := by
      apply Subtype.ext
      exact A.input_nodal (B.retained e).val
    change B.inputs (restrictInputs A hsub (keptNodalInput hT old)) = B.tree.nodalInput e
    rw [h, B.input_nodal]
  input_labels x := (B.input_labels (restrictInputs A hsub x)).trans
    (A.input_labels (liftKeptInput hsub x))
  input_order x y hv hs := by
    have hVert : (restrictInputs A hsub x).val.1 = (restrictInputs A hsub y).val.1 := by
      change (A.inputs (liftKeptInput hsub x)).1 = (A.inputs (liftKeptInput hsub y)).1
      rw [A.input_vertex, A.input_vertex]
      exact congrArg A.vertex hv
    exact B.input_order (restrictInputs A hsub x) (restrictInputs A hsub y) hVert
      (A.input_order (liftKeptInput hsub x) (liftKeptInput hsub y) hv hs)
  output_labels v := (B.output_labels v).trans (A.output_labels (B.origin v))
  parent_arity := B.parent_arity.trans A.parent_arity

theorem edges_eq_card (A : EdgeSetContraction T hT keep) : A.tree.edges = Nat.card ↥keep := by
  simpa only [Nat.card_fin] using Nat.card_congr A.retained

private theorem input_external_iff (A : EdgeSetContraction T hT keep) (x : T.KeptInput keep) :
    A.inputs x ∉ range A.tree.nodalInput ↔ x.val ∉ range T.nodalInput := by
  constructor
  · intro hnew hold
    obtain ⟨e, he⟩ := hold
    have hkeep : e ∈ keep := by
      by_contra h
      exact x.property e h he
    obtain ⟨f, hf⟩ := A.retained.surjective ⟨e, hkeep⟩
    have hval : (A.retained f).val = e := congrArg Subtype.val hf
    have hx : keptNodalInput hT (A.retained f) = x :=
      Subtype.ext ((congrArg T.nodalInput hval).trans he)
    exact hnew ⟨f, (A.input_nodal f).symm.trans (congrArg A.inputs hx)⟩
  · intro hold hnew
    obtain ⟨f, hf⟩ := hnew
    have he := A.inputs.injective ((A.input_nodal f).trans hf)
    exact hold ⟨(A.retained f).val, congrArg Subtype.val he⟩

private def externalAsKept (T : DomainTree O) (keep : Set (Fin T.edges)) :
    T.ExternalInput ≃ {x : T.KeptInput keep // x.val ∉ range T.nodalInput} where
  toFun x := ⟨⟨x.val, fun e _ h ↦ x.property ⟨e, h⟩⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Each external input is the same original flag after the sequence of splices. -/
def externalInputs (A : EdgeSetContraction T hT keep) : T.ExternalInput ≃ A.tree.ExternalInput :=
  (externalAsKept T keep).trans (A.inputs.subtypeEquiv (fun x ↦ (A.input_external_iff x).symm))

theorem externalInput_labels (A : EdgeSetContraction T hT keep) (x : T.ExternalInput) :
    A.tree.inputLabels (A.externalInputs x).val = T.inputLabels x.val :=
  A.input_labels (externalAsKept T keep x).val

theorem externalInput_order (A : EdgeSetContraction T hT keep) (x y : T.ExternalInput)
    (hv : x.val.1 = y.val.1) (hi : x.val.2.val < y.val.2.val) :
    (A.externalInputs x).val.2.val < (A.externalInputs y).val.2.val :=
  A.input_order (externalAsKept T keep x).val (externalAsKept T keep y).val hv hi

private def finFibreEquiv {V : Type*} (arity : V → ℕ) (v : V) :
    {x : Σ u, Fin (arity u) // x.1 = v} ≃ Fin (arity v) where
  toFun x := Fin.cast (congrArg arity x.property) x.val.2
  invFun i := ⟨⟨v, i⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨w, i⟩, h⟩
    change w = v at h
    subst w
    rfl
  right_inv _ := rfl

/-- The actual ordered slots of a merged component enumerate the surviving
original flags in its fibre. -/
def fibreInputs (A : EdgeSetContraction T hT keep) (v : Fin (A.tree.edges + 1)) :
    {x : T.KeptInput keep // A.vertex x.val.1 = v} ≃ Fin (A.tree.arity v) :=
  (A.inputs.subtypeEquiv (fun x ↦ by rw [A.input_vertex])).trans (finFibreEquiv A.tree.arity v)

theorem fibreInput_index (A : EdgeSetContraction T hT keep) (v : Fin (A.tree.edges + 1))
    (x : {x : T.KeptInput keep // A.vertex x.val.1 = v}) :
    (A.fibreInputs v x).val = (A.inputs x.val).2.val := by rfl

theorem fibreInput_order (A : EdgeSetContraction T hT keep) (v : Fin (A.tree.edges + 1))
    (x y : {x : T.KeptInput keep // A.vertex x.val.1 = v})
    (hv : x.val.val.1 = y.val.val.1) (hi : x.val.val.2.val < y.val.val.2.val) :
    A.fibreInputs v x < A.fibreInputs v y := by
  change (A.fibreInputs v x).val < (A.fibreInputs v y).val
  rw [A.fibreInput_index, A.fibreInput_index]
  exact A.input_order x.val y.val hv hi

theorem fibreInput_labels (A : EdgeSetContraction T hT keep) (v : Fin (A.tree.edges + 1))
    (i : Fin (A.tree.arity v)) :
    T.inputLabels (((A.fibreInputs v).symm i).val.val) = A.tree.inputLabels ⟨v, i⟩ := by
  let x := (A.fibreInputs v).symm i
  have h₁ : (A.inputs x.val).1 = v := (A.input_vertex x.val).trans x.property
  have h₂ : (A.inputs x.val).2.val = i.val := (A.fibreInput_index v x).symm.trans
    (congrArg Fin.val ((A.fibreInputs v).apply_symm_apply i))
  have h : A.inputs x.val = ⟨v, i⟩ := dependentFin_ext A.tree.arity h₁ h₂
  exact (A.input_labels x.val).symm.trans (congrArg A.tree.inputLabels h)

private theorem fibreInput_flag (A : EdgeSetContraction T hT keep) (v : Fin (A.tree.edges + 1))
    (x : {x : T.KeptInput keep // A.vertex x.val.1 = v}) :
    A.inputs x.val = ⟨v, A.fibreInputs v x⟩ :=
  dependentFin_ext A.tree.arity ((A.input_vertex x.val).trans x.property)
    (A.fibreInput_index v x).symm

private def externalFibreAsKept (A : EdgeSetContraction T hT keep) (v : Fin (A.tree.edges + 1)) :
    {x : T.ExternalInput // A.vertex x.val.1 = v} ≃
      {x : {y : T.KeptInput keep // A.vertex y.val.1 = v} // x.val.val ∉ range T.nodalInput} where
  toFun x := ⟨⟨(externalAsKept T keep x.val).val, x.property⟩, x.val.property⟩
  invFun x := ⟨⟨x.val.val.val, x.property⟩, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Original external flags in a fibre are indexed by the actual ordered external slots. -/
def fibreExternalInputs (A : EdgeSetContraction T hT keep) (v : Fin (A.tree.edges + 1)) :
    {x : T.ExternalInput // A.vertex x.val.1 = v} ≃
      {i : Fin (A.tree.arity v) // (⟨v, i⟩ : A.tree.InputFlag) ∉ range A.tree.nodalInput} :=
  (externalFibreAsKept A v).trans ((A.fibreInputs v).subtypeEquiv fun x ↦ by
    rw [← A.fibreInput_flag v x]
    exact (A.input_external_iff x.val).symm)

theorem fibreExternalInput_labels (A : EdgeSetContraction T hT keep) (v : Fin (A.tree.edges + 1))
    (i : {i : Fin (A.tree.arity v) // (⟨v, i⟩ : A.tree.InputFlag) ∉ range A.tree.nodalInput}) :
    T.inputLabels (((A.fibreExternalInputs v).symm i).val.val) = A.tree.inputLabels ⟨v, i.val⟩ := by
  exact A.fibreInput_labels v i.val

theorem arity_eq_fibreInput_card (A : EdgeSetContraction T hT keep) (v : Fin (A.tree.edges + 1)) :
    A.tree.arity v = Nat.card {x : T.KeptInput keep // A.vertex x.val.1 = v} := by
  simpa only [Nat.card_fin] using (Nat.card_congr (A.fibreInputs v)).symm

/-- Install chosen conformal domains after the combinatorial contraction. -/
def withDomains (A : EdgeSetContraction T hT keep) (d : ∀ v, Domain (A.tree.arity v)) :
    EdgeSetContraction T hT keep :=
  { A with tree := { A.tree with domain := d } }

/-- Install new domains only in fibres containing a sewn edge. -/
def withMergedDomains (A : EdgeSetContraction T hT keep)
    (d : ∀ v, (∃ e, e ∉ keep ∧ A.vertex (T.parent e) = v) → Domain (A.tree.arity v)) :
    EdgeSetContraction T hT keep := by
  classical
  exact A.withDomains fun v ↦
    if h : ∃ e, e ∉ keep ∧ A.vertex (T.parent e) = v then d v h else A.tree.domain v

end EdgeSetContraction

private def equallySpacedDomain (n : ℕ) : Domain n where
  angle i := (i.val : ℝ) * (Real.pi / (n + 1))
  angle_nonneg i := mul_nonneg (Nat.cast_nonneg _) (div_nonneg Real.pi_pos.le (by positivity))
  angle_lt i := by
    have hi : (i.val : ℝ) < (n + 1 : ℝ) := by exact_mod_cast i.isLt
    have hpos : 0 < (n + 1 : ℝ) := by positivity
    have hpi : (i.val : ℝ) * (Real.pi / (n + 1)) < Real.pi := calc
      _ < (n + 1 : ℝ) * (Real.pi / (n + 1)) := mul_lt_mul_of_pos_right hi (div_pos Real.pi_pos hpos)
      _ = Real.pi := mul_div_cancel₀ _ hpos.ne'
    linarith [Real.pi_pos]
  ordered := by
    intro i j h
    have hi : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (show i.val < j.val from h)
    exact mul_lt_mul_of_pos_right hi (div_pos Real.pi_pos (by positivity))

private def contractBounded : (n : ℕ) → (T : DomainTree O) → (hT : T.Valid) →
    (keep : Set (Fin T.edges)) → T.edges ≤ n → EdgeSetContraction T hT keep
  | 0, T, hT, keep, hb => identityContraction T hT keep fun e ↦ by have := e.isLt; omega
  | n + 1, T, hT, keep, hb => by
    classical
    by_cases hall : ∀ e, e ∈ keep
    · exact identityContraction T hT keep hall
    · let missing := Finset.univ.filter (fun e : Fin T.edges ↦ e ∉ keep)
      have hmissing : missing.Nonempty := by
        obtain ⟨e, he⟩ := not_forall.mp hall
        exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
      let a := missing.min' hmissing
      have ha : a ∉ keep := (Finset.mem_filter.1 (Finset.min'_mem missing hmissing)).2
      let first := singleEdgeContraction hT a (equallySpacedDomain (mergedArity a))
      have hsub : keep ⊆ {e | e ≠ a} := fun _ he hEq ↦ ha (hEq ▸ he)
      have hn : first.tree.edges ≤ n := by
        change T.edges - 1 ≤ n
        omega
      exact first.compose hsub (contractBounded n first.tree first.valid (first.pullbackKeep keep) hn)

/-- Contract precisely the edges outside `keep`, using the least remaining sewn
edge at each step. Angles may be installed afterwards using `withMergedDomains`. -/
def contractEdgeSet (T : DomainTree O) (hT : T.Valid) (keep : Set (Fin T.edges)) :
    EdgeSetContraction T hT keep := contractBounded T.edges T hT keep le_rfl

/-- The combinatorial corner retains the actual zero sewing coordinates. -/
def contractCorner (T : DomainTree O) (hT : T.Valid) {b : ℕ} (p : SewingParameters T.edges b) :
    EdgeSetContraction T hT {e | p.1 e = 0} := contractEdgeSet T hT {e | p.1 e = 0}

theorem contractCorner_edges {T : DomainTree O} (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) :
    (contractCorner T hT p).tree.edges = Nat.card {e : Fin T.edges // p.1 e = 0} :=
  (contractCorner T hT p).edges_eq_card

theorem contractCorner_fibre {T : DomainTree O} (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) (v w : Fin (T.edges + 1)) :
    (contractCorner T hT p).vertex v = (contractCorner T hT p).vertex w ↔
      EqvGen (fun x y ↦ ∃ e : Fin T.edges, 0 < p.1 e ∧ x = T.parent e ∧ y = e.succ) v w := by
  rw [(contractCorner T hT p).fibre]
  let R (x y : Fin (T.edges + 1)) := ∃ e : Fin T.edges, 0 < p.1 e ∧ x = T.parent e ∧ y = e.succ
  have h₁ : T.removedJoin {e | p.1 e = 0} ≤ R := by
    intro x y h
    obtain ⟨e, he, hx, hy⟩ := h
    exact ⟨e, lt_of_le_of_ne (hp e) (Ne.symm he), hx, hy⟩
  have h₂ : R ≤ T.removedJoin {e | p.1 e = 0} := by
    intro x y h
    obtain ⟨e, he, hx, hy⟩ := h
    exact ⟨e, he.ne', hx, hy⟩
  exact ⟨EqvGen.mono h₁ v w, EqvGen.mono h₂ v w⟩

end JainFirst.NativeInterface.V2.DomainTree
