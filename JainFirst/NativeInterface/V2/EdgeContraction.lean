module

public import JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.V2.Coherence
import Mathlib.Data.Fin.SuccPred
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Contraction of a single stable domain-tree edge

Retain every edge except the sewn one and identify its child vertex with its parent.
Replace the parent input at the join by the child input list in its original order.
-/

public noncomputable section

open Function Set
open scoped BigOperators

namespace JainFirst.NativeInterface.V2

namespace EdgeContraction

/-- Position of a surviving parent slot after its neighbour has been expanded. -/
def spliceParentIndex (s c t : ℕ) : ℕ := if t < s then t else t + c - 1

/-- The ordered input splice replaces one parent slot by all the child slots. -/
def spliceInput {p c : ℕ} (s : Fin p) (hc : 1 ≤ c) :
    ({t : Fin p // t ≠ s} ⊕ Fin c) → Fin (p + c - 1)
  | .inl t => ⟨spliceParentIndex s.val c t.val.val, by
      have ht := t.val.isLt
      unfold spliceParentIndex
      split <;> omega⟩
  | .inr t => ⟨s.val + t.val, by
      have hs := s.isLt
      have ht := t.isLt
      omega⟩

theorem spliceInput_parent_val {p c : ℕ} (s : Fin p) (hc : 1 ≤ c) (t : {t : Fin p // t ≠ s}) :
    (spliceInput s hc (.inl t)).val = spliceParentIndex s.val c t.val.val := by rfl

theorem spliceInput_child_val {p c : ℕ} (s : Fin p) (hc : 1 ≤ c) (t : Fin c) :
    (spliceInput s hc (.inr t)).val = s.val + t.val := by rfl

theorem spliceInput_bijective {p c : ℕ} (s : Fin p) (hc : 1 ≤ c) :
    Bijective (spliceInput s hc) := by
  constructor
  · intro a b h
    have hv := congrArg Fin.val h
    cases a with
    | inl a =>
        have ha : a.val.val ≠ s.val := fun he ↦ a.property (Fin.ext he)
        cases b with
        | inl b =>
            have hb : b.val.val ≠ s.val := fun he ↦ b.property (Fin.ext he)
            simp only [spliceInput_parent_val, spliceParentIndex] at hv
            apply congrArg Sum.inl
            apply Subtype.ext
            apply Fin.ext
            split_ifs at hv <;> omega
        | inr b =>
            have hb := b.isLt
            simp only [spliceInput_parent_val, spliceInput_child_val, spliceParentIndex] at hv
            split_ifs at hv <;> omega
    | inr a =>
        have ha := a.isLt
        cases b with
        | inl b =>
            have hb : b.val.val ≠ s.val := fun he ↦ b.property (Fin.ext he)
            simp only [spliceInput_parent_val, spliceInput_child_val, spliceParentIndex] at hv
            split_ifs at hv <;> omega
        | inr b =>
            simp only [spliceInput_child_val] at hv
            exact congrArg Sum.inr (Fin.ext (by omega))
  · intro i
    have hs := s.isLt
    have hi := i.isLt
    by_cases hbefore : i.val < s.val
    · let t : Fin p := ⟨i.val, by omega⟩
      refine ⟨.inl ⟨t, fun he ↦ (Nat.ne_of_lt hbefore) (congrArg Fin.val he)⟩, Fin.ext ?_⟩
      simp only [spliceInput_parent_val, t, spliceParentIndex, ite_eq_left hbefore]
    · by_cases hin : i.val < s.val + c
      · let t : Fin c := ⟨i.val - s.val, by omega⟩
        refine ⟨.inr t, Fin.ext ?_⟩
        simp only [spliceInput_child_val, t]
        omega
      · let t : Fin p := ⟨i.val + 1 - c, by omega⟩
        have ht : s.val < t.val := by dsimp [t]; omega
        refine ⟨.inl ⟨t, Fin.ne_of_gt ht⟩, Fin.ext ?_⟩
        simp only [spliceInput_parent_val, spliceParentIndex, ite_eq_right (not_lt_of_ge ht.le), t]
        omega

/-- Every merged input has exactly one surviving source flag. -/
def spliceInputEquiv {p c : ℕ} (s : Fin p) (hc : 1 ≤ c) :
    ({t : Fin p // t ≠ s} ⊕ Fin c) ≃ Fin (p + c - 1) :=
  Equiv.ofBijective (spliceInput s hc) (spliceInput_bijective s hc)

/-- Keep the parent labels through the left seam, then the child interior
labels, and then the remaining parent labels. -/
def spliceLabels {O : Type} {p c : ℕ} (X : Fin (p + 1) → O) (Y : Fin (c + 1) → O)
    (s : Fin p) (hc : 1 ≤ c) (i : Fin (p + c - 1 + 1)) : O :=
  if hleft : i.val ≤ s.val then X ⟨i.val, by have := s.isLt; omega⟩
  else if hmid : i.val < s.val + c then Y ⟨i.val - s.val, by omega⟩
  else X ⟨i.val + 1 - c, by have := i.isLt; omega⟩

private theorem spliceLabels_before {O : Type} {p c : ℕ} (X : Fin (p + 1) → O)
    (Y : Fin (c + 1) → O) (s : Fin p) (hc : 1 ≤ c)
    {i : Fin (p + c - 1 + 1)} {j : Fin (p + 1)} (h : i.val = j.val) (hj : j.val ≤ s.val) :
    spliceLabels X Y s hc i = X j := by
  rw [spliceLabels, dite_eq_left (h.trans_le hj)]
  exact congrArg X (Fin.ext h)

private theorem spliceLabels_after {O : Type} {p c : ℕ} (X : Fin (p + 1) → O)
    (Y : Fin (c + 1) → O) (s : Fin p) (hc : 1 ≤ c)
    {i : Fin (p + c - 1 + 1)} {j : Fin (p + 1)}
    (h : i.val = j.val + c - 1) (hj : s.val < j.val) :
    spliceLabels X Y s hc i = X j := by
  rw [spliceLabels, dite_eq_right (show ¬ i.val ≤ s.val by omega),
    dite_eq_right (show ¬ i.val < s.val + c by omega)]
  apply congrArg X
  apply Fin.ext
  change i.val + 1 - c = j.val
  omega

private theorem spliceLabels_at_child {O : Type} {p c : ℕ} (X : Fin (p + 1) → O)
    (Y : Fin (c + 1) → O) (s : Fin p) (hc : 1 ≤ c)
    (hleft : X s.castSucc = Y 0) (hright : X s.succ = Y (Fin.last c))
    {i : Fin (p + c - 1 + 1)} {j : Fin (c + 1)} (h : i.val = s.val + j.val) :
    spliceLabels X Y s hc i = Y j := by
  by_cases hzero : j = 0
  · subst j
    exact (spliceLabels_before X Y s hc (j := s.castSucc) (by simpa using h) (by simp)).trans hleft
  · by_cases hlast : j = Fin.last c
    · subst j
      refine (spliceLabels_after X Y s hc (j := s.succ) ?_ (by simp)).trans hright
      simp only [Fin.val_succ, Fin.val_last] at h ⊢
      omega
    · have hpos : 0 < j.val := Fin.pos_iff_ne_zero.mpr hzero
      have hj : j.val < c := Fin.lt_last_iff_ne_last.mpr hlast
      rw [spliceLabels, dite_eq_right (show ¬ i.val ≤ s.val by omega),
        dite_eq_left (show i.val < s.val + c by omega)]
      apply congrArg Y
      apply Fin.ext
      change i.val - s.val = j.val
      omega

theorem spliceLabels_zero {O : Type} {p c : ℕ} (X : Fin (p + 1) → O) (Y : Fin (c + 1) → O)
    (s : Fin p) (hc : 1 ≤ c) : spliceLabels X Y s hc 0 = X 0 :=
  spliceLabels_before X Y s hc rfl (Nat.zero_le _)

theorem spliceLabels_last {O : Type} {p c : ℕ} (X : Fin (p + 1) → O) (Y : Fin (c + 1) → O)
    (s : Fin p) (hc : 1 ≤ c) : spliceLabels X Y s hc (Fin.last (p + c - 1)) = X (Fin.last p) :=
  spliceLabels_after X Y s hc rfl s.isLt

theorem spliceLabels_parent_pair {O : Type} {p c : ℕ} (X : Fin (p + 1) → O)
    (Y : Fin (c + 1) → O) (s : Fin p) (hc : 1 ≤ c) (t : {t : Fin p // t ≠ s}) :
    let u := spliceInput s hc (.inl t)
    (spliceLabels X Y s hc u.castSucc, spliceLabels X Y s hc u.succ) =
      (X t.val.castSucc, X t.val.succ) := by
  let u := spliceInput s hc (.inl t)
  have hne : t.val.val ≠ s.val := fun he ↦ t.property (Fin.ext he)
  by_cases hlt : t.val.val < s.val
  · have hu : u.val = t.val.val := by simp only [u, spliceInput_parent_val, spliceParentIndex, ite_eq_left hlt]
    apply Prod.ext
    · exact spliceLabels_before X Y s hc hu hlt.le
    · have h : t.val.succ.val ≤ s.val := by simp only [Fin.val_succ]; omega
      exact spliceLabels_before X Y s hc (i := u.succ) (congrArg (· + 1) hu) h
  · have hgt : s.val < t.val.val := by omega
    have hu : u.val = t.val.val + c - 1 := by
      simp only [u, spliceInput_parent_val, spliceParentIndex, ite_eq_right hlt]
    apply Prod.ext
    · exact spliceLabels_after X Y s hc hu hgt
    · apply spliceLabels_after X Y s hc (i := u.succ) (j := t.val.succ)
      · change u.val + 1 = t.val.val + 1 + c - 1
        rw [hu]
        omega
      · exact hgt.trans_le (Nat.le_succ _)

theorem spliceLabels_child_pair {O : Type} {p c : ℕ} (X : Fin (p + 1) → O)
    (Y : Fin (c + 1) → O) (s : Fin p) (hc : 1 ≤ c)
    (hleft : X s.castSucc = Y 0) (hright : X s.succ = Y (Fin.last c)) (t : Fin c) :
    let u := spliceInput s hc (.inr t)
    (spliceLabels X Y s hc u.castSucc, spliceLabels X Y s hc u.succ) =
      (Y t.castSucc, Y t.succ) := by
  let u := spliceInput s hc (.inr t)
  have hu : u.val = s.val + t.val := rfl
  apply Prod.ext
  · exact spliceLabels_at_child X Y s hc hleft hright hu
  · apply spliceLabels_at_child X Y s hc hleft hright (i := u.succ) (j := t.succ)
    change u.val + 1 = s.val + (t.val + 1)
    rw [hu, Nat.add_assoc]

/-- Splicing the two triangles at the first parent slot gives the four
inherited labels used by the actual one-node sewing chart. -/
theorem spliceLabels_twoTriangles {O : Type} (X Y : Fin 3 → O) :
    spliceLabels X Y (0 : Fin 2) (by decide : 1 ≤ 2) = ![X 0, Y 1, X 1, X 2] := by
  funext i
  fin_cases i <;> rfl

end EdgeContraction

namespace DomainTree

/-- An input flag records its actual vertex and input slot. -/
abbrev InputFlag {O : Type} (T : DomainTree O) := Σ v : Fin (T.edges + 1), Fin (T.arity v)

/-- The node consumes the input recorded by the parent and slot of the edge. -/
def nodalInput {O : Type} (T : DomainTree O) (e : Fin T.edges) : T.InputFlag :=
  ⟨T.parent e, T.slot e⟩

/-- External inputs are precisely the slots unused by nodes. -/
abbrev ExternalInput {O : Type} (T : DomainTree O) := {x : T.InputFlag // x ∉ range T.nodalInput}

/-- Ordered labels on the two sides of an input flag. -/
def inputLabels {O : Type} (T : DomainTree O) (x : T.InputFlag) : O × O :=
  (T.labels x.1 x.2.castSucc, T.labels x.1 x.2.succ)

/-- Ordered labels on the two sides of the output flag. -/
def outputLabels {O : Type} (T : DomainTree O) (v : Fin (T.edges + 1)) : O × O :=
  (T.labels v 0, T.labels v (Fin.last (T.arity v)))

theorem nodalInput_injective {O : Type} {T : DomainTree O} (hT : T.Valid) :
    Injective T.nodalInput := by
  intro e f h
  exact hT.2.2.1 e f (congrArg Sigma.fst h) (congrArg (fun x : T.InputFlag ↦ x.2.val) h)

theorem nodalInput_labels {O : Type} {T : DomainTree O} (hT : T.Valid) (e : Fin T.edges) :
    T.inputLabels (T.nodalInput e) = T.outputLabels e.succ :=
  Prod.ext (hT.2.2.2 e).1 (hT.2.2.2 e).2

private def omitEquiv {m n : ℕ} (h : m + 1 = n) (p : Fin n) :
    Fin m ≃ {i : Fin n // i ≠ p} := by
  subst n
  refine Equiv.ofBijective (fun i ↦ ⟨p.succAbove i, Fin.succAbove_ne _ _⟩) ⟨?_, ?_⟩
  · intro i j he
    exact Fin.succAbove_right_injective (congrArg Subtype.val he)
  · intro i
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq i.property
    exact ⟨j, Subtype.ext hj⟩

private theorem omitEquiv_val {m n : ℕ} (h : m + 1 = n) (p : Fin n) (i : Fin m) :
    (omitEquiv h p i).val.val = if i.val < p.val then i.val else i.val + 1 := by
  subst n
  change (p.succAbove i).val = _
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split <;> rfl

private theorem omitEquiv_strictMono {m n : ℕ} (h : m + 1 = n) (p : Fin n) :
    StrictMono (fun i ↦ (omitEquiv h p i).val) := by
  subst n
  exact Fin.strictMono_succAbove p

private theorem edges_pred_succ {O : Type} {T : DomainTree O} (a : Fin T.edges) :
    T.edges - 1 + 1 = T.edges := by have := a.isLt; omega

/-- Retained edges keep their order and omit the sewn edge. -/
def retainedEdges {O : Type} {T : DomainTree O} (a : Fin T.edges) :
    Fin (T.edges - 1) ≃ {e : Fin T.edges // e ≠ a} :=
  omitEquiv (edges_pred_succ a) a

/-- The surviving vertex representatives omit just the child of the sewn edge. -/
def retainedVertices {O : Type} {T : DomainTree O} (a : Fin T.edges) :
    Fin (T.edges - 1 + 1) ≃ {v : Fin (T.edges + 1) // v ≠ a.succ} :=
  omitEquiv (congrArg (· + 1) (edges_pred_succ a)) a.succ

theorem retainedVertices_strictMono {O : Type} {T : DomainTree O} (a : Fin T.edges) :
    StrictMono (fun v ↦ (retainedVertices a v).val) := omitEquiv_strictMono _ _

theorem retainedVertices_zero {O : Type} {T : DomainTree O} (a : Fin T.edges) :
    (retainedVertices a 0).val = 0 := by
  apply Fin.ext
  rw [retainedVertices, omitEquiv_val]
  simp

theorem retainedVertices_succ {O : Type} {T : DomainTree O} (a : Fin T.edges)
    (e : Fin (T.edges - 1)) : (retainedVertices a e.succ).val = (retainedEdges a e).val.succ := by
  apply Fin.ext
  simp only [retainedVertices, retainedEdges, omitEquiv_val, Fin.val_succ]
  split_ifs <;> omega

private def contractionRepresentative {O : Type} {T : DomainTree O} (hT : T.Valid)
    (a : Fin T.edges) (v : Fin (T.edges + 1)) : {w : Fin (T.edges + 1) // w ≠ a.succ} :=
  if h : v = a.succ then ⟨T.parent a, (hT.2.1 a).ne⟩ else ⟨v, h⟩

/-- Collapse only the sewn edge, sending its child to its parent representative. -/
def contractVertex {O : Type} {T : DomainTree O} (hT : T.Valid) (a : Fin T.edges)
    (v : Fin (T.edges + 1)) : Fin (T.edges - 1 + 1) :=
  (retainedVertices a).symm (contractionRepresentative hT a v)

theorem retainedVertices_contractVertex {O : Type} {T : DomainTree O} (hT : T.Valid)
    (a : Fin T.edges) (v : Fin (T.edges + 1)) :
    (retainedVertices a (contractVertex hT a v)).val = if v = a.succ then T.parent a else v := by
  rw [contractVertex, Equiv.apply_symm_apply]
  unfold contractionRepresentative
  split <;> rfl

theorem contractVertex_retainedVertices {O : Type} {T : DomainTree O} (hT : T.Valid)
    (a : Fin T.edges) (v : Fin (T.edges - 1 + 1)) :
    contractVertex hT a (retainedVertices a v).val = v := by
  apply (retainedVertices a).injective
  apply Subtype.ext
  rw [retainedVertices_contractVertex, ite_eq_right (retainedVertices a v).property]

theorem contractVertex_surjective {O : Type} {T : DomainTree O} (hT : T.Valid) (a : Fin T.edges) :
    Surjective (contractVertex hT a) :=
  fun v ↦ ⟨(retainedVertices a v).val, contractVertex_retainedVertices hT a v⟩

theorem contractVertex_zero {O : Type} {T : DomainTree O} (hT : T.Valid) (a : Fin T.edges) :
    contractVertex hT a 0 = 0 := by
  simpa only [retainedVertices_zero] using contractVertex_retainedVertices hT a 0

theorem contractVertex_eq_iff {O : Type} {T : DomainTree O} (hT : T.Valid) (a : Fin T.edges)
    (v w : Fin (T.edges + 1)) :
    contractVertex hT a v = contractVertex hT a w ↔
      v = w ∨ (v = T.parent a ∧ w = a.succ) ∨ (v = a.succ ∧ w = T.parent a) := by
  have hne := (hT.2.1 a).ne
  have h : contractVertex hT a v = contractVertex hT a w ↔
      (retainedVertices a (contractVertex hT a v)).val =
        (retainedVertices a (contractVertex hT a w)).val := by
    exact ⟨fun he ↦ congrArg (fun i ↦ (retainedVertices a i).val) he,
      fun he ↦ (retainedVertices a).injective (Subtype.ext he)⟩
  rw [h, retainedVertices_contractVertex, retainedVertices_contractVertex]
  by_cases hv : v = a.succ <;> by_cases hw : w = a.succ <;> simp_all [eq_comm]

theorem contractVertex_retained_parent_lt {O : Type} {T : DomainTree O} (hT : T.Valid)
    (a : Fin T.edges) (e : Fin (T.edges - 1)) :
    contractVertex hT a (T.parent (retainedEdges a e).val) < e.succ := by
  apply (retainedVertices_strictMono a).lt_iff_lt.mp
  rw [retainedVertices_contractVertex, retainedVertices_succ]
  have h := hT.2.1 (retainedEdges a e).val
  by_cases hp : T.parent (retainedEdges a e).val = a.succ
  · rw [ite_eq_left hp]
    exact (hT.2.1 a).trans (hp ▸ h)
  · rw [ite_eq_right hp]
    exact h

open EdgeContraction

variable {O : Type} {T : DomainTree O}

/-- If exactly this edge is sewn, the retained edges are the actual zero coordinates. -/
def retainedEdgesAtSingleSmoothing {b : ℕ} (a : Fin T.edges) (p : SewingParameters T.edges b)
    (ha : 0 < p.1 a) (hzero : ∀ e, e ≠ a → p.1 e = 0) :
    Fin (T.edges - 1) ≃ {e : Fin T.edges // p.1 e = 0} :=
  (retainedEdges a).trans (Equiv.subtypeEquivRight
    (fun e ↦ ⟨hzero e, fun hz he ↦ ha.ne' (he ▸ hz)⟩))

/-- The surviving representatives keep their arities except at the merged vertex. -/
@[expose] def mergedArity (a : Fin T.edges) : ℕ := T.arity (T.parent a) + T.arity a.succ - 1

def contractedArity (a : Fin T.edges) (v : Fin (T.edges - 1 + 1)) : ℕ :=
  if (retainedVertices a v).val = T.parent a then mergedArity a
  else T.arity (retainedVertices a v).val

private theorem contractedArity_image_child (hT : T.Valid) (a : Fin T.edges) :
    contractedArity a (contractVertex hT a a.succ) = mergedArity a := by
  rw [contractedArity, retainedVertices_contractVertex, ite_eq_left rfl, ite_eq_left rfl]

private theorem contractedArity_image_parent (hT : T.Valid) (a : Fin T.edges) :
    contractedArity a (contractVertex hT a (T.parent a)) = mergedArity a := by
  rw [contractedArity, retainedVertices_contractVertex, ite_eq_right (hT.2.1 a).ne, ite_eq_left rfl]

private theorem contractedArity_image_other (hT : T.Valid) (a : Fin T.edges)
    {v : Fin (T.edges + 1)} (hc : v ≠ a.succ) (hp : v ≠ T.parent a) :
    contractedArity a (contractVertex hT a v) = T.arity v := by
  rw [contractedArity, retainedVertices_contractVertex, ite_eq_right hc, ite_eq_right hp]

/-- The arities of the actual surviving input fibres before choosing any new conformal domain. -/
abbrev ContractedInput (a : Fin T.edges) := Σ v : Fin (T.edges - 1 + 1), Fin (contractedArity a v)

/-- Every old input survives except for the parent flag consumed by the sewn edge. -/
abbrev SurvivingInput (a : Fin T.edges) := {x : T.InputFlag // x ≠ T.nodalInput a}

private theorem dependentFin_ext {V : Type*} (arity : V → ℕ) {x y : Σ v, Fin (arity v)}
    (hv : x.1 = y.1) (hi : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨v, i⟩
  rcases y with ⟨w, j⟩
  change v = w at hv
  subst w
  exact congrArg (fun k ↦ (⟨v, k⟩ : Σ v, Fin (arity v))) (Fin.ext hi)

private theorem surviving_parentSlot_ne (a : Fin T.edges) (x : SurvivingInput a)
    (hp : x.val.1 = T.parent a) : x.val.2.val ≠ (T.slot a).val := by
  intro he
  exact x.property (dependentFin_ext T.arity hp he)

private def contractedSlotIndex (a : Fin T.edges) (x : T.InputFlag) : ℕ :=
  if x.1 = a.succ then (T.slot a).val + x.2.val
  else if x.1 = T.parent a then spliceParentIndex (T.slot a).val (T.arity a.succ) x.2.val
  else x.2.val

private theorem contractedSlotIndex_lt (hT : T.Valid) (a : Fin T.edges) (x : T.InputFlag) :
    contractedSlotIndex a x < contractedArity a (contractVertex hT a x.1) := by
  have ht := x.2.isLt
  have hs := (T.slot a).isLt
  have hcAr := hT.1 a.succ
  by_cases hc : x.1 = a.succ
  · have htc := ht.trans_le (congrArg T.arity hc).le
    rw [hc, contractedArity_image_child]
    simp only [contractedSlotIndex, ite_eq_left hc, mergedArity]
    omega
  · by_cases hp : x.1 = T.parent a
    · have htp := ht.trans_le (congrArg T.arity hp).le
      rw [hp, contractedArity_image_parent]
      simp only [contractedSlotIndex, ite_eq_right hc, ite_eq_left hp, mergedArity, spliceParentIndex]
      split <;> omega
    · rw [contractedArity_image_other hT a hc hp]
      simpa only [contractedSlotIndex, ite_eq_right hc, ite_eq_right hp] using ht

/-- Transport an actual surviving input flag to its contracted vertex and splice position. -/
def contractInput (hT : T.Valid) (a : Fin T.edges) (x : SurvivingInput a) : ContractedInput a :=
  ⟨contractVertex hT a x.val.1, ⟨contractedSlotIndex a x.val, contractedSlotIndex_lt hT a x.val⟩⟩

theorem contractInput_vertex (hT : T.Valid) (a : Fin T.edges) (x : SurvivingInput a) :
    (contractInput hT a x).1 = contractVertex hT a x.val.1 := by rfl

theorem contractInput_slot_child (hT : T.Valid) (a : Fin T.edges) (x : SurvivingInput a)
    (hx : x.val.1 = a.succ) : (contractInput hT a x).2.val = (T.slot a).val + x.val.2.val := by
  simp only [contractInput, contractedSlotIndex, ite_eq_left hx]

theorem contractInput_slot_parent (hT : T.Valid) (a : Fin T.edges) (x : SurvivingInput a)
    (hx : x.val.1 = T.parent a) :
    (contractInput hT a x).2.val = spliceParentIndex (T.slot a).val (T.arity a.succ) x.val.2.val := by
  have hc : x.val.1 ≠ a.succ := hx ▸ (hT.2.1 a).ne
  simp only [contractInput, contractedSlotIndex, ite_eq_right hc, ite_eq_left hx]

theorem contractInput_slot_other (hT : T.Valid) (a : Fin T.edges) (x : SurvivingInput a)
    (hc : x.val.1 ≠ a.succ) (hp : x.val.1 ≠ T.parent a) :
    (contractInput hT a x).2.val = x.val.2.val := by
  simp only [contractInput, contractedSlotIndex, ite_eq_right hc, ite_eq_right hp]

private theorem contracted_parentIndex_ne_childIndex (hT : T.Valid) (a : Fin T.edges)
    (x y : SurvivingInput a) (hx : x.val.1 = T.parent a) (hy : y.val.1 = a.succ) :
    (contractInput hT a x).2.val ≠ (contractInput hT a y).2.val := by
  have hne := surviving_parentSlot_ne a x hx
  have hylt := y.val.2.isLt.trans_le (congrArg T.arity hy).le
  rw [contractInput_slot_parent hT a x hx, contractInput_slot_child hT a y hy]
  unfold spliceParentIndex
  split <;> omega

private theorem contractInput_injective (hT : T.Valid) (a : Fin T.edges) :
    Injective (contractInput hT a) := by
  intro x y h
  have hvert : contractVertex hT a x.val.1 = contractVertex hT a y.val.1 :=
    congrArg Sigma.fst h
  have hslot := congrArg (fun z : ContractedInput a ↦ z.2.val) h
  rcases (contractVertex_eq_iff hT a _ _).mp hvert with hv | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · apply Subtype.ext
    apply dependentFin_ext T.arity hv
    by_cases hc : x.val.1 = a.succ
    · rw [contractInput_slot_child hT a x hc, contractInput_slot_child hT a y (hv.symm.trans hc)] at hslot
      omega
    · have hyc : y.val.1 ≠ a.succ := fun he ↦ hc (hv.trans he)
      by_cases hp : x.val.1 = T.parent a
      · have hyp := hv.symm.trans hp
        have hx_ne := surviving_parentSlot_ne a x hp
        have hy_ne := surviving_parentSlot_ne a y hyp
        have hcAr := hT.1 a.succ
        rw [contractInput_slot_parent hT a x hp, contractInput_slot_parent hT a y hyp] at hslot
        unfold spliceParentIndex at hslot
        split_ifs at hslot <;> omega
      · exact (contractInput_slot_other hT a x hc hp).symm.trans
          (hslot.trans (contractInput_slot_other hT a y hyc (fun he ↦ hp (hv.trans he))))
  · exact (contracted_parentIndex_ne_childIndex hT a x y hx hy hslot).elim
  · exact (contracted_parentIndex_ne_childIndex hT a y x hy hx hslot.symm).elim

private theorem contractInput_surjective (hT : T.Valid) (a : Fin T.edges) :
    Surjective (contractInput hT a) := by
  intro y
  let v := (retainedVertices a y.1).val
  have hvne : v ≠ a.succ := (retainedVertices a y.1).property
  have hvr : contractVertex hT a v = y.1 := contractVertex_retainedVertices hT a y.1
  by_cases hv : v = T.parent a
  · have ha : contractedArity a y.1 = mergedArity a := ite_eq_left hv
    let u : Fin (mergedArity a) := Fin.cast ha y.2
    have hc : 1 ≤ T.arity a.succ := (by decide : 1 ≤ 2).trans (hT.1 a.succ)
    obtain ⟨t, ht⟩ := (spliceInput_bijective (T.slot a) hc).2 u
    have hpv : contractVertex hT a (T.parent a) = y.1 :=
      (congrArg (contractVertex hT a) hv).symm.trans hvr
    cases t with
    | inl t =>
        let x : T.InputFlag := ⟨T.parent a, t.val⟩
        have hx : x ≠ T.nodalInput a := fun he ↦
          t.property (Fin.ext (congrArg (fun f : T.InputFlag ↦ f.2.val) he))
        let w : SurvivingInput a := ⟨x, hx⟩
        refine ⟨w, dependentFin_ext (contractedArity a) hpv ?_⟩
        rw [contractInput_slot_parent hT a w rfl]
        exact congrArg Fin.val ht
    | inr t =>
        let x : T.InputFlag := ⟨a.succ, t⟩
        have hx : x ≠ T.nodalInput a := fun he ↦ (hT.2.1 a).ne (congrArg Sigma.fst he).symm
        let w : SurvivingInput a := ⟨x, hx⟩
        have hcv : contractVertex hT a a.succ = contractVertex hT a (T.parent a) :=
          (contractVertex_eq_iff hT a _ _).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
        refine ⟨w, dependentFin_ext (contractedArity a) (hcv.trans hpv) ?_⟩
        rw [contractInput_slot_child hT a w rfl]
        exact congrArg Fin.val ht
  · have ha : contractedArity a y.1 = T.arity v := ite_eq_right hv
    let x : T.InputFlag := ⟨v, Fin.cast ha y.2⟩
    have hx : x ≠ T.nodalInput a := fun he ↦ hv (congrArg Sigma.fst he)
    let w : SurvivingInput a := ⟨x, hx⟩
    refine ⟨w, dependentFin_ext (contractedArity a) hvr ?_⟩
    rw [contractInput_slot_other hT a w hvne hv]
    rfl

/-- The splice is a bijection on actual surviving input flags over the whole tree. -/
def contractInputEquiv (hT : T.Valid) (a : Fin T.edges) : SurvivingInput a ≃ ContractedInput a :=
  Equiv.ofBijective (contractInput hT a) ⟨contractInput_injective hT a, contractInput_surjective hT a⟩

private theorem childArity_pos (hT : T.Valid) (a : Fin T.edges) : 1 ≤ T.arity a.succ :=
  (by decide : 1 ≤ 2).trans (hT.1 a.succ)

private def mergedLabels (hT : T.Valid) (a : Fin T.edges) : Fin (mergedArity a + 1) → O :=
  spliceLabels (T.labels (T.parent a)) (T.labels a.succ) (T.slot a) (childArity_pos hT a)

/-- Use the spliced labels at the merger and the original labels at every other vertex. -/
def contractedLabel (hT : T.Valid) (a : Fin T.edges) (v : Fin (T.edges - 1 + 1))
    (i : Fin (contractedArity a v + 1)) : O :=
  if hp : (retainedVertices a v).val = T.parent a then
    mergedLabels hT a (Fin.cast (congrArg (· + 1) (ite_eq_left hp)) i)
  else T.labels (retainedVertices a v).val (Fin.cast (congrArg (· + 1) (ite_eq_right hp)) i)

private theorem contractedLabel_at_merge (hT : T.Valid) (a : Fin T.edges)
    {v : Fin (T.edges - 1 + 1)} (hv : (retainedVertices a v).val = T.parent a)
    {i : Fin (contractedArity a v + 1)} {j : Fin (mergedArity a + 1)} (hij : i.val = j.val) :
    contractedLabel hT a v i = mergedLabels hT a j := by
  rw [contractedLabel, dite_eq_left hv]
  exact congrArg (mergedLabels hT a) (Fin.ext hij)

private theorem contractedLabel_at_copy (hT : T.Valid) (a : Fin T.edges)
    {v : Fin (T.edges - 1 + 1)} {w : Fin (T.edges + 1)}
    (hv : (retainedVertices a v).val = w) (hw : w ≠ T.parent a)
    {i : Fin (contractedArity a v + 1)} {j : Fin (T.arity w + 1)} (hij : i.val = j.val) :
    contractedLabel hT a v i = T.labels w j := by
  subst w
  rw [contractedLabel, dite_eq_right hw]
  exact congrArg (T.labels _) (Fin.ext hij)

private theorem contractedInput_mergedLabels (hT : T.Valid) (a : Fin T.edges)
    {y : ContractedInput a} (hv : (retainedVertices a y.1).val = T.parent a)
    {u : Fin (mergedArity a)} (hu : y.2.val = u.val) :
    (contractedLabel hT a y.1 y.2.castSucc, contractedLabel hT a y.1 y.2.succ) =
      (mergedLabels hT a u.castSucc, mergedLabels hT a u.succ) :=
  Prod.ext (contractedLabel_at_merge hT a hv hu)
    (contractedLabel_at_merge hT a hv (congrArg (· + 1) hu))

private theorem contractedInput_labels_pre (hT : T.Valid) (a : Fin T.edges)
    (x : SurvivingInput a) :
    let y := contractInput hT a x
    (contractedLabel hT a y.1 y.2.castSucc, contractedLabel hT a y.1 y.2.succ) = T.inputLabels x.val := by
  rcases x with ⟨⟨v, i⟩, hx⟩
  let x : SurvivingInput a := ⟨⟨v, i⟩, hx⟩
  let y := contractInput hT a x
  let cpos := childArity_pos hT a
  let s := T.slot a
  change (contractedLabel hT a y.1 y.2.castSucc, contractedLabel hT a y.1 y.2.succ) =
    (T.labels v i.castSucc, T.labels v i.succ)
  by_cases hc : v = a.succ
  · let t : Fin (T.arity a.succ) := Fin.cast (congrArg T.arity hc) i
    let u := spliceInput s cpos (.inr t)
    have hv : (retainedVertices a y.1).val = T.parent a := by
      change (retainedVertices a (contractVertex hT a v)).val = _
      rw [retainedVertices_contractVertex, ite_eq_left hc]
    have hu : y.2.val = u.val := (contractInput_slot_child hT a x hc).trans
      (spliceInput_child_val s cpos t).symm
    calc
      _ = (mergedLabels hT a u.castSucc, mergedLabels hT a u.succ) :=
        contractedInput_mergedLabels hT a hv hu
      _ = (T.labels a.succ t.castSucc, T.labels a.succ t.succ) :=
        spliceLabels_child_pair (T.labels (T.parent a)) (T.labels a.succ) s cpos
          (hT.2.2.2 a).1 (hT.2.2.2 a).2 t
      _ = _ := by subst v; rfl
  · by_cases hp : v = T.parent a
    · let t : Fin (T.arity (T.parent a)) := Fin.cast (congrArg T.arity hp) i
      have ht : t ≠ s := fun he ↦ surviving_parentSlot_ne a x hp (congrArg Fin.val he)
      let u := spliceInput s cpos (.inl ⟨t, ht⟩)
      have hv : (retainedVertices a y.1).val = T.parent a := by
        change (retainedVertices a (contractVertex hT a v)).val = _
        rw [retainedVertices_contractVertex, ite_eq_right hc, hp]
      have hu : y.2.val = u.val := (contractInput_slot_parent hT a x hp).trans
        (spliceInput_parent_val s cpos ⟨t, ht⟩).symm
      calc
        _ = (mergedLabels hT a u.castSucc, mergedLabels hT a u.succ) :=
          contractedInput_mergedLabels hT a hv hu
        _ = (T.labels (T.parent a) t.castSucc, T.labels (T.parent a) t.succ) :=
          spliceLabels_parent_pair (T.labels (T.parent a)) (T.labels a.succ) s cpos ⟨t, ht⟩
        _ = _ := by subst v; rfl
    · have hv : (retainedVertices a y.1).val = v := by
        change (retainedVertices a (contractVertex hT a v)).val = _
        rw [retainedVertices_contractVertex, ite_eq_right hc]
      have hi : y.2.val = i.val := contractInput_slot_other hT a x hc hp
      exact Prod.ext (contractedLabel_at_copy hT a hv hp hi)
        (contractedLabel_at_copy hT a hv hp (congrArg (· + 1) hi))

/-- A retained edge keeps its original parent input prior to the splice. -/
def retainedNodalInput (hT : T.Valid) (a : Fin T.edges) (e : Fin (T.edges - 1)) : SurvivingInput a :=
  ⟨T.nodalInput (retainedEdges a e).val, fun he ↦
    (retainedEdges a e).property (nodalInput_injective hT he)⟩

/-- Use the actual supplied domain at the merger and copy the other domains. -/
def contractedDomain (a : Fin T.edges) (merged : Domain (mergedArity a))
    (v : Fin (T.edges - 1 + 1)) : Domain (contractedArity a v) := by
  by_cases h : (retainedVertices a v).val = T.parent a
  · simpa only [contractedArity, ite_eq_left h] using merged
  · simpa only [contractedArity, ite_eq_right h] using T.domain (retainedVertices a v).val

/-- Contract an arbitrary sewn edge. The merged conformal domain is supplied by the
sewing construction, and every other representative keeps its old domain. -/
@[expose] def contractEdge (hT : T.Valid) (a : Fin T.edges)
    (merged : Domain (mergedArity a)) : DomainTree O where
  edges := T.edges - 1
  arity := contractedArity a
  domain := contractedDomain a merged
  labels := contractedLabel hT a
  parent e := (contractInput hT a (retainedNodalInput hT a e)).1
  slot e := (contractInput hT a (retainedNodalInput hT a e)).2

theorem contractEdge_edges (hT : T.Valid) (a : Fin T.edges) (merged : Domain (mergedArity a)) :
    (contractEdge hT a merged).edges = T.edges - 1 := by rfl

theorem contractEdge_parent (hT : T.Valid) (a : Fin T.edges) (merged : Domain (mergedArity a))
    (e : Fin (T.edges - 1)) :
    (contractEdge hT a merged).parent e = contractVertex hT a (T.parent (retainedEdges a e).val) := by rfl

theorem contractEdge_nodalInput (hT : T.Valid) (a : Fin T.edges) (merged : Domain (mergedArity a))
    (e : Fin (T.edges - 1)) :
    (contractEdge hT a merged).nodalInput e = contractInput hT a (retainedNodalInput hT a e) := by rfl

theorem contractEdge_inputLabels (hT : T.Valid) (a : Fin T.edges) (merged : Domain (mergedArity a))
    (x : SurvivingInput a) :
    (contractEdge hT a merged).inputLabels (contractInput hT a x) = T.inputLabels x.val :=
  contractedInput_labels_pre hT a x

theorem contractEdge_outputLabels (hT : T.Valid) (a : Fin T.edges) (merged : Domain (mergedArity a))
    (v : Fin (T.edges - 1 + 1)) :
    (contractEdge hT a merged).outputLabels v = T.outputLabels (retainedVertices a v).val := by
  by_cases hv : (retainedVertices a v).val = T.parent a
  · rw [congrArg T.outputLabels hv]
    have ha : contractedArity a v = mergedArity a := ite_eq_left hv
    change (contractedLabel hT a v 0, contractedLabel hT a v (Fin.last (contractedArity a v))) =
      (T.labels (T.parent a) 0, T.labels (T.parent a) (Fin.last (T.arity (T.parent a))))
    apply Prod.ext
    · exact (contractedLabel_at_merge hT a hv (j := 0) rfl).trans
        (spliceLabels_zero (T.labels (T.parent a)) (T.labels a.succ) (T.slot a) (childArity_pos hT a))
    · exact (contractedLabel_at_merge hT a hv (i := Fin.last (contractedArity a v))
        (j := Fin.last (mergedArity a)) ha).trans
        (spliceLabels_last (T.labels (T.parent a)) (T.labels a.succ) (T.slot a) (childArity_pos hT a))
  · have ha : contractedArity a v = T.arity (retainedVertices a v).val := ite_eq_right hv
    exact Prod.ext (contractedLabel_at_copy hT a rfl hv (i := 0) (j := 0) rfl)
      (contractedLabel_at_copy hT a rfl hv (i := Fin.last (contractedArity a v)) (j := Fin.last _) ha)

theorem contractEdge_label_at_mergedIndex (hT : T.Valid) (a : Fin T.edges)
    (merged : Domain (mergedArity a)) {v : Fin (T.edges - 1 + 1)}
    (hv : (retainedVertices a v).val = T.parent a)
    {i : Fin (contractedArity a v + 1)} {j : Fin (mergedArity a + 1)} (hij : i.val = j.val) :
    (contractEdge hT a merged).labels v i =
      spliceLabels (T.labels (T.parent a)) (T.labels a.succ) (T.slot a)
        (by have h := hT.1 a.succ; omega) j :=
  contractedLabel_at_merge hT a hv hij

/-- Stability, rootedness, uniqueness of the nodal flags and both brane labels
survive adjoining the merged conformal domain. -/
theorem contractEdge_valid (hT : T.Valid) (a : Fin T.edges) (merged : Domain (mergedArity a)) :
    (contractEdge hT a merged).Valid := by
  let U := contractEdge hT a merged
  refine ⟨?_, fun e ↦ contractVertex_retained_parent_lt hT a e, ?_, ?_⟩
  · intro v
    change 2 ≤ contractedArity a v
    unfold contractedArity
    split
    · unfold mergedArity
      have hp := hT.1 (T.parent a)
      have hc := hT.1 a.succ
      omega
    · exact hT.1 _
  · intro e f he hf
    have hnew : U.nodalInput e = U.nodalInput f := dependentFin_ext U.arity he hf
    have hslot : contractInput hT a (retainedNodalInput hT a e) =
        contractInput hT a (retainedNodalInput hT a f) := hnew
    have hold : T.nodalInput (retainedEdges a e).val = T.nodalInput (retainedEdges a f).val :=
      congrArg Subtype.val (contractInput_injective hT a hslot)
    exact (retainedEdges a).injective (Subtype.ext (nodalInput_injective hT hold))
  · intro e
    have hinput := contractEdge_inputLabels hT a merged (retainedNodalInput hT a e)
    have houtput := (contractEdge_outputLabels hT a merged e.succ).trans
      (congrArg T.outputLabels (retainedVertices_succ a e))
    have hpair : U.inputLabels (U.nodalInput e) = U.outputLabels e.succ :=
      hinput.trans ((nodalInput_labels hT (retainedEdges a e).val).trans houtput.symm)
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

private theorem contractInput_external_iff (hT : T.Valid) (a : Fin T.edges)
    (merged : Domain (mergedArity a)) (x : SurvivingInput a) :
    contractInput hT a x ∉ range (contractEdge hT a merged).nodalInput ↔ x.val ∉ range T.nodalInput := by
  constructor
  · intro hx he
    obtain ⟨e, he⟩ := he
    have hne : e ≠ a := fun heq ↦ x.property (he.symm.trans (congrArg T.nodalInput heq))
    obtain ⟨e', he'⟩ := (retainedEdges a).surjective ⟨e, hne⟩
    have hr : (retainedNodalInput hT a e') = x := by
      apply Subtype.ext
      exact (congrArg (fun u ↦ T.nodalInput u.val) he').trans he
    exact hx ⟨e', (contractEdge_nodalInput hT a merged e').trans
      (congrArg (contractInput hT a) hr)⟩
  · intro hx he
    obtain ⟨e, he⟩ := he
    have heq : contractInput hT a (retainedNodalInput hT a e) = contractInput hT a x := he
    have hold := contractInput_injective hT a heq
    exact hx ⟨(retainedEdges a e).val, congrArg Subtype.val hold⟩

private def contractExternalInput (hT : T.Valid) (a : Fin T.edges)
    (merged : Domain (mergedArity a)) (x : T.ExternalInput) : (contractEdge hT a merged).ExternalInput :=
  let x' : SurvivingInput a := ⟨x.val, fun he ↦ x.property ⟨a, he.symm⟩⟩
  ⟨contractInput hT a x', (contractInput_external_iff hT a merged x').2 x.property⟩

/-- All external inputs retain their exact flags, with changed positions given by the splice. -/
def contractExternalInputEquiv (hT : T.Valid) (a : Fin T.edges) (merged : Domain (mergedArity a)) :
    T.ExternalInput ≃ (contractEdge hT a merged).ExternalInput :=
  Equiv.ofBijective (contractExternalInput hT a merged) <| by
    constructor
    · intro x y h
      apply Subtype.ext
      exact congrArg (fun z : SurvivingInput a ↦ z.val)
        (contractInput_injective hT a (congrArg Subtype.val h))
    · intro y
      obtain ⟨x, hx⟩ := contractInput_surjective hT a y.val
      have hnx : x.val ∉ range T.nodalInput := (contractInput_external_iff hT a merged x).1 (hx ▸ y.property)
      exact ⟨⟨x.val, hnx⟩, Subtype.ext hx⟩

theorem contractExternalInput_labels (hT : T.Valid) (a : Fin T.edges) (merged : Domain (mergedArity a))
    (x : T.ExternalInput) :
    (contractEdge hT a merged).inputLabels (contractExternalInputEquiv hT a merged x).val =
      T.inputLabels x.val := by
  exact contractEdge_inputLabels hT a merged ⟨x.val, fun he ↦ x.property ⟨a, he.symm⟩⟩

private theorem sum_over_omitEquiv {m n : ℕ} (h : m + 1 = n) (p : Fin n) (f : Fin n → ℕ) :
    ∑ i, f i = f p + ∑ i, f (omitEquiv h p i).val := by
  subst n
  exact Fin.sum_univ_succAbove f p

/-- The contracted node consumes exactly one input in the total arity count. -/
theorem contractEdge_sum_arity (hT : T.Valid) (a : Fin T.edges) (merged : Domain (mergedArity a)) :
    (∑ v, (contractEdge hT a merged).arity v) + 1 = ∑ v, T.arity v := by
  let w := contractVertex hT a (T.parent a)
  have hw : (retainedVertices a w).val = T.parent a := by
    change (retainedVertices a (contractVertex hT a (T.parent a))).val = _
    rw [retainedVertices_contractVertex, ite_eq_right (hT.2.1 a).ne]
  have hiff (v : Fin (T.edges - 1 + 1)) : (retainedVertices a v).val = T.parent a ↔ v = w := by
    exact ⟨fun h ↦ (retainedVertices a).injective (Subtype.ext (h.trans hw.symm)), fun h ↦ h.symm ▸ hw⟩
  have har (v : Fin (T.edges - 1 + 1)) : contractedArity a v =
      T.arity (retainedVertices a v).val + (if v = w then T.arity a.succ - 1 else 0) := by
    by_cases hv : v = w
    · have hv' := (hiff v).2 hv
      rw [contractedArity, ite_eq_left hv', ite_eq_left hv, hv']
      unfold mergedArity
      have hc := hT.1 a.succ
      omega
    · have hv' : (retainedVertices a v).val ≠ T.parent a := fun h ↦ hv ((hiff v).1 h)
      simp only [contractedArity, ite_eq_right hv', ite_eq_right hv, Nat.add_zero]
  have hsum : (∑ v, contractedArity a v) =
      (∑ v : Fin (T.edges - 1 + 1), T.arity (retainedVertices a v).val) + (T.arity a.succ - 1) := by
    simp_rw [har, Finset.sum_add_distrib]
    simp
  have htotal : (∑ v, T.arity v) = T.arity a.succ +
      ∑ v : Fin (T.edges - 1 + 1), T.arity (retainedVertices a v).val :=
    sum_over_omitEquiv (congrArg (· + 1) (edges_pred_succ a)) a.succ T.arity
  change (∑ v, contractedArity a v) + 1 = _
  rw [hsum, htotal]
  have hc := hT.1 a.succ
  omega

/-- Smoothing an edge leaves the resulting parent's arity unchanged. -/
theorem contractEdge_parent_arity (hT : T.Valid) (a : Fin T.edges) (merged : Domain (mergedArity a)) :
    (∑ v, (contractEdge hT a merged).arity v) - (contractEdge hT a merged).edges =
      (∑ v, T.arity v) - T.edges := by
  have hsum := contractEdge_sum_arity hT a merged
  change (∑ v, contractedArity a v) + 1 = ∑ v, T.arity v at hsum
  change (∑ v, contractedArity a v) - (T.edges - 1) = _
  have hpos := a.isLt
  omega

theorem contractEdge_edges_eq_zero_card {b : ℕ} (hT : T.Valid) (a : Fin T.edges)
    (merged : Domain (mergedArity a)) (p : SewingParameters T.edges b)
    (ha : 0 < p.1 a) (hzero : ∀ e, e ≠ a → p.1 e = 0) :
    (contractEdge hT a merged).edges = Nat.card {e : Fin T.edges // p.1 e = 0} := by
  rw [contractEdge_edges]
  simpa only [Nat.card_fin] using Nat.card_congr (retainedEdgesAtSingleSmoothing a p ha hzero)

end DomainTree

end JainFirst.NativeInterface.V2
