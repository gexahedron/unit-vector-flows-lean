module

public import JainFirst.OneSidedTwistedComplex
import all JainFirst.OneSidedTwistedComplex
import all JainFirst.CurvedAInfinity
import all JainFirst.ParityAInfinityFunctor
import Mathlib.Data.Finset.Sort

/-!
# Finite sums on increasing paths

A nonempty increasing path in a triangular matrix is determined by its vertex set.
Refining the path amounts to choosing the extra vertices in its successive open intervals.
-/

public noncomputable section

open Finset

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

variable {l : ℕ}

/-- The vertex set of a nonempty increasing path from `i` to `j`. -/
abbrev IncreasingPath (i j : Fin l) :=
  {s : Finset (Fin l) // s ⊆ Icc i j ∧ i ∈ s ∧ j ∈ s ∧ i < j}

namespace IncreasingPath

variable {i j : Fin l}

/-- The number of edges of the path. -/
def arity (P : IncreasingPath i j) : ℕ := P.val.card - 1

private theorem two_le_card (P : IncreasingPath i j) : 2 ≤ P.val.card :=
  Finset.one_lt_card.mpr ⟨i, P.prop.2.1, j, P.prop.2.2.1, P.prop.2.2.2.ne⟩

private theorem arity_pos (P : IncreasingPath i j) : 0 < P.arity := by
  have := P.two_le_card
  unfold arity
  omega

private theorem card_eq (P : IncreasingPath i j) : P.val.card = P.arity + 1 := by
  have := P.two_le_card
  unfold arity
  omega

/-- The vertices of the path in increasing order. -/
def vertex (P : IncreasingPath i j) : Fin (P.arity + 1) ↪o Fin l :=
  P.val.orderEmbOfFin P.card_eq

private theorem mem (P : IncreasingPath i j) (a : Fin (P.arity + 1)) : P.vertex a ∈ P.val :=
  P.val.orderEmbOfFin_mem P.card_eq a

private theorem range_vertex (P : IncreasingPath i j) :
    Set.range P.vertex = (P.val : Set (Fin l)) :=
  Finset.range_orderEmbOfFin _ _

private theorem vertex_zero (P : IncreasingPath i j) : P.vertex 0 = i := by
  apply le_antisymm _ ((Finset.mem_Icc.mp (P.prop.1 (P.mem 0))).1)
  obtain ⟨a, ha⟩ := P.range_vertex.symm ▸ (show i ∈ (P.val : Set (Fin l)) from P.prop.2.1)
  exact (P.vertex.monotone (Fin.zero_le a)).trans (le_of_eq ha)

private theorem vertex_last (P : IncreasingPath i j) : P.vertex (Fin.last P.arity) = j := by
  apply le_antisymm ((Finset.mem_Icc.mp (P.prop.1 (P.mem _))).2)
  obtain ⟨a, ha⟩ := P.range_vertex.symm ▸ (show j ∈ (P.val : Set (Fin l)) from P.prop.2.2.1)
  exact (le_of_eq ha.symm).trans (P.vertex.monotone (Fin.le_last a))

/-- The left endpoint of an edge of the path. -/
def left (P : IncreasingPath i j) (e : Fin P.arity) := P.vertex e.castSucc

/-- The right endpoint of an edge of the path. -/
def right (P : IncreasingPath i j) (e : Fin P.arity) := P.vertex e.succ

private theorem left_lt_right (P : IncreasingPath i j) (e : Fin P.arity) :
    P.left e < P.right e :=
  P.vertex.strictMono e.castSucc_lt_succ

private theorem no_vertex_between (P : IncreasingPath i j) (e : Fin P.arity) {x : Fin l}
    (hx : x ∈ P.val) : x ∉ Ioo (P.left e) (P.right e) := by
  obtain ⟨a, rfl⟩ := P.range_vertex.symm ▸ (show x ∈ (P.val : Set (Fin l)) from hx)
  intro h
  rcases mem_Ioo.mp h with ⟨h₁, h₂⟩
  have h₁' := P.vertex.lt_iff_lt.mp h₁
  have h₂' := P.vertex.lt_iff_lt.mp h₂
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h₁' h₂'
  omega

private theorem slot_unique (P : IncreasingPath i j) {e f : Fin P.arity} {x : Fin l}
    (he : x ∈ Ioo (P.left e) (P.right e)) (hf : x ∈ Ioo (P.left f) (P.right f)) : e = f := by
  rcases lt_trichotomy e f with h | rfl | h
  · have hh : e.succ ≤ f.castSucc := by
      exact h
    exact ((mem_Ioo.mp hf).1.not_ge
      ((mem_Ioo.mp he).2.le.trans (P.vertex.monotone hh))).elim
  · rfl
  · have hh : f.succ ≤ e.castSucc := by
      exact h
    exact ((mem_Ioo.mp he).1.not_ge
      ((mem_Ioo.mp hf).2.le.trans (P.vertex.monotone hh))).elim

private theorem exists_slot (P : IncreasingPath i j) {x : Fin l}
    (hx : x ∈ Ioo i j) (hn : x ∉ P.val) :
    ∃ e : Fin P.arity, x ∈ Ioo (P.left e) (P.right e) := by
  have hex : ∃ n : ℕ, ∃ hn : n < P.arity + 1, x < P.vertex ⟨n, hn⟩ :=
    ⟨P.arity, Nat.lt_succ_self _, by
      change x < P.vertex (Fin.last _)
      rw [vertex_last]
      exact (mem_Ioo.mp hx).2⟩
  obtain ⟨hb, hlt⟩ := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    by_contra! hzero
    have h : (⟨Nat.find hex, hb⟩ : Fin (P.arity + 1)) = 0 :=
      Fin.ext (Nat.eq_zero_of_le_zero hzero)
    rw [h, vertex_zero] at hlt
    exact (mem_Ioo.mp hx).1.not_gt hlt
  let e : Fin P.arity := ⟨Nat.find hex - 1, by omega⟩
  refine ⟨e, mem_Ioo.mpr ⟨?_, ?_⟩⟩
  · have hle : P.left e ≤ x := le_of_not_gt fun h ↦
      Nat.find_min hex (show (e : ℕ) < Nat.find hex by dsimp [e]; omega)
        ⟨e.castSucc.isLt, h⟩
    exact hle.lt_of_ne fun h ↦ hn (h ▸ P.mem e.castSucc)
  · have h : e.succ = ⟨Nat.find hex, hb⟩ := by
      apply Fin.ext
      dsimp [e]
      omega
    simpa only [right, h] using hlt

/-- Restrict a path to the closed subinterval between two of its vertices. -/
def restrict (P : IncreasingPath i j) {a b : Fin l}
    (ha : a ∈ P.val) (hb : b ∈ P.val) (hab : a < b) : IncreasingPath a b :=
  ⟨P.val ∩ Icc a b, inter_subset_right,
    mem_inter.mpr ⟨ha, mem_Icc.mpr ⟨le_rfl, hab.le⟩⟩,
    mem_inter.mpr ⟨hb, mem_Icc.mpr ⟨hab.le, le_rfl⟩⟩, hab⟩

private theorem eq_ofRange {n : ℕ} (P : IncreasingPath i j) (f : Fin (n + 1) → Fin l)
    (hf : StrictMono f) (hr : Set.range f = P.val) :
    ∃ h : n = P.arity, f = P.vertex ∘ finCongr (congrArg (· + 1) h) := by
  have himage : Finset.univ.image f = P.val := by
    ext x
    simpa [Set.mem_range] using Set.ext_iff.mp hr x
  have hc : P.val.card = n + 1 := by
    rw [← himage, Finset.card_image_of_injective _ hf.injective,
      Finset.card_univ, Fintype.card_fin]
  have he : n = P.arity := by rw [P.card_eq] at hc; omega
  subst n
  refine ⟨rfl, ?_⟩
  have hm (a) : f a ∈ P.val := by
    change f a ∈ (P.val : Set (Fin l))
    exact hr ▸ Set.mem_range_self a
  exact P.val.orderEmbOfFin_unique P.card_eq hm hf

private abbrev Refinement (P : IncreasingPath i j) :=
  ∀ e : Fin P.arity, IncreasingPath (P.left e) (P.right e)

private theorem left_mem (P : IncreasingPath i j) (e : Fin P.arity) : P.left e ∈ P.val :=
  P.mem e.castSucc

private theorem right_mem (P : IncreasingPath i j) (e : Fin P.arity) : P.right e ∈ P.val :=
  P.mem e.succ

private def refinePath (P : IncreasingPath i j) (R : Refinement P) : IncreasingPath i j :=
  ⟨P.val ∪ univ.biUnion (fun e ↦ (R e).val), by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact P.prop.1 hx
    · obtain ⟨e, -, he⟩ := mem_biUnion.mp hx
      have h₁ := mem_Icc.mp (P.prop.1 (P.left_mem e))
      have h₂ := mem_Icc.mp (P.prop.1 (P.right_mem e))
      have h := mem_Icc.mp ((R e).prop.1 he)
      exact mem_Icc.mpr ⟨h₁.1.trans h.1, h.2.trans h₂.2⟩,
    mem_union_left _ P.prop.2.1, mem_union_left _ P.prop.2.2.1, P.prop.2.2.2⟩

private theorem subset_refinePath (P : IncreasingPath i j) (R : Refinement P) :
    P.val ⊆ (P.refinePath R).val :=
  subset_union_left

private def restrictEdges (S P : IncreasingPath i j) (h : P.val ⊆ S.val) : Refinement P :=
  fun e ↦ S.restrict (h (P.left_mem e)) (h (P.right_mem e)) (P.left_lt_right e)

private theorem restrictEdges_refinePath (P : IncreasingPath i j) (R : Refinement P)
    (e : Fin P.arity) : (P.refinePath R).restrictEdges P (P.subset_refinePath R) e = R e := by
  apply Subtype.ext
  ext x
  change x ∈ _ ∩ Icc (P.left e) (P.right e) ↔ _
  constructor
  · intro hx
    obtain ⟨hx, he⟩ := mem_inter.mp hx
    obtain ⟨hl, hr⟩ := mem_Icc.mp he
    by_cases hleft : x = P.left e
    · subst x
      exact (R e).prop.2.1
    by_cases hright : x = P.right e
    · subst x
      exact (R e).prop.2.2.1
    have hio : x ∈ Ioo (P.left e) (P.right e) :=
      mem_Ioo.mpr ⟨hl.lt_of_ne (Ne.symm hleft), hr.lt_of_ne hright⟩
    have hn : x ∉ P.val := fun h ↦ P.no_vertex_between e h hio
    obtain ⟨f, -, hf⟩ := mem_biUnion.mp ((mem_union.mp hx).resolve_left hn)
    obtain ⟨hfl, hfr⟩ := mem_Icc.mp ((R f).prop.1 hf)
    have h : e = f := P.slot_unique hio <| mem_Ioo.mpr
      ⟨hfl.lt_of_ne (fun eq ↦ hn (eq ▸ P.left_mem f)),
        hfr.lt_of_ne (fun eq ↦ hn (eq.symm ▸ P.right_mem f))⟩
    exact h.symm ▸ hf
  · intro hx
    exact mem_inter.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨e, mem_univ _, hx⟩),
      (R e).prop.1 hx⟩

private theorem refinePath_restrictEdges (S P : IncreasingPath i j) (h : P.val ⊆ S.val) :
    P.refinePath (S.restrictEdges P h) = S := by
  apply Subtype.ext
  ext x
  change x ∈ P.val ∪ _ ↔ x ∈ S.val
  constructor
  · intro hx
    rcases mem_union.mp hx with hx | hx
    · exact h hx
    · obtain ⟨e, -, he⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp he).1
  · intro hx
    by_cases hp : x ∈ P.val
    · exact mem_union_left _ hp
    have hxi : x ≠ i := fun e ↦ hp (e.symm ▸ P.prop.2.1)
    have hxj : x ≠ j := fun e ↦ hp (e.symm ▸ P.prop.2.2.1)
    obtain ⟨hl, hr⟩ := mem_Icc.mp (S.prop.1 hx)
    obtain ⟨e, he⟩ := P.exists_slot
      (mem_Ioo.mpr ⟨hl.lt_of_ne hxi.symm, hr.lt_of_ne hxj⟩) hp
    exact mem_union_right _ (mem_biUnion.mpr ⟨e, mem_univ _,
      mem_inter.mpr ⟨hx, mem_Icc.mpr ⟨(mem_Ioo.mp he).1.le, (mem_Ioo.mp he).2.le⟩⟩⟩)

/-- Refinements can be indexed by an outer path and a path on every edge, or by the
refined path and a subset of its vertices containing both endpoints. -/
private def refinementEquiv (i j : Fin l) :
    (Σ P : IncreasingPath i j, Refinement P) ≃
      (Σ S : IncreasingPath i j, {P : IncreasingPath i j // P.val ⊆ S.val}) where
  toFun x := ⟨x.1.refinePath x.2, x.1, x.1.subset_refinePath x.2⟩
  invFun x := ⟨x.2.val, x.1.restrictEdges x.2.val x.2.prop⟩
  left_inv x := Sigma.ext rfl (heq_of_eq (funext (x.1.restrictEdges_refinePath x.2)))
  right_inv x := by
    obtain ⟨S, P, h⟩ := x
    dsimp
    have he := S.refinePath_restrictEdges P h
    refine Sigma.ext he ?_
    let prop (U : IncreasingPath i j) (V : IncreasingPath i j) := V.val ⊆ U.val
    exact (show ∀ {U V : IncreasingPath i j} (hUV : U = V) (hu : prop U P) (hv : prop V P),
      HEq (⟨P, hu⟩ : Subtype (prop U)) (⟨P, hv⟩ : Subtype (prop V)) from by
      intro U V hUV hu hv
      subst V
      rfl) he _ _

private abbrev Marked (S : IncreasingPath i j) :=
  {ab : Fin l × Fin l // ab.1 ∈ S.val ∧ ab.2 ∈ S.val ∧ ab.1 < ab.2}

private def eraseInterval (S : IncreasingPath i j) (m : Marked S) : IncreasingPath i j :=
  ⟨S.val \ Ioo m.val.1 m.val.2, by
    intro x hx
    exact S.prop.1 (mem_sdiff.mp hx).1,
    mem_sdiff.mpr ⟨S.prop.2.1, fun h ↦
      ((mem_Icc.mp (S.prop.1 m.prop.1)).1.not_gt (mem_Ioo.mp h).1)⟩,
    mem_sdiff.mpr ⟨S.prop.2.2.1, fun h ↦
      ((not_lt_of_ge (mem_Icc.mp (S.prop.1 m.prop.2.1)).2) (mem_Ioo.mp h).2)⟩, S.prop.2.2.2⟩

private theorem exists_edge (P : IncreasingPath i j) (m : Marked P)
    (h : ∀ x ∈ P.val, x ∉ Ioo m.val.1 m.val.2) :
    ∃ e : Fin P.arity, P.left e = m.val.1 ∧ P.right e = m.val.2 := by
  obtain ⟨a, ha⟩ := P.range_vertex.symm ▸
    (show m.val.1 ∈ (P.val : Set (Fin l)) from m.prop.1)
  obtain ⟨b, hb⟩ := P.range_vertex.symm ▸
    (show m.val.2 ∈ (P.val : Set (Fin l)) from m.prop.2.1)
  have hab : a < b := P.vertex.lt_iff_lt.mp (ha.symm ▸ hb.symm ▸ m.prop.2.2)
  have han : (a : ℕ) < P.arity := by omega
  let e : Fin P.arity := ⟨a, han⟩
  have he : e.castSucc = a := Fin.ext rfl
  refine ⟨e, by simpa only [left, he] using ha, ?_⟩
  have he' : e.succ = b := by
    apply le_antisymm _ _
    · exact hab
    · by_contra! hlt
      apply h (P.vertex e.succ) (P.mem _)
      exact mem_Ioo.mpr ⟨by rw [← ha, ← he]; exact P.left_lt_right e,
        by rw [← hb]; exact P.vertex.strictMono hlt⟩
  simpa only [right, he'] using hb

private def markEdge (P : IncreasingPath i j) (e : Fin P.arity) : Marked P :=
  ⟨(P.left e, P.right e), P.left_mem e, P.right_mem e, P.left_lt_right e⟩

private def splice (P : IncreasingPath i j) (e : Fin P.arity)
    (R : IncreasingPath (P.left e) (P.right e)) : IncreasingPath i j :=
  ⟨P.val ∪ R.val, by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact P.prop.1 hx
    · obtain ⟨hl, hr⟩ := mem_Icc.mp (R.prop.1 hx)
      exact mem_Icc.mpr ⟨((mem_Icc.mp (P.prop.1 (P.left_mem e))).1.trans hl),
        hr.trans (mem_Icc.mp (P.prop.1 (P.right_mem e))).2⟩,
    mem_union_left _ P.prop.2.1, mem_union_left _ P.prop.2.2.1, P.prop.2.2.2⟩

private def spliceMark (P : IncreasingPath i j) (e : Fin P.arity)
    (R : IncreasingPath (P.left e) (P.right e)) : Marked (P.splice e R) :=
  ⟨(P.left e, P.right e), mem_union_left _ (P.left_mem e),
    mem_union_left _ (P.right_mem e), P.left_lt_right e⟩

private theorem erase_splice (P : IncreasingPath i j) (e : Fin P.arity)
    (R : IncreasingPath (P.left e) (P.right e)) :
    (P.splice e R).eraseInterval (P.spliceMark e R) = P := by
  apply Subtype.ext
  ext x
  change x ∈ (P.val ∪ R.val) \ Ioo (P.left e) (P.right e) ↔ x ∈ P.val
  constructor
  · intro hx
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    rcases mem_union.mp hx with hp | hr
    · exact hp
    · by_cases hl : x = P.left e
      · exact hl.symm ▸ P.left_mem e
      by_cases hr' : x = P.right e
      · exact hr'.symm ▸ P.right_mem e
      obtain ⟨hl', hr''⟩ := mem_Icc.mp (R.prop.1 hr)
      exact (hn (mem_Ioo.mpr ⟨hl'.lt_of_ne (Ne.symm hl), hr''.lt_of_ne hr'⟩)).elim
  · intro hx
    exact mem_sdiff.mpr ⟨mem_union_left _ hx, P.no_vertex_between e hx⟩

private theorem restrict_splice (P : IncreasingPath i j) (e : Fin P.arity)
    (R : IncreasingPath (P.left e) (P.right e)) :
    (P.splice e R).restrict (P.spliceMark e R).prop.1 (P.spliceMark e R).prop.2.1
      (P.left_lt_right e) = R := by
  apply Subtype.ext
  ext x
  change x ∈ (P.val ∪ R.val) ∩ Icc (P.left e) (P.right e) ↔ x ∈ R.val
  constructor
  · intro hx
    obtain ⟨hx, hi⟩ := mem_inter.mp hx
    rcases mem_union.mp hx with hp | hr
    · obtain ⟨hl, hr⟩ := mem_Icc.mp hi
      by_cases hl' : x = P.left e
      · exact hl'.symm ▸ R.prop.2.1
      by_cases hr' : x = P.right e
      · exact hr'.symm ▸ R.prop.2.2.1
      exact (P.no_vertex_between e hp
        (mem_Ioo.mpr ⟨hl.lt_of_ne (Ne.symm hl'), hr.lt_of_ne hr'⟩)).elim
    · exact hr
  · intro hx
    exact mem_inter.mpr ⟨mem_union_right _ hx, R.prop.1 hx⟩

private def markInErasure (S : IncreasingPath i j) (m : Marked S) :
    Marked (S.eraseInterval m) :=
  ⟨m.val, mem_sdiff.mpr ⟨m.prop.1, by simp⟩,
    mem_sdiff.mpr ⟨m.prop.2.1, by simp⟩, m.prop.2.2⟩

private def spliceToMarked (x : Σ P : IncreasingPath i j,
      Σ e : Fin P.arity, IncreasingPath (P.left e) (P.right e)) :
    Σ S : IncreasingPath i j, Marked S :=
  ⟨x.1.splice x.2.1 x.2.2, x.1.spliceMark x.2.1 x.2.2⟩

private theorem eq_of_mark (x y : Σ S : IncreasingPath i j, Marked S)
    (hs : x.1 = y.1) (hm : x.2.val = y.2.val) : x = y := by
  obtain ⟨S, m⟩ := x
  obtain ⟨T, n⟩ := y
  dsimp at hs hm
  subst T
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hm))

private def spliceEquiv (i j : Fin l) :
    (Σ P : IncreasingPath i j, Σ e : Fin P.arity, IncreasingPath (P.left e) (P.right e)) ≃
      (Σ S : IncreasingPath i j, Marked S) := by
  refine Equiv.ofBijective spliceToMarked ⟨?_, ?_⟩
  · rintro ⟨P, e, R⟩ ⟨P', e', R'⟩ h
    have he := congrArg (fun x ↦ x.1.eraseInterval x.2) h
    simp only [spliceToMarked, erase_splice] at he
    subst P'
    have hl := congrArg (fun x ↦ x.2.val.1) h
    have he' : e = e' := Fin.castSucc_injective _ (P.vertex.injective hl)
    subst e'
    have hr := congrArg (fun x ↦
      (x.1.restrict x.2.prop.1 x.2.prop.2.1 x.2.prop.2.2).val) h
    simp only [spliceToMarked, restrict_splice] at hr
    have hr' : R = R' := Subtype.ext hr
    subst R'
    rfl
  · rintro ⟨S, m⟩
    let P := S.eraseInterval m
    let m' := S.markInErasure m
    obtain ⟨e, hl, hr⟩ := P.exists_edge m' (fun x hx ↦ (mem_sdiff.mp hx).2)
    have hla : P.left e = m.val.1 := hl
    have hra : P.right e = m.val.2 := hr
    have hlm : P.left e ∈ S.val := hla.symm ▸ m.prop.1
    have hrm : P.right e ∈ S.val := hra.symm ▸ m.prop.2.1
    let R := S.restrict hlm hrm (P.left_lt_right e)
    refine ⟨⟨P, e, R⟩, eq_of_mark _ _ ?_ (Prod.ext hla hra)⟩
    apply Subtype.ext
    ext x
    change x ∈ (S.val \ Ioo m.val.1 m.val.2) ∪
      (S.val ∩ Icc (P.left e) (P.right e)) ↔ x ∈ S.val
    rw [hla, hra]
    constructor
    · intro hx
      rcases mem_union.mp hx with h | h
      · exact (mem_sdiff.mp h).1
      · exact (mem_inter.mp h).1
    · intro hx
      by_cases h : x ∈ Ioo m.val.1 m.val.2
      · exact mem_union_right _ (mem_inter.mpr ⟨hx,
          mem_Icc.mpr ⟨(mem_Ioo.mp h).1.le, (mem_Ioo.mp h).2.le⟩⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)

end IncreasingPath

section Evaluation

open scoped Classical
open IncreasingPath

universe w u₁ u₂ u₃

variable {K : Type w} [CommRing K]
  {M : Type u₁} [AddCommGroup M] [Module K M]
  {N : Type u₂} [AddCommGroup N] [Module K N]
  {L : Type u₃} [AddCommGroup L] [Module K L]

private abbrev PathMap (K : Type w) [CommRing K] (l : ℕ)
    (M : Type u₁) [AddCommGroup M] [Module K M]
    (N : Type u₂) [AddCommGroup N] [Module K N] :=
  ∀ {n : ℕ}, (Fin (n + 1) → Fin l) →
    MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ M) N

private def evaluate (f : PathMap K l M N) {n : ℕ} (v : Fin (n + 1) → Fin l)
    (x : Fin l → Fin l → M) : N :=
  f v (fun e ↦ x (v e.castSucc) (v e.succ))

private theorem evaluate_eq (f : PathMap K l M N) {i j : Fin l}
    (P : IncreasingPath i j) {n : ℕ} (v : Fin (n + 1) → Fin l)
    (hv : StrictMono v) (hr : Set.range v = P.val) (x : Fin l → Fin l → M) :
    evaluate f v x = evaluate f P.vertex x := by
  obtain ⟨h, he⟩ := P.eq_ofRange v hv hr
  subst n
  change v = P.vertex at he
  rw [he]

private def pathSum (f : PathMap K l M N) (x : Fin l → Fin l → M) (i j : Fin l) : N :=
  ∑ P : IncreasingPath i j, evaluate f P.vertex x

private def atEdge {n : ℕ}
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ M) N) (e : Fin n)
    (x : Fin n → M) : M →ₗ[K] N :=
  f.toLinearMap x e

private theorem evaluate_nonmono (f : PathMap K l M N) {n : ℕ} (v : Fin (n + 1) → Fin l)
    (hv : ¬StrictMono v) (x : Fin l → Fin l → M) (hx : ∀ i j, j ≤ i → x i j = 0) :
    evaluate f v x = 0 := by
  rw [Fin.strictMono_iff_lt_succ] at hv
  push Not at hv
  obtain ⟨e, he⟩ := hv
  exact (f v).map_coord_zero e (hx _ _ he)

private abbrev RawPath (l : ℕ) := Σ k : Fin l, Fin k.val → Fin l

private def rawToPath (i j : Fin l)
    (x : {x : RawPath l // StrictMono (path i j x.2)}) : IncreasingPath i j :=
  ⟨univ.image (path i j x.val.2), by
    intro a ha
    obtain ⟨k, -, rfl⟩ := mem_image.mp ha
    have hlo := x.prop.monotone (Fin.zero_le k)
    have hhi := x.prop.monotone (Fin.le_last k)
    rw [path_start] at hlo
    rw [path_end] at hhi
    exact mem_Icc.mpr ⟨hlo, hhi⟩,
    mem_image.mpr ⟨0, mem_univ _, path_start _ _ _⟩,
    mem_image.mpr ⟨Fin.last _, mem_univ _, path_end _ _ _⟩,
    by
      have hp := x.prop (show (0 : Fin (x.val.1.val + 1 + 1)) < Fin.last _ from Nat.succ_pos _)
      simpa only [path_start, path_end] using hp⟩

private theorem rawToPath_range (i j : Fin l)
    (x : {x : RawPath l // StrictMono (path i j x.2)}) :
    Set.range (path i j x.val.2) = (rawToPath i j x).val := by
  ext a
  simp [rawToPath, Set.mem_range]

private theorem path_middle (i j : Fin l) {n : ℕ} (mid : Fin n → Fin l) (a : Fin n) :
    path i j mid a.succ.castSucc = mid a := by
  simp [path]

private theorem path_eq (i j : Fin l) {n : ℕ} (v : Fin (n + 1 + 1) → Fin l)
    (hi : v 0 = i) (hj : v (Fin.last (n + 1)) = j) :
    path i j (fun a ↦ v a.succ.castSucc) = v := by
  funext a
  refine Fin.lastCases ?_ (fun b ↦ ?_) a
  · rw [path_end, hj]
  · refine Fin.cases ?_ (fun c ↦ ?_) b
    · exact hi.symm
    · exact path_middle _ _ _ c

private def rawPathEquiv (i j : Fin l) :
    {x : RawPath l // StrictMono (path i j x.2)} ≃ IncreasingPath i j := by
  refine Equiv.ofBijective (rawToPath i j) ⟨?_, ?_⟩
  · rintro ⟨⟨k, v⟩, hv⟩ ⟨⟨s, z⟩, hz⟩ h
    have hcard (x : {x : RawPath l // StrictMono (path i j x.2)}) :
        (rawToPath i j x).val.card = x.val.1.val + 1 + 1 := by
      simp [rawToPath, card_image_of_injective _ x.prop.injective]
    have hk : k = s := by
      apply Fin.ext
      simpa only [hcard, Nat.add_right_cancel_iff] using
        congrArg (fun P : IncreasingPath i j ↦ P.val.card) h
    subst s
    have hs := congrArg (fun P : IncreasingPath i j ↦ P.val) h
    have hr := rawToPath_range i j ⟨⟨k, v⟩, hv⟩
    rw [hs] at hr
    have hp := (hv.range_inj_of_wellFoundedLT hz).mp
      (hr.trans (rawToPath_range i j ⟨⟨k, z⟩, hz⟩).symm)
    have hm : v = z := by
      funext e
      simpa only [path_middle] using congrFun hp e.succ.castSucc
    subst z
    rfl
  · intro P
    have hcard : P.val.card ≤ l := by simpa using P.val.card_le_univ
    have hpos := P.arity_pos
    have hca := P.card_eq
    let k : Fin l := ⟨P.arity - 1, by omega⟩
    have hk : k.val + 1 = P.arity := by
      dsimp [k]
      omega
    let v : Fin (k.val + 1 + 1) → Fin l := P.vertex ∘ Fin.cast (congrArg (· + 1) hk)
    have hv : StrictMono v := P.vertex.strictMono.comp (Fin.cast_strictMono _)
    have he := path_eq i j v
      (by simpa [v, Fin.cast_zero] using P.vertex_zero)
      (by simpa [v, Fin.cast_last] using P.vertex_last)
    let x : {x : RawPath l // StrictMono (path i j x.2)} :=
      ⟨⟨k, fun a ↦ v a.succ.castSucc⟩, he.symm ▸ hv⟩
    refine ⟨x, Subtype.ext ?_⟩
    have hr := rawToPath_range i j x
    rw [show path i j x.val.2 = v from he] at hr
    have hr' : Set.range v = P.val := by
      rw [show v = P.vertex ∘ finCongr (congrArg (· + 1) hk) from rfl,
        (finCongr (congrArg (· + 1) hk)).surjective.range_comp, P.range_vertex]
    exact Finset.coe_injective (hr.symm.trans hr')

private theorem pathSum_eq_raw (f : PathMap K l M N)
    (x : Fin l → Fin l → M) (hx : ∀ i j, j ≤ i → x i j = 0) (i j : Fin l) :
    pathSum f x i j =
      ∑ k : Fin l, ∑ mid : Fin k.val → Fin l, evaluate f (path i j mid) x := by
  unfold pathSum
  rw [← Fintype.sum_sigma']
  symm
  calc
    _ = ∑ a : {a : RawPath l // StrictMono (path i j a.2)}, evaluate f (path i j a.val.2) x := by
      let g (a : RawPath l) := evaluate f (path i j a.2) x
      change (∑ a, g a) = ∑ a : {a : RawPath l // StrictMono (path i j a.2)}, g a.val
      have hu :
          (univ : Finset {a : RawPath l // StrictMono (path i j a.2)}) =
            (univ : Finset (RawPath l)).subtype (fun a ↦ StrictMono (path i j a.2)) := by
        ext a
        simp
      rw [hu, Finset.sum_subtype_eq_sum_filter]
      refine (Finset.sum_filter_of_ne fun a _ ha ↦ ?_).symm
      by_contra hm
      exact ha (evaluate_nonmono f _ hm x hx)
    _ = _ := Fintype.sum_equiv (rawPathEquiv i j) _ _ fun a ↦
      evaluate_eq f (rawToPath i j a) _ a.prop (rawToPath_range i j a) x

private theorem pathSum_comp (g : PathMap K l N L) (f : PathMap K l M N)
    (x : Fin l → Fin l → M) (i j : Fin l) :
    pathSum g (pathSum f x) i j =
      ∑ S : IncreasingPath i j, ∑ P : {P : IncreasingPath i j // P.val ⊆ S.val},
        g P.val.vertex (fun e ↦ evaluate f (S.restrictEdges P.val P.prop e).vertex x) := by
  unfold pathSum evaluate
  simp_rw [MultilinearMap.map_sum]
  rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
  exact Fintype.sum_equiv (refinementEquiv i j) _ _ fun a ↦ by
    obtain ⟨P, R⟩ := a
    change g P.vertex (fun e ↦ evaluate f (R e).vertex x) =
      g P.vertex (fun e ↦ evaluate f ((P.refinePath R).restrictEdges P _ e).vertex x)
    apply congrArg (g P.vertex)
    funext e
    rw [restrictEdges_refinePath]

private def replaceEdge (x : Fin l → Fin l → M) (a b : Fin l) (z : M) (u v : Fin l) : M :=
  if u = a ∧ v = b then z else x u v

omit [AddCommGroup M] in
private theorem replaceEdge_eq_update {i j : Fin l} (P : IncreasingPath i j)
    (e : Fin P.arity) (x : Fin l → Fin l → M) (z : M) :
    (fun a ↦ replaceEdge x (P.left e) (P.right e) z (P.left a) (P.right a)) =
      Function.update (fun a ↦ x (P.left a) (P.right a)) e z := by
  have hinj {a b} (h : P.left a = P.left b) : a = b :=
    Fin.castSucc_injective _ (P.vertex.injective h)
  funext a
  by_cases h : a = e
  · subst a
    simp [replaceEdge]
  · have hn : P.left a ≠ P.left e := h ∘ hinj
    simp [replaceEdge, Function.update_of_ne h, hn]

private theorem pathSum_insert (g : PathMap K l M N) (f : PathMap K l M M)
    (x : Fin l → Fin l → M) (i j : Fin l) :
    (∑ P : IncreasingPath i j, ∑ e : Fin P.arity,
      atEdge (g P.vertex) e (fun a ↦ x (P.left a) (P.right a))
        (pathSum f x (P.left e) (P.right e)))
      =
      ∑ S : IncreasingPath i j, ∑ m : Marked S,
        evaluate g (S.eraseInterval m).vertex
          (replaceEdge x m.val.1 m.val.2
            (evaluate f (S.restrict m.prop.1 m.prop.2.1 m.prop.2.2).vertex x)) := by
  simp_rw [pathSum, map_sum]
  simp only [← Fintype.sum_sigma']
  refine Fintype.sum_equiv (spliceEquiv i j) _ _ ?_
  rintro ⟨P, e, R⟩
  let S := P.splice e R
  let m := P.spliceMark e R
  change atEdge _ _ _ (evaluate f R.vertex x) =
    evaluate g (S.eraseInterval m).vertex (replaceEdge x (P.left e) (P.right e)
      (evaluate f (S.restrict m.prop.1 m.prop.2.1 m.prop.2.2).vertex x))
  have hs : S.eraseInterval m = P := P.erase_splice e R
  have hr : S.restrict m.prop.1 m.prop.2.1 m.prop.2.2 = R := P.restrict_splice e R
  rw [hs, hr]
  unfold evaluate atEdge
  rw [MultilinearMap.toLinearMap_apply]
  exact congrArg (g P.vertex) (replaceEdge_eq_update P e x _).symm

end Evaluation

section Blocks

open scoped Classical
open IncreasingPath

private abbrev PositiveBlock (n : ℕ) := Σ s : Fin n, Fin (n - s.succ.val + 1)

private def PositiveBlock.block {n : ℕ} (b : PositiveBlock n) : AInfinityBlock n :=
  ⟨b.1.succ, b.2⟩

private def blockFirst {n : ℕ} (b : AInfinityBlock n) : Fin (n + 1) :=
  ⟨b.start, by have := b.arity; omega⟩

private def blockLast {n : ℕ} (b : AInfinityBlock n) : Fin (n + 1) :=
  ⟨b.start + b.length, by have := b.arity; omega⟩

private theorem firstVertex_lt_lastVertex {n : ℕ} (b : AInfinityBlock n)
    (hb : 0 < b.length) : (blockFirst b) < (blockLast b) := by
  change b.start < b.start + b.length
  omega

private def blockMark {i j : Fin l} (S : IncreasingPath i j) (b : AInfinityBlock S.arity)
    (hb : 0 < b.length) : Marked S :=
  ⟨(S.vertex (blockFirst b), S.vertex (blockLast b)), S.mem _, S.mem _,
    S.vertex.strictMono (firstVertex_lt_lastVertex b hb)⟩

private def blockEquiv {i j : Fin l} (S : IncreasingPath i j) :
    PositiveBlock S.arity ≃ Marked S := by
  let f (b : PositiveBlock S.arity) := blockMark S b.block b.1.succ_pos
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    have hf := S.vertex.injective (congrArg (fun m : Marked S ↦ m.val.1) h)
    have hl := S.vertex.injective (congrArg (fun m : Marked S ↦ m.val.2) h)
    have hstart : a.block.start = b.block.start := congrArg Fin.val hf
    have hend : a.block.start + a.block.length = b.block.start + b.block.length :=
      congrArg Fin.val hl
    obtain ⟨s, p⟩ := a
    obtain ⟨t, q⟩ := b
    change p.val = q.val at hstart
    change p.val + (s.val + 1) = q.val + (t.val + 1) at hend
    have he : s = t := Fin.ext (by omega)
    subst t
    have he : p = q := Fin.ext hstart
    subst q
    rfl
  · intro m
    obtain ⟨a, ha⟩ := S.range_vertex.symm ▸
      (show m.val.1 ∈ (S.val : Set (Fin l)) from m.prop.1)
    obtain ⟨b, hb⟩ := S.range_vertex.symm ▸
      (show m.val.2 ∈ (S.val : Set (Fin l)) from m.prop.2.1)
    have hab : a < b := S.vertex.lt_iff_lt.mp (ha.symm ▸ hb.symm ▸ m.prop.2.2)
    let s : Fin S.arity := ⟨(b : ℕ) - a - 1, by omega⟩
    let p : Fin (S.arity - s.succ.val + 1) := ⟨a, by simp [s]; omega⟩
    let d : PositiveBlock S.arity := ⟨s, p⟩
    have hleft : (blockFirst d.block) = a := Fin.ext rfl
    have hright : (blockLast d.block) = b := Fin.ext (by
      change (a : ℕ) + ((b : ℕ) - (a : ℕ) - 1 + 1) = (b : ℕ)
      omega)
    exact ⟨d, Subtype.ext (Prod.ext
      ((congrArg S.vertex hleft).trans ha) ((congrArg S.vertex hright).trans hb))⟩

private theorem inner_strictMono {n : ℕ} (b : AInfinityBlock n) {v : Fin (n + 1) → Fin l}
    (hv : StrictMono v) : StrictMono (b.innerPath v) := by
  intro a c h
  apply hv
  change b.start + a.val < b.start + c.val
  omega

private theorem inner_range {i j : Fin l} (S : IncreasingPath i j) (b : AInfinityBlock S.arity)
    (hb : 0 < b.length) :
    Set.range (b.innerPath S.vertex) =
      (S.restrict (blockMark S b hb).prop.1 (blockMark S b hb).prop.2.1
        (blockMark S b hb).prop.2.2).val := by
  ext x
  change (∃ k, b.innerPath S.vertex k = x) ↔
    x ∈ S.val ∩ Icc (S.vertex (blockFirst b)) (S.vertex (blockLast b))
  constructor
  · rintro ⟨k, rfl⟩
    refine mem_inter.mpr ⟨S.mem _, mem_Icc.mpr ⟨S.vertex.monotone ?_, S.vertex.monotone ?_⟩⟩
    · change b.start ≤ b.start + k.val
      omega
    · change b.start + k.val ≤ b.start + b.length
      omega
  · intro hx
    obtain ⟨hS, hu⟩ := mem_inter.mp hx
    obtain ⟨k, rfl⟩ := S.range_vertex.symm ▸ (show x ∈ (S.val : Set (Fin l)) from hS)
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hu
    have hlo' : b.start ≤ k.val := S.vertex.le_iff_le.mp hlo
    have hhi' : k.val ≤ b.start + b.length := S.vertex.le_iff_le.mp hhi
    refine ⟨⟨k.val - b.start, by omega⟩, congrArg S.vertex (Fin.ext ?_)⟩
    change b.start + (k.val - b.start) = k.val
    omega

private theorem outer_strictMono {n : ℕ} (b : AInfinityBlock n) (hb : 0 < b.length)
    {v : Fin (n + 1) → Fin l} (hv : StrictMono v) : StrictMono (b.outerPath v) := by
  intro a c hac
  apply hv
  change (if a.val ≤ b.start then a.val else a.val + b.length - 1) <
    (if c.val ≤ b.start then c.val else c.val + b.length - 1)
  split <;> split <;> omega

private theorem outer_range {i j : Fin l} (S : IncreasingPath i j) (b : AInfinityBlock S.arity)
    (hb : 0 < b.length) :
    Set.range (b.outerPath S.vertex) = (S.eraseInterval (blockMark S b hb)).val := by
  ext x
  change (∃ k, b.outerPath S.vertex k = x) ↔
    x ∈ S.val \ Ioo (S.vertex (blockFirst b)) (S.vertex (blockLast b))
  constructor
  · rintro ⟨k, rfl⟩
    refine mem_sdiff.mpr ⟨S.mem _, fun h ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := mem_Ioo.mp h
    have hlo' := S.vertex.lt_iff_lt.mp hlo
    have hhi' := S.vertex.lt_iff_lt.mp hhi
    change b.start < (if k.val ≤ b.start then k.val else k.val + b.length - 1) at hlo'
    change (if k.val ≤ b.start then k.val else k.val + b.length - 1) <
      b.start + b.length at hhi'
    by_cases hk : k.val ≤ b.start <;> simp only [hk, ite_true, ite_false] at hlo' hhi' <;> omega
  · intro hx
    obtain ⟨hs, hn⟩ := mem_sdiff.mp hx
    obtain ⟨k, rfl⟩ := S.range_vertex.symm ▸ (show x ∈ (S.val : Set (Fin l)) from hs)
    have hn' : ¬ (b.start < k.val ∧ k.val < b.start + b.length) :=
      fun hk ↦ hn (mem_Ioo.mpr ⟨S.vertex.strictMono hk.1, S.vertex.strictMono hk.2⟩)
    have ha := b.arity
    by_cases hlo : k.val ≤ b.start
    · refine ⟨⟨k.val, by have := b.arity; unfold AInfinityBlock.outerArity; omega⟩,
        congrArg S.vertex (Fin.ext ?_)⟩
      change (if k.val ≤ b.start then k.val else k.val + b.length - 1) = k.val
      rw [ite_eq_left hlo]
    · let a := k.val - b.length + 1
      have hak : a + b.length - 1 = k.val := by dsimp [a]; omega
      have hal : b.start < a := by dsimp [a]; omega
      have har : a < b.outerArity + 1 := by
        have := k.isLt
        unfold AInfinityBlock.outerArity
        omega
      refine ⟨⟨a, har⟩, congrArg S.vertex (Fin.ext ?_)⟩
      change (if a ≤ b.start then a else a + b.length - 1) = k.val
      rwa [ite_eq_right (not_le_of_gt hal)]

end Blocks

section SourceExpression

open scoped Classical
open IncreasingPath

variable {M : Type*}

private theorem block_replaceEdge {i j : Fin l} (S : IncreasingPath i j)
    (b : AInfinityBlock S.arity) (hb : 0 < b.length) (x : Fin l → Fin l → M) (z : M) :
    b.replaceInputs (fun e ↦ x (S.left e) (S.right e)) z =
      fun e ↦ replaceEdge x (S.vertex (blockFirst b)) (S.vertex (blockLast b)) z
        (b.outerPath S.vertex e.castSucc) (b.outerPath S.vertex e.succ) := by
  funext e
  by_cases he : e.val < b.start
  · let a : Fin S.arity := ⟨e.val, by have := b.arity; omega⟩
    have h₁ : b.outerPath S.vertex e.castSucc = S.left a :=
      congrArg S.vertex (Fin.ext (ite_eq_left (by
        change e.val ≤ b.start
        omega)))
    have h₂ : b.outerPath S.vertex e.succ = S.right a :=
      congrArg S.vertex (Fin.ext (ite_eq_left (by
        change e.val + 1 ≤ b.start
        omega)))
    have hn : S.left a ≠ S.vertex (blockFirst b) := by
      intro h
      have hh := congrArg Fin.val (S.vertex.injective h)
      change e.val = b.start at hh
      omega
    simp [AInfinityBlock.replaceInputs, he, h₁, h₂, replaceEdge, hn, a]
  · by_cases he' : e.val = b.start
    · have h₁ : b.outerPath S.vertex e.castSucc = S.vertex (blockFirst b) :=
        congrArg S.vertex (Fin.ext (by
          change (if e.val ≤ b.start then e.val else e.val + b.length - 1) = b.start
          simp [he']))
      have h₂ : b.outerPath S.vertex e.succ = S.vertex (blockLast b) :=
        congrArg S.vertex (Fin.ext (by
          change (if e.val + 1 ≤ b.start then e.val + 1
            else e.val + 1 + b.length - 1) = b.start + b.length
          simp [he']))
      simp [AInfinityBlock.replaceInputs, he', h₁, h₂, replaceEdge]
    · let a : Fin S.arity := ⟨e.val + b.length - 1, by
        have := e.isLt
        have := b.arity
        unfold AInfinityBlock.outerArity at *
        omega⟩
      have h₁ : b.outerPath S.vertex e.castSucc = S.left a :=
        congrArg S.vertex (Fin.ext (ite_eq_right (by change ¬ e.val ≤ b.start; omega)))
      have h₂ : b.outerPath S.vertex e.succ = S.right a :=
        congrArg S.vertex (Fin.ext (by
          change (if e.val + 1 ≤ b.start then e.val + 1
            else e.val + 1 + b.length - 1) = (e.val + b.length - 1) + 1
          rw [ite_eq_right (by omega)]
          omega))
      have hn : S.left a ≠ S.vertex (blockFirst b) := by
        intro h
        have hh := congrArg Fin.val (S.vertex.injective h)
        change e.val + b.length - 1 = b.start at hh
        omega
      simp [AInfinityBlock.replaceInputs, he, he', h₁, h₂, replaceEdge, hn, a]

variable {K : Type*} [CommRing K]
  [AddCommGroup M] [Module K M] {N : Type*} [AddCommGroup N] [Module K N]

private theorem pathSum_source (g : PathMap K l M N) (f : PathMap K l M M)
    (x : Fin l → Fin l → M) (i j : Fin l) :
    (∑ P : IncreasingPath i j, ∑ e : Fin P.arity,
      atEdge (g P.vertex) e (fun a ↦ x (P.left a) (P.right a))
        (pathSum f x (P.left e) (P.right e)))
      =
      ∑ S : IncreasingPath i j, ∑ s : Fin S.arity, ∑ p : Fin (S.arity - s.succ.val + 1),
        let b : AInfinityBlock S.arity := ⟨s.succ, p⟩
        g (b.outerPath S.vertex) (b.replaceInputs (fun a ↦ x (S.left a) (S.right a))
          (evaluate f (b.innerPath S.vertex) x)) := by
  rw [pathSum_insert]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← Fintype.sum_sigma']
  symm
  refine Fintype.sum_equiv (blockEquiv S) _ _ ?_
  intro d
  let b := d.block
  have hb : 0 < b.length := d.1.succ_pos
  let m := blockMark S b hb
  change g (b.outerPath S.vertex) (b.replaceInputs _ (evaluate f (b.innerPath S.vertex) x)) =
    evaluate g (S.eraseInterval m).vertex
      (replaceEdge x m.val.1 m.val.2
        (evaluate f (S.restrict m.prop.1 m.prop.2.1 m.prop.2.2).vertex x))
  rw [block_replaceEdge S b hb]
  change evaluate g (b.outerPath S.vertex)
      (replaceEdge x m.val.1 m.val.2 (evaluate f (b.innerPath S.vertex) x)) = _
  rw [evaluate_eq f _ _ (inner_strictMono b S.vertex.strictMono) (inner_range S b hb)]
  exact evaluate_eq g _ _ (outer_strictMono b hb S.vertex.strictMono) (outer_range S b hb) _

end SourceExpression

section TargetExpression

open scoped Classical
open IncreasingPath

private abbrev CutData (n : ℕ) :=
  Σ k : Fin n, FunctorComponents.Cuts n (k.val + 1)

private def cutToPath {i j : Fin l} (S : IncreasingPath i j) (d : CutData S.arity) :
    {P : IncreasingPath i j // P.val ⊆ S.val} := by
  let c := d.2
  let P : Finset (Fin l) := univ.image (S.vertex ∘ c.val)
  have hPS : P ⊆ S.val := by
    intro v hv
    obtain ⟨a, -, rfl⟩ := mem_image.mp hv
    exact S.mem _
  exact ⟨⟨P, fun _ h ↦ S.prop.1 (hPS h),
    mem_image.mpr ⟨0, mem_univ _, by simp [c.prop.2.1, S.vertex_zero]⟩,
    mem_image.mpr ⟨Fin.last _, mem_univ _, by simp [c.prop.2.2, S.vertex_last]⟩,
    S.prop.2.2.2⟩, hPS⟩

private theorem cutToPath_range {i j : Fin l} (S : IncreasingPath i j) (d : CutData S.arity) :
    Set.range (S.vertex ∘ d.2.val) = (cutToPath S d).val.val := by
  ext x
  simp [cutToPath, Set.mem_range]

private def cutEquiv {i j : Fin l} (S : IncreasingPath i j) :
    CutData S.arity ≃ {P : IncreasingPath i j // P.val ⊆ S.val} := by
  refine Equiv.ofBijective (cutToPath S) ⟨?_, ?_⟩
  · rintro ⟨a, c⟩ ⟨b, d⟩ h
    have hc (e : CutData S.arity) : (cutToPath S e).val.val.card = e.1.val + 1 + 1 := by
      simp [cutToPath, card_image_of_injective _
        (S.vertex.strictMono.comp e.2.prop.1).injective]
    have he : a = b := by
      apply Fin.ext
      simpa only [hc, Nat.add_right_cancel_iff] using
        congrArg (fun P : {P : IncreasingPath i j // P.val ⊆ S.val} ↦ P.val.val.card) h
    subst b
    have hs := congrArg (fun P : {P : IncreasingPath i j // P.val ⊆ S.val} ↦ P.val.val) h
    have hr := cutToPath_range S ⟨a, c⟩
    rw [hs] at hr
    have he := ((S.vertex.strictMono.comp c.prop.1).range_inj_of_wellFoundedLT
      (S.vertex.strictMono.comp d.prop.1)).mp (hr.trans (cutToPath_range S ⟨a, d⟩).symm)
    have hd : c = d := Subtype.ext (funext fun k ↦ S.vertex.injective (congrFun he k))
    subst d
    rfl
  · rintro ⟨P, hP⟩
    have hle := Finset.card_le_card hP
    have hPpos := P.arity_pos
    have hPcard := P.card_eq
    have hScard := S.card_eq
    let k : Fin S.arity := ⟨P.arity - 1, by omega⟩
    have hk : k.val + 1 = P.arity := by dsimp [k]; omega
    let e : Fin (k.val + 1 + 1) ≃ Fin (P.arity + 1) := finCongr (congrArg (· + 1) hk)
    let b (a : Fin (k.val + 1 + 1)) := P.vertex (e a)
    have hb (a) : b a ∈ S.val := hP (P.mem _)
    let c (a : Fin (k.val + 1 + 1)) := (S.val.orderIsoOfFin S.card_eq).symm ⟨b a, hb a⟩
    have hc (a) : S.vertex (c a) = b a :=
      congrArg Subtype.val ((S.val.orderIsoOfFin S.card_eq).apply_symm_apply ⟨b a, hb a⟩)
    have hmono : StrictMono c := by
      intro a x h
      apply S.vertex.lt_iff_lt.mp
      rw [hc, hc]
      exact P.vertex.strictMono (show e a < e x from h)
    have hzero : c 0 = 0 := S.vertex.injective (by
      rw [hc, S.vertex_zero]
      exact P.vertex_zero)
    have hlast : c (Fin.last (k.val + 1)) = Fin.last S.arity := S.vertex.injective (by
      rw [hc, S.vertex_last]
      exact (congrArg P.vertex (Fin.ext hk)).trans P.vertex_last)
    let d : CutData S.arity := ⟨k, ⟨c, hmono, hzero, hlast⟩⟩
    refine ⟨d, Subtype.ext (Subtype.ext (Finset.coe_injective ?_))⟩
    rw [← cutToPath_range S d]
    change Set.range (S.vertex ∘ c) = P.val
    have heq : S.vertex ∘ c = P.vertex ∘ e := funext hc
    rw [heq, e.surjective.range_comp, P.range_vertex]

private theorem cutBlock_pos {n k : ℕ} (c : FunctorComponents.Cuts n k) (e : Fin k) :
    0 < (FunctorComponents.block c e).length :=
  Nat.sub_pos_of_lt (c.prop.1 e.castSucc_lt_succ)

private theorem cutBlock_first {n k : ℕ} (c : FunctorComponents.Cuts n k) (e : Fin k) :
    blockFirst (FunctorComponents.block c e) = c.val e.castSucc :=
  Fin.ext rfl

private theorem cutBlock_last {n k : ℕ} (c : FunctorComponents.Cuts n k) (e : Fin k) :
    blockLast (FunctorComponents.block c e) = c.val e.succ := by
  apply Fin.ext
  have h := c.prop.1 e.castSucc_lt_succ
  change (c.val e.castSucc : ℕ) + ((c.val e.succ : ℕ) - (c.val e.castSucc : ℕ)) =
    (c.val e.succ : ℕ)
  omega

variable {K : Type*} [CommRing K] {M N L : Type*}
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup L] [Module K L]

private def subpathValue (f : PathMap K l M N) (x : Fin l → Fin l → M)
    {i j : Fin l} (S : IncreasingPath i j) (a b : Fin l) : N :=
  if h : a ∈ S.val ∧ b ∈ S.val ∧ a < b then evaluate f (S.restrict h.1 h.2.1 h.2.2).vertex x
  else 0

private theorem subpathValue_cut {i j : Fin l} (S : IncreasingPath i j) (d : CutData S.arity)
    (e : Fin (d.1.val + 1)) (f : PathMap K l M N) (x : Fin l → Fin l → M) :
    subpathValue f x S (S.vertex (d.2.val e.castSucc)) (S.vertex (d.2.val e.succ)) =
      evaluate f ((FunctorComponents.block d.2 e).innerPath S.vertex) x := by
  let b := FunctorComponents.block d.2 e
  have hb := cutBlock_pos d.2 e
  have he₁ := cutBlock_first d.2 e
  have he₂ := cutBlock_last d.2 e
  have h (a b : Fin (S.arity + 1)) {hab : a < b} :
      subpathValue f x S (S.vertex a) (S.vertex b) =
        evaluate f (S.restrict (S.mem a) (S.mem b) (S.vertex.strictMono hab)).vertex x := by
    rw [subpathValue, dite_eq_left ⟨S.mem a, S.mem b, S.vertex.strictMono hab⟩]
  rw [h _ _ (hab := d.2.prop.1 e.castSucc_lt_succ)]
  symm
  refine evaluate_eq f _ _ (inner_strictMono b S.vertex.strictMono) ?_ x
  refine (inner_range S b hb).trans ?_
  apply congrArg (fun A : Finset (Fin l) ↦ (A : Set (Fin l)))
  change S.val ∩ Icc (S.vertex (blockFirst b)) (S.vertex (blockLast b)) =
    S.val ∩ Icc (S.vertex (d.2.val e.castSucc)) (S.vertex (d.2.val e.succ))
  rw [he₁, he₂]

private theorem pathSum_target (g : PathMap K l N L) (f : PathMap K l M N)
    (x : Fin l → Fin l → M) (i j : Fin l) :
    pathSum g (pathSum f x) i j =
      ∑ S : IncreasingPath i j, ∑ k : Fin S.arity,
        ∑ c : FunctorComponents.Cuts S.arity (k.val + 1),
          g (S.vertex ∘ c.val) (fun e ↦
            evaluate f ((FunctorComponents.block c e).innerPath S.vertex) x) := by
  rw [pathSum_comp]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← Fintype.sum_sigma']
  symm
  refine Fintype.sum_equiv (cutEquiv S) _ _ fun d ↦ ?_
  let P := (cutToPath S d).val
  have hP : P.val ⊆ S.val := (cutToPath S d).prop
  change g (S.vertex ∘ d.2.val) (fun e ↦
      evaluate f ((FunctorComponents.block d.2 e).innerPath S.vertex) x) =
    g P.vertex (fun e ↦ evaluate f (S.restrictEdges P hP e).vertex x)
  rw [← show evaluate g P.vertex (subpathValue f x S) =
      g P.vertex (fun e ↦ evaluate f (S.restrictEdges P hP e).vertex x) from by
    unfold evaluate
    congr 1
    funext e
    rw [subpathValue, dite_eq_left ⟨hP (P.left_mem e), hP (P.right_mem e), P.left_lt_right e⟩]
    rfl]
  rw [← evaluate_eq g P _ (S.vertex.strictMono.comp d.2.prop.1) (cutToPath_range S d)]
  unfold evaluate
  congr 1
  funext e
  exact (subpathValue_cut S d e f x).symm

end TargetExpression

section FunctorEquations

open scoped Classical

universe w u v u' v'

variable {K : Type w} [CommRing K] [CharP K 2]
  {O : Type u} {O' : Type u'} {Q : ParityLinearQuiver.{u, v, w} K O}
  {Q' : ParityLinearQuiver.{u', v', w} K O'} {C : AInfinityCategory Q}
  {D : AInfinityCategory Q'} (F : C.ParityFunctor D)

private theorem extend_first (X Y : O) (x : Q.hom X Y) :
    F.component.extend ![X, Y] ![Q.ι X Y x] =
      Q'.ι (F.obj X) (F.obj Y) (F.component.first X Y x) := by
  let a : ∀ e : Fin 1, Q.hom (![X, Y] e.castSucc) (![X, Y] e.succ) :=
    Fin.snoc (fun e ↦ e.elim0) x
  have h : ![Q.ι X Y x] =
      fun e : Fin 1 ↦ Q.ι (![X, Y] e.castSucc) (![X, Y] e.succ) (a e) := by
    funext e
    fin_cases e
    rfl
  rw [h, FunctorComponents.extend_included]
  rfl

private theorem extend_second (X Y Z : O) (x : Q.hom X Y) (y : Q.hom Y Z) :
    F.component.extend ![X, Y, Z] ![Q.ι X Y x, Q.ι Y Z y] =
      Q'.ι (F.obj X) (F.obj Z) (F.component.second x y) := by
  let a : ∀ e : Fin 2, Q.hom (![X, Y, Z] e.castSucc) (![X, Y, Z] e.succ) :=
    Fin.cons x (Fin.snoc (fun e ↦ e.elim0) y)
  have h : ![Q.ι X Y x, Q.ι Y Z y] =
      fun e : Fin 2 ↦ Q.ι (![X, Y, Z] e.castSucc) (![X, Y, Z] e.succ) (a e) := by
    funext e
    fin_cases e <;> rfl
  rw [h, FunctorComponents.extend_included]
  rfl

private theorem sourceTerm_eq {n : ℕ} {X : Fin (n + 1) → O} {b : AInfinityBlock n}
    {x : Fin n → Q.ambient} {I : Fin (b.length + 1) → O} {J : Fin (b.outerArity + 1) → O}
    {y : Fin b.length → Q.ambient} {z : Q.ambient → Fin b.outerArity → Q.ambient}
    (hi : b.innerPath X = I) (hj : b.outerPath X = J)
    (hy : b.innerInputs x = y) (hz : ∀ a, b.replaceInputs x a = z a) :
    F.component.extend (b.outerPath X)
        (b.replaceInputs x (C.m.extend (b.innerPath X) (b.innerInputs x))) =
      F.component.extend J (z (C.m.extend I y)) := by
  rw [hi, hj, hy, hz]

private theorem sourceSum_one (X Y : O) (f : Q.ambient) :
    F.component.sourceSum C ![X, Y] ![f] =
      F.component.extend ![X, Y] ![C.m.extend ![X, Y] ![f]] := by
  unfold FunctorComponents.sourceSum
  rw [Fin.sum_univ_one]
  let term (b : AInfinityBlock 1) :=
    F.component.extend (b.outerPath ![X, Y])
      (b.replaceInputs ![f] (C.m.extend (b.innerPath ![X, Y]) (b.innerInputs ![f])))
  change (∑ p : Fin 1, term ⟨1, p⟩) = _
  rw [Fin.sum_univ_one]
  refine sourceTerm_eq F (n := 1) (b := ⟨1, 0⟩) (I := ![X, Y]) (J := ![X, Y])
    (y := ![f]) (z := fun a ↦ ![a]) ?_ ?_ ?_ ?_
  all_goals
    try intro a
    funext e
    fin_cases e <;> rfl

private theorem sourceSum_two (X Y Z : O) (f g : Q.ambient) :
    F.component.sourceSum C ![X, Y, Z] ![f, g] =
      F.component.extend ![X, Y, Z] ![C.m.extend ![X, Y] ![f], g] +
      F.component.extend ![X, Y, Z] ![f, C.m.extend ![Y, Z] ![g]] +
      F.component.extend ![X, Z] ![C.m.extend ![X, Y, Z] ![f, g]] := by
  unfold FunctorComponents.sourceSum
  rw [Fin.sum_univ_two]
  let term (b : AInfinityBlock 2) :=
    F.component.extend (b.outerPath ![X, Y, Z])
      (b.replaceInputs ![f, g]
        (C.m.extend (b.innerPath ![X, Y, Z]) (b.innerInputs ![f, g])))
  change ((∑ p : Fin 2, term ⟨1, p⟩) + ∑ p : Fin 1, term ⟨2, p⟩) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_one]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine sourceTerm_eq F (n := 2) (b := ⟨1, 0⟩) (I := ![X, Y]) (J := ![X, Y, Z])
      (y := ![f]) (z := fun a ↦ ![a, g]) ?_ ?_ ?_ ?_
    all_goals
      try intro a
      funext e
      fin_cases e <;> rfl
  · refine sourceTerm_eq F (n := 2) (b := ⟨1, 1⟩) (I := ![Y, Z]) (J := ![X, Y, Z])
      (y := ![g]) (z := fun a ↦ ![f, a]) ?_ ?_ ?_ ?_
    all_goals
      try intro a
      funext e
      fin_cases e <;> rfl
  · refine sourceTerm_eq F (n := 2) (b := ⟨2, 0⟩) (I := ![X, Y, Z]) (J := ![X, Z])
      (y := ![f, g]) (z := fun a ↦ ![a]) ?_ ?_ ?_ ?_
    all_goals
      try intro a
      funext e
      fin_cases e <;> rfl

private theorem cuts_one_unique {n : ℕ} (c d : FunctorComponents.Cuts n 1) : c = d := by
  apply Subtype.ext
  funext e
  fin_cases e
  · exact c.prop.2.1.trans d.prop.2.1.symm
  · exact c.prop.2.2.trans d.prop.2.2.symm

private theorem cuts_two_unique (c : FunctorComponents.Cuts 2 2) : c.val = id := by
  funext e
  fin_cases e
  · exact c.prop.2.1
  · have h₁ : c.val 0 < c.val 1 := c.prop.1 (by decide)
    have h₂ : c.val 1 < c.val 2 := c.prop.1 (by decide)
    have h₀ : c.val 0 = 0 := c.prop.2.1
    have h₃ : c.val 2 = 2 := c.prop.2.2
    rw [h₀] at h₁
    rw [h₃] at h₂
    apply Fin.ext
    change (c.val 1 : ℕ) = 1
    change 0 < (c.val 1 : ℕ) at h₁
    change (c.val 1 : ℕ) < 2 at h₂
    omega
  · exact c.prop.2.2

private theorem targetSum_one (X Y : O) (f : Q.ambient) :
    F.component.targetSum D ![X, Y] ![f] =
      D.m.extend ![F.obj X, F.obj Y] ![F.component.extend ![X, Y] ![f]] := by
  let c : FunctorComponents.Cuts 1 1 := ⟨id, strictMono_id, rfl, rfl⟩
  unfold FunctorComponents.targetSum
  rw [Fin.sum_univ_one]
  let term (d : FunctorComponents.Cuts 1 1) :=
    D.m.extend (F.obj ∘ ![X, Y] ∘ d.val) (fun e ↦
      F.component.extend ((FunctorComponents.block d e).innerPath ![X, Y])
        ((FunctorComponents.block d e).innerInputs ![f]))
  change (∑ d, term d) = _
  rw [Fintype.sum_eq_single c fun d hd ↦ (hd (cuts_one_unique d c)).elim]
  unfold term
  have h : F.obj ∘ ![X, Y] ∘ c.val = ![F.obj X, F.obj Y] := by
    funext e
    fin_cases e <;> rfl
  rw [h]
  congr 1
  funext e
  fin_cases e
  congr 1
  · congr 1
    funext a
    fin_cases a <;> rfl
  · funext a
    fin_cases a
    rfl

private theorem targetSum_two (X Y Z : O) (f g : Q.ambient) :
    F.component.targetSum D ![X, Y, Z] ![f, g] =
      D.m.extend ![F.obj X, F.obj Z] ![F.component.extend ![X, Y, Z] ![f, g]] +
      D.m.extend ![F.obj X, F.obj Y, F.obj Z]
        ![F.component.extend ![X, Y] ![f], F.component.extend ![Y, Z] ![g]] := by
  let c : FunctorComponents.Cuts 2 1 :=
    ⟨![0, 2], by rw [Fin.strictMono_iff_lt_succ]; intro e; fin_cases e; decide, rfl, rfl⟩
  let d : FunctorComponents.Cuts 2 2 := ⟨id, strictMono_id, rfl, rfl⟩
  unfold FunctorComponents.targetSum
  rw [Fin.sum_univ_two]
  let term {k : ℕ} (z : FunctorComponents.Cuts 2 k) :=
    D.m.extend (F.obj ∘ ![X, Y, Z] ∘ z.val) (fun e ↦
      F.component.extend ((FunctorComponents.block z e).innerPath ![X, Y, Z])
        ((FunctorComponents.block z e).innerInputs ![f, g]))
  change ((∑ z : FunctorComponents.Cuts 2 1, term z) +
    ∑ z : FunctorComponents.Cuts 2 2, term z) = _
  rw [Fintype.sum_eq_single c (fun x hx ↦ (hx (cuts_one_unique x c)).elim)]
  rw [Fintype.sum_eq_single d (fun x hx ↦ (hx (Subtype.ext (cuts_two_unique x))).elim)]
  unfold term
  refine congrArg₂ (· + ·) ?_ ?_
  · have h : F.obj ∘ ![X, Y, Z] ∘ c.val = ![F.obj X, F.obj Z] := by
      funext e
      fin_cases e <;> rfl
    rw [h]
    congr 1
    funext e
    fin_cases e
    congr 1
    · congr 1
      funext a
      fin_cases a <;> rfl
    · funext a
      fin_cases a <;> rfl
  · have h : F.obj ∘ ![X, Y, Z] ∘ d.val = ![F.obj X, F.obj Y, F.obj Z] := by
      funext e
      fin_cases e <;> rfl
    rw [h]
    congr 1
    funext e
    fin_cases e
    all_goals
      congr 1
      · congr 1
        funext a
        fin_cases a <;> rfl
      · funext a
        fin_cases a
        rfl

/-- The local A∞ functor equations in all arities, with the expanded equations
in arities one and two expressed as the corresponding path sums. -/
theorem sourceSum_eq_targetSum {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ e : Fin n, Q.hom (X e.castSucc) (X e.succ)) :
    let a := fun e ↦ Q.ι (X e.castSucc) (X e.succ) (x e)
    F.component.sourceSum C X a = F.component.targetSum D X a := by
  cases n with
  | zero => simp [FunctorComponents.sourceSum, FunctorComponents.targetSum]
  | succ n =>
    cases n with
    | zero =>
      have h : ∃ Y Z, X = ![Y, Z] := by
        refine ⟨X 0, X 1, ?_⟩
        funext e
        fin_cases e <;> rfl
      obtain ⟨Y, Z, rfl⟩ := h
      let f : Q.hom Y Z := x 0
      have hx : (fun e : Fin 1 ↦ Q.ι (![Y, Z] e.castSucc) (![Y, Z] e.succ) (x e)) =
          ![Q.ι Y Z f] := by funext e; fin_cases e; rfl
      dsimp only
      rw [hx, sourceSum_one, targetSum_one]
      simp only [ParityLinearQuiver.Operations.extend_one, extend_first, F.chain]
    | succ n =>
      cases n with
      | zero =>
        have h : ∃ Y Z W, X = ![Y, Z, W] := by
          refine ⟨X 0, X 1, X 2, ?_⟩
          funext e
          fin_cases e <;> rfl
        obtain ⟨Y, Z, W, rfl⟩ := h
        let f : Q.hom Y Z := x 0
        let g : Q.hom Z W := x 1
        have hx : (fun e : Fin 2 ↦ Q.ι (![Y, Z, W] e.castSucc) (![Y, Z, W] e.succ) (x e)) =
            ![Q.ι Y Z f, Q.ι Z W g] := by funext e; fin_cases e <;> rfl
        dsimp only
        rw [hx, sourceSum_two, targetSum_two]
        simp only [ParityLinearQuiver.Operations.extend_one,
          ParityLinearQuiver.Operations.extend_two, extend_first, extend_second, ← map_add]
        congr 1
        simpa only [add_comm, add_left_comm, add_assoc] using F.binary Y Z W f g
      | succ n => exact F.higher (by omega) X x

end FunctorEquations

section MaurerCartan

open scoped Classical
open IncreasingPath

universe w u v u' v'

variable {K : Type w} [CommRing K] [CharP K 2]
  {O : Type u} {O' : Type u'} {Q : ParityLinearQuiver.{u, v, w} K O}
  {Q' : ParityLinearQuiver.{u', v', w} K O'} {C : AInfinityCategory Q}
  {D : AInfinityCategory Q'} (F : C.ParityFunctor D)

private abbrev includeMatrix {label : Fin l → O} (δ : ∀ i j, Q.hom (label i) (label j)) :
    Fin l → Fin l → Q.ambient :=
  fun i j ↦ Q.ι (label i) (label j) (δ i j)

omit [CharP K 2] in
private theorem includeMatrix_triangular {label : Fin l → O}
    {δ : ∀ i j, Q.hom (label i) (label j)} (h : ∀ i j, j ≤ i → δ i j = 0) :
    ∀ i j, j ≤ i → includeMatrix δ i j = 0 :=
  fun i j hij ↦ by rw [includeMatrix, h i j hij, map_zero]

private abbrev operationOnPath {O : Type u} {Q : ParityLinearQuiver.{u, v, w} K O}
    (m : Q.Operations) (label : Fin l → O) : PathMap K l Q.ambient Q.ambient :=
  fun {_} v ↦ m.extend (label ∘ v)

private abbrev functorOnPath (label : Fin l → O) : PathMap K l Q.ambient Q'.ambient :=
  fun {_} v ↦ F.component.extend (label ∘ v)

omit [CharP K 2] in
private theorem reinclude {a b i j : Fin l} (label : Fin l → O)
    (ha : a = i) (hb : b = j) (x : Q.hom (label a) (label b)) :
    Q.ι (label i) (label j) (Q.π (label i) (label j) (Q.ι (label a) (label b) x)) =
      Q.ι (label a) (label b) x := by
  subst i
  subst j
  rw [Q.π_ι]

private theorem pathSum_maurerCartan (C : AInfinityCategory Q) (label : Fin l → O)
    (δ : ∀ i j, Q.hom (label i) (label j)) (hδ : ∀ i j, j ≤ i → δ i j = 0)
    (i j : Fin l) :
    pathSum (operationOnPath C.m label) (includeMatrix δ) i j =
      Q.ι (label i) (label j) (maurerCartan C label δ i j) := by
  have h := pathSum_eq_raw (operationOnPath C.m label) (includeMatrix δ)
    (includeMatrix_triangular hδ) i j
  have hproj : Q.π (label i) (label j)
      (pathSum (operationOnPath C.m label) (includeMatrix δ) i j) =
    maurerCartan C label δ i j := by
    rw [h]
    rfl
  rw [← hproj, pathSum, map_sum, map_sum]
  refine sum_congr rfl fun P _ ↦ ?_
  let X := label ∘ P.vertex
  let x (e : Fin P.arity) : Q.hom (X e.castSucc) (X e.succ) := δ (P.left e) (P.right e)
  change C.m.extend X (fun e ↦ Q.ι _ _ (x e)) =
    Q.ι (label i) (label j) (Q.π (label i) (label j) (C.m.extend X (fun e ↦ Q.ι _ _ (x e))))
  rw [C.m.extend_included X x]
  exact (reinclude label P.vertex_zero P.vertex_last _).symm

private theorem pathSum_mapTwisting (T : C.OneSidedTwistedComplex) (i j : Fin T.length) :
    pathSum (functorOnPath F T.label) (includeMatrix T.δ) i j =
      Q'.ι (F.obj (T.label i)) (F.obj (T.label j)) (mapTwisting F T i j) := by
  have h := pathSum_eq_raw (functorOnPath F T.label) (includeMatrix T.δ)
    (includeMatrix_triangular T.triangular) i j
  have hproj : Q'.π (F.obj (T.label i)) (F.obj (T.label j))
      (pathSum (functorOnPath F T.label) (includeMatrix T.δ) i j) =
    mapTwisting F T i j := by
    rw [h]
    rfl
  rw [← hproj, pathSum, map_sum, map_sum]
  refine sum_congr rfl fun P _ ↦ ?_
  let X := T.label ∘ P.vertex
  let x (e : Fin P.arity) : Q.hom (X e.castSucc) (X e.succ) :=
    T.δ (P.left e) (P.right e)
  let val := F.component.extend X (fun e ↦ Q.ι _ _ (x e))
  change val = Q'.ι (F.obj (T.label i)) (F.obj (T.label j))
    (Q'.π (F.obj (T.label i)) (F.obj (T.label j)) val)
  unfold val
  rw [F.component.extend_included X x]
  exact (reinclude (F.obj ∘ T.label) P.vertex_zero P.vertex_last _).symm

private theorem functor_pathSum_eq (label : Fin l → O)
    (δ : ∀ i j, Q.hom (label i) (label j)) (i j : Fin l) :
    pathSum (operationOnPath D.m (F.obj ∘ label))
        (pathSum (functorOnPath F label) (includeMatrix δ)) i j =
      ∑ P : IncreasingPath i j, ∑ e : Fin P.arity,
        atEdge (functorOnPath F label P.vertex) e
          (fun a ↦ includeMatrix δ (P.left a) (P.right a))
          (pathSum (operationOnPath C.m label) (includeMatrix δ) (P.left e) (P.right e)) := by
  rw [pathSum_target, pathSum_source]
  refine sum_congr rfl fun P _ ↦ ?_
  exact (sourceSum_eq_targetSum F (label ∘ P.vertex)
    (fun e ↦ δ (P.left e) (P.right e))).symm

/-- Summing the Stasheff identity over increasing paths gives the first variation of the
Maurer–Cartan sum in the direction of its own curvature defect. -/
theorem maurerCartan_firstVariation_eq_zero (C : AInfinityCategory Q) (label : Fin l → O)
    (δ : ∀ i j, Q.hom (label i) (label j)) (hδ : ∀ i j, j ≤ i → δ i j = 0)
    (i j : Fin l) :
    (∑ P : IncreasingPath i j, ∑ e : Fin P.arity,
      ((C.m.extend (label ∘ P.vertex)).toLinearMap
        (fun a ↦ Q.ι _ _ (δ (P.left a) (P.right a))) e)
        (Q.ι _ _ (maurerCartan C label δ (P.left e) (P.right e)))) = 0 := by
  change (∑ P : IncreasingPath i j, ∑ e : Fin P.arity,
      atEdge (operationOnPath C.m label P.vertex) e
        (fun a ↦ includeMatrix δ (P.left a) (P.right a))
        (includeMatrix (maurerCartan C label δ) (P.left e) (P.right e))) = 0
  simp_rw [← pathSum_maurerCartan C label δ hδ]
  rw [pathSum_source]
  refine sum_eq_zero fun P _ ↦ ?_
  have he := C.positiveStasheff_eq_zero (label ∘ P.vertex) (fun e ↦ δ (P.left e) (P.right e))
  simp only [ParityLinearQuiver.Operations.positiveStasheff,
    ParityLinearQuiver.Operations.insertion_apply] at he
  convert he using 1
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rfl

/-- The pushed-forward twisting matrix satisfies the Maurer–Cartan equation. -/
theorem mapTwisting_equation (T : C.OneSidedTwistedComplex) (i j : Fin T.length) :
    maurerCartan D (F.obj ∘ T.label) (mapTwisting F T) i j = 0 := by
  apply (Q'.inclusion_injective _ _)
  rw [map_zero]
  let label := F.obj ∘ T.label
  change Q'.ι (label i) (label j) (maurerCartan D label (mapTwisting F T) i j) = 0
  rw [← pathSum_maurerCartan D label (mapTwisting F T) (mapTwisting_triangular F T) i j]
  have hmatrix : includeMatrix (label := label) (mapTwisting F T) =
      pathSum (functorOnPath F T.label) (includeMatrix T.δ) := by
    funext a b
    exact (pathSum_mapTwisting F T a b).symm
  change pathSum (operationOnPath D.m (F.obj ∘ T.label))
    (includeMatrix (label := label) (mapTwisting F T)) i j = 0
  rw [hmatrix, functor_pathSum_eq F T.label T.δ i j]
  refine sum_eq_zero fun P _ ↦ sum_eq_zero fun e _ ↦ ?_
  rw [pathSum_maurerCartan C T.label T.δ T.triangular, T.equation, map_zero, map_zero]

/-- Push a one-sided twisted complex forward along a parity-graded A∞ functor, keeping its
summand shifts and using the finite functor path sum as its twisting matrix. -/
@[expose]
def map (T : C.OneSidedTwistedComplex) : D.OneSidedTwistedComplex where
  length := T.length
  label := F.obj ∘ T.label
  shift := T.shift
  δ := mapTwisting F T
  triangular := mapTwisting_triangular F T
  degree := mapTwisting_degree F T
  equation := mapTwisting_equation F T

end MaurerCartan

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
