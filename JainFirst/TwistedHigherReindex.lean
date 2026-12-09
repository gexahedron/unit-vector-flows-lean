module

public import JainFirst.TwistedHigherPaths
import all JainFirst.TwistedComplexBlockPaths
import all JainFirst.TwistedComplexHom
import all JainFirst.TwistedComplexPathSums
import all JainFirst.TwistedHigherPaths

/-!
# Reindexing paths by their visited blocks

For the target functor equation the blocks visited by an outer path determine the cuts.
For each cut, the corresponding paths are the consecutive paths in the compressed list.
-/

public noncomputable section

open Finset
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex.HigherPath

variable {n m : ℕ} {len : Fin (n + 1) → ℕ}

/-- The block indices occurring among the vertices of a path. -/
def support {a b : Vertex len} (P : IncreasingPath a b) : Finset (Fin (n + 1)) :=
  P.val.image block

private theorem mem_support_iff {a b : Vertex len} (P : IncreasingPath a b) (t : Fin (n + 1)) :
    t ∈ support (len := len) P ↔ ∃ i : Fin (P.arity + 1), block (P.vertex i) = t := by
  simp only [support, mem_image]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨i, rfl⟩ := P.range_vertex.symm ▸ (show a ∈ (P.val : Set (Vertex len)) from ha)
    exact ⟨i, h⟩
  · rintro ⟨i, rfl⟩
    exact ⟨P.vertex i, P.mem i, rfl⟩

/-- A path from the first block to the last advances by consecutive blocks exactly
when it visits every block. -/
theorem consecutive_iff_support {a b : Vertex len}
    (P : IncreasingPath a b) (ha : block a = 0) (hb : block b = Fin.last n) :
    Consecutive (len := len) P ↔ support (len := len) P = univ := by
  constructor
  · intro hP
    apply eq_univ_of_forall
    intro t
    apply (mem_support_iff P t).mpr
    by_cases ht : t = Fin.last n
    · exact ⟨Fin.last _, by rw [P.vertex_last, hb, ht]⟩
    · let k : Fin n := ⟨t.val, (Fin.le_last t).lt_of_ne ht⟩
      obtain ⟨e, he⟩ := (crossingEquiv P hP ha hb).surjective k
      change crossingIndex P e = k at he
      refine ⟨e.val.castSucc, ?_⟩
      change block (P.left e.val) = t
      rw [← crossingIndex_castSucc P e, he]
      rfl
  · intro hP e
    by_contra! h
    let t : Fin (n + 1) := ⟨(block (P.left e) : ℕ) + 1, by
      have := (block (P.right e)).isLt
      omega⟩
    obtain ⟨i, hi⟩ := (mem_support_iff P t).mp (hP.symm ▸ mem_univ t)
    have hleft : block (P.left e) < block (P.vertex i) := by
      rw [hi]
      exact Nat.lt_succ_self _
    have hright : block (P.vertex i) < block (P.right e) := by
      rw [hi]
      exact h
    have h₁ : P.left e < P.vertex i :=
      lt_of_not_ge (fun hle ↦ hleft.not_ge (block_monotone hle))
    have h₂ : P.vertex i < P.right e :=
      lt_of_not_ge (fun hle ↦ hright.not_ge (block_monotone hle))
    exact (P.no_vertex_between e (P.mem i)) (mem_Ioo.mpr ⟨h₁, h₂⟩)

private def embedVertex (c : Fin (m + 1) ↪o Fin (n + 1))
    (a : Vertex (len ∘ c)) : Vertex len :=
  vertex (c (block a)) (position a)

private theorem embedVertex_vertex (c : Fin (m + 1) ↪o Fin (n + 1))
    (t : Fin (m + 1)) (i : Fin (len (c t))) :
    embedVertex (len := len) c (vertex (len := len ∘ c) t i) =
      vertex (len := len) (c t) i := by
  unfold embedVertex block position vertex
  rw [finSigmaFinEquiv.symm_apply_apply]

/-- Selecting an increasing subsequence of blocks embeds its vertices in the original order. -/
def blockEmbedding (c : Fin (m + 1) ↪o Fin (n + 1)) :
    Vertex (len ∘ c) ↪o Vertex len :=
  OrderEmbedding.ofStrictMono (embedVertex c) <| by
    intro a b hab
    obtain ⟨⟨s, i⟩, rfl⟩ := (finSigmaFinEquiv (n := len ∘ c)).surjective a
    obtain ⟨⟨t, j⟩, rfl⟩ := (finSigmaFinEquiv (n := len ∘ c)).surjective b
    change vertex (len := len ∘ c) s i < vertex (len := len ∘ c) t j at hab
    change embedVertex c (vertex (len := len ∘ c) s i) <
      embedVertex c (vertex (len := len ∘ c) t j)
    rw [embedVertex_vertex, embedVertex_vertex, vertex_lt_vertex_iff]
    rcases (vertex_lt_vertex_iff s t i j).mp hab with h | ⟨h, hpos⟩
    · exact Or.inl (c.strictMono h)
    · exact Or.inr ⟨congrArg c h, hpos⟩

/-- The block embedding preserves positions inside selected blocks. -/
@[simp]
theorem blockEmbedding_vertex (c : Fin (m + 1) ↪o Fin (n + 1))
    (t : Fin (m + 1)) (i : Fin (len (c t))) :
    blockEmbedding (len := len) c (vertex (len := len ∘ c) t i) =
      vertex (len := len) (c t) i :=
  embedVertex_vertex c t i

/-- The block of an embedded vertex is the image of its original block. -/
@[simp]
theorem block_blockEmbedding (c : Fin (m + 1) ↪o Fin (n + 1))
    (a : Vertex (len ∘ c)) :
    block (len := len) (blockEmbedding c a) = c (block (len := len ∘ c) a) := by
  change block (vertex (c (block a)) (position a)) = _
  rw [block_vertex]

/-- The range of a block embedding consists of all vertices in the selected blocks. -/
theorem mem_range_blockEmbedding (c : Fin (m + 1) ↪o Fin (n + 1)) (a : Vertex len) :
    a ∈ Set.range (blockEmbedding (len := len) c) ↔ block a ∈ Set.range c := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨block v, (block_blockEmbedding c v).symm⟩
  · rintro ⟨t, ht⟩
    obtain ⟨⟨s, i⟩, rfl⟩ := (finSigmaFinEquiv (n := len)).surjective a
    change c t = block (vertex (len := len) s i) at ht
    rw [block_vertex] at ht
    subst s
    exact ⟨vertex (len := len ∘ c) t i, blockEmbedding_vertex c t i⟩

private def pathInRangeEquiv {l r : ℕ} (e : Fin l ↪o Fin r) (a b : Fin l) :
    IncreasingPath a b ≃
      {P : IncreasingPath (e a) (e b) // ∀ x ∈ P.val, x ∈ Set.range e} := by
  let image (P : IncreasingPath a b) :
      {P : IncreasingPath (e a) (e b) // ∀ x ∈ P.val, x ∈ Set.range e} :=
    ⟨mapPath e P, fun x hx ↦ by
      obtain ⟨y, -, h⟩ := mem_map.mp hx
      exact ⟨y, h⟩⟩
  refine Equiv.ofBijective image ⟨?_, ?_⟩
  · intro P R h
    apply Subtype.ext
    exact Finset.map_injective e.toEmbedding (congrArg (fun S ↦ S.val.val) h)
  · rintro ⟨P, hP⟩
    let s := univ.filter fun x ↦ e x ∈ P.val
    let R : IncreasingPath a b := ⟨s, by
      intro x hx
      have h := mem_Icc.mp (P.prop.1 (mem_filter.mp hx).2)
      exact mem_Icc.mpr ⟨e.le_iff_le.mp h.1, e.le_iff_le.mp h.2⟩,
      mem_filter.mpr ⟨mem_univ _, P.prop.2.1⟩,
      mem_filter.mpr ⟨mem_univ _, P.prop.2.2.1⟩, e.lt_iff_lt.mp P.prop.2.2.2⟩
    refine ⟨R, Subtype.ext (Subtype.ext ?_)⟩
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hy).2
    · intro hx
      obtain ⟨y, rfl⟩ := hP x hx
      exact mem_map.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩

private theorem support_mapPath (c : Fin (m + 1) ↪o Fin (n + 1))
    {a b : Vertex (len ∘ c)} (P : IncreasingPath a b) :
    support (mapPath (blockEmbedding (len := len) c) P) =
      (support (len := len ∘ c) P).image c := by
  ext t
  simp only [support, mapPath, mem_image, mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, he⟩
    exact ⟨block a, ⟨a, ha, rfl⟩, (block_blockEmbedding c a).symm.trans he⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, he⟩
    exact ⟨blockEmbedding c a, ⟨a, ha, rfl⟩, (block_blockEmbedding c a).trans he⟩

/-- Increasing paths visiting exactly the chosen blocks correspond to consecutive paths
in those blocks, with all summand positions inside the chosen blocks retained. -/
def consecutivePathEquiv (c : Fin (m + 1) ↪o Fin (n + 1))
    (a b : Vertex (len ∘ c)) (ha : block a = 0) (hb : block b = Fin.last m) :
    {P : IncreasingPath a b // Consecutive (len := len ∘ c) P} ≃
      {P : IncreasingPath (blockEmbedding (len := len) c a) (blockEmbedding c b) //
        support P = univ.image c} := by
  let E := pathInRangeEquiv (blockEmbedding (len := len) c) a b
  have hRange (P : IncreasingPath (blockEmbedding (len := len) c a) (blockEmbedding c b))
      (hP : support P = univ.image c) (x) (hx : x ∈ P.val) :
      x ∈ Set.range (blockEmbedding (len := len) c) := by
    apply (mem_range_blockEmbedding c x).mpr
    have hmem : block x ∈ support P := mem_image.mpr ⟨x, hx, rfl⟩
    rw [hP] at hmem
    obtain ⟨t, -, ht⟩ := mem_image.mp hmem
    exact ⟨t, ht⟩
  have hMatch (P : IncreasingPath a b) :
      Consecutive (len := len ∘ c) P ↔ support (E P).val = univ.image c := by
    change Consecutive P ↔ support (mapPath (blockEmbedding c) P) = univ.image c
    rw [consecutive_iff_support P ha hb, support_mapPath]
    exact (Finset.image_inj c.injective).symm
  refine Equiv.ofBijective
    (fun P ↦ ⟨(E P.val).val, (hMatch P.val).mp P.prop⟩) ⟨?_, ?_⟩
  · intro P R h
    apply Subtype.ext
    apply E.injective
    have hv := congrArg Subtype.val h
    exact Subtype.ext hv
  · intro P
    obtain ⟨R, hR⟩ := E.surjective ⟨P.val, hRange P.val P.prop⟩
    have h := congrArg Subtype.val hR
    have he := (congrArg (support (len := len)) h).trans P.prop
    exact ⟨⟨R, (hMatch R).mpr he⟩, Subtype.ext h⟩

private def supportPath {a b : Vertex len} (ha : block a = 0) (hb : block b = Fin.last n)
    (hn : 0 < n) (P : IncreasingPath a b) : IncreasingPath (0 : Fin (n + 1)) (Fin.last n) :=
  ⟨support P, fun _ _ ↦ mem_Icc.mpr ⟨Fin.zero_le _, Fin.le_last _⟩,
    mem_image.mpr ⟨a, P.prop.2.1, ha⟩, mem_image.mpr ⟨b, P.prop.2.2.1, hb⟩, hn⟩

private def cutSupport (d : CutData n) : IncreasingPath (0 : Fin (n + 1)) (Fin.last n) :=
  ⟨univ.image d.2.val, fun _ _ ↦ mem_Icc.mpr ⟨Fin.zero_le _, Fin.le_last _⟩,
    mem_image.mpr ⟨0, mem_univ _, d.2.prop.2.1⟩,
    mem_image.mpr ⟨Fin.last _, mem_univ _, d.2.prop.2.2⟩, by
      have h := d.1.isLt
      change 0 < n
      omega⟩

private def cutSupportEquiv (n : ℕ) :
    CutData n ≃ IncreasingPath (0 : Fin (n + 1)) (Fin.last n) := by
  refine Equiv.ofBijective cutSupport ⟨?_, ?_⟩
  · rintro ⟨k, c⟩ ⟨l, d⟩ h
    have hcard (e : CutData n) : (cutSupport e).val.card = e.1.val + 1 + 1 := by
      simp only [cutSupport, card_image_of_injective _ e.2.prop.1.injective, card_univ,
        Fintype.card_fin]
    have hkl : k = l := Fin.ext (by
      simpa only [hcard, Nat.add_right_cancel_iff] using
        congrArg (fun P : IncreasingPath (0 : Fin (n + 1)) (Fin.last n) ↦ P.val.card) h)
    subst l
    have hr : Set.range c.val = Set.range d.val := by
      have he := congrArg Subtype.val h
      ext t
      simpa only [cutSupport, mem_coe, mem_image, mem_univ, true_and, Set.mem_range] using
        Iff.of_eq (congrArg (fun s : Finset (Fin (n + 1)) ↦ t ∈ s) he)
    exact congrArg (Sigma.mk k) (Subtype.ext ((c.prop.1.range_inj_of_wellFoundedLT d.prop.1).mp hr))
  · intro P
    have hcard := Finset.card_le_univ P.val
    rw [P.card_eq, Fintype.card_fin] at hcard
    have hpos := P.arity_pos
    let k : Fin n := ⟨P.arity - 1, by omega⟩
    have hk : k.val + 1 = P.arity := Nat.sub_add_cancel hpos
    let e := Fin.castOrderIso (congrArg (· + 1) hk)
    let c : FunctorComponents.Cuts n (k.val + 1) :=
      ⟨P.vertex ∘ e, P.vertex.strictMono.comp e.strictMono,
        by rw [Function.comp_apply, show e 0 = 0 from Fin.ext rfl, P.vertex_zero],
        by rw [Function.comp_apply, show e (Fin.last _) = Fin.last _ from Fin.ext hk,
          P.vertex_last]⟩
    refine ⟨⟨k, c⟩, Subtype.ext ?_⟩
    apply Finset.coe_injective
    change (↑(univ.image (P.vertex ∘ e)) : Set (Fin (n + 1))) =
      (↑P.val : Set (Fin (n + 1)))
    rw [coe_image, coe_univ, Set.image_univ, e.surjective.range_comp, P.range_vertex]

/-- In a sum over outer paths, the cuts are exactly the increasing list of visited blocks.
The inner sum for a cut is over the paths having that set of visited blocks. -/
theorem sum_paths_by_cuts {M : Type*} [AddCommMonoid M] {a b : Vertex len}
    (ha : block a = 0) (hb : block b = Fin.last n) (hn : 0 < n) (f : IncreasingPath a b → M) :
    (∑ P : IncreasingPath a b, f P) =
      ∑ k : Fin n, ∑ c : FunctorComponents.Cuts n (k.val + 1),
        ∑ P : {P : IncreasingPath a b // support (len := len) P = univ.image c.val}, f P.val := by
  rw [← Fintype.sum_sigma']
  calc
    _ = ∑ S : IncreasingPath (0 : Fin (n + 1)) (Fin.last n),
        ∑ P : {P : IncreasingPath a b // supportPath ha hb hn P = S}, f P.val :=
      (Fintype.sum_fiberwise (supportPath ha hb hn) f).symm
    _ = _ := by
      refine Fintype.sum_equiv (cutSupportEquiv n).symm _ _ fun S ↦ ?_
      let c := (cutSupportEquiv n).symm S
      have hS : univ.image c.2.val = S.val :=
        congrArg Subtype.val ((cutSupportEquiv n).apply_symm_apply S)
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun P ↦
        ⟨fun h ↦ (congrArg Subtype.val h).trans hS.symm,
          fun h ↦ Subtype.ext (h.trans hS)⟩) _ _ fun _ ↦ rfl

private theorem not_mem_support_between {a b : Vertex len} (P : IncreasingPath a b)
    (e : Fin P.arity) {t : Fin (n + 1)}
    (h₁ : block (P.left e) < t) (h₂ : t < block (P.right e)) :
    t ∉ support (len := len) P := by
  intro ht
  obtain ⟨i, hi⟩ := (mem_support_iff P t).mp ht
  have hl : P.left e < P.vertex i := lt_of_not_ge (fun h ↦
    h₁.not_ge (hi ▸ block_monotone h))
  have hr : P.vertex i < P.right e := lt_of_not_ge (fun h ↦
    h₂.not_ge (hi ▸ block_monotone h))
  exact (P.no_vertex_between e (P.mem i)) (mem_Ioo.mpr ⟨hl, hr⟩)

private theorem exists_edge_skipping {a b : Vertex len} (P : IncreasingPath a b)
    (ha : block a = 0) (hb : block b = Fin.last n)
    {t : Fin (n + 1)} (ht : t ∉ support (len := len) P) :
    ∃ e : Fin P.arity, block (P.left e) < t ∧ t < block (P.right e) := by
  have hne (i : Fin (P.arity + 1)) : block (P.vertex i) ≠ t :=
    fun he ↦ ht ((mem_support_iff P t).mpr ⟨i, he⟩)
  have hends : t ∈ Set.Icc (block (P.vertex 0)) (block (P.vertex (Fin.last P.arity))) := by
    rw [P.vertex_zero, P.vertex_last, ha, hb]
    exact ⟨Fin.zero_le t, Fin.le_last t⟩
  obtain ⟨e, hl, hr⟩ := TauCeti.exists_mem_Icc_castSucc_succ (block ∘ P.vertex)
    P.arity_pos.ne' hends
  exact ⟨e, hl.lt_of_ne (hne e.castSucc), hr.lt_of_ne (hne e.succ).symm⟩

private theorem right_block_le_left_block {a b : Vertex len} (P : IncreasingPath a b)
    {e f : Fin P.arity} (h : e < f) : block (P.right e) ≤ block (P.left f) :=
  block_monotone (P.vertex.monotone (show e.succ ≤ f.castSucc from h))

/-- If every step except the marked edge advances by consecutive blocks, then the
visited list omits precisely the blocks strictly between that edge's endpoint blocks. -/
theorem consecutive_except_iff_support {a b : Vertex len} (P : IncreasingPath a b)
    (ha : block a = 0) (hb : block b = Fin.last n) (e : Fin P.arity) :
    (∀ f : Fin P.arity, f ≠ e → (block (P.right f) : ℕ) ≤ (block (P.left f) : ℕ) + 1) ↔
      support (len := len) P = univ \ Ioo (block (P.left e)) (block (P.right e)) := by
  constructor
  · intro h
    ext t
    simp only [mem_sdiff, mem_univ, true_and]
    refine ⟨fun ht hs ↦ ?_, fun ht ↦ ?_⟩
    · obtain ⟨hl, hr⟩ := mem_Ioo.mp hs
      exact not_mem_support_between P e hl hr ht
    · by_contra hskip
      obtain ⟨f, hl, hr⟩ := exists_edge_skipping P ha hb hskip
      have hfe : f ≠ e := fun hf ↦ ht (mem_Ioo.mpr ⟨hf ▸ hl, hf ▸ hr⟩)
      have hstep := h f hfe
      change (block (P.left f) : ℕ) < t at hl
      change (t : ℕ) < block (P.right f) at hr
      omega
  · intro h f hfe
    by_contra! hstep
    let t : Fin (n + 1) := ⟨(block (P.left f) : ℕ) + 1, by
      have := (block (P.right f)).isLt
      omega⟩
    have hl : block (P.left f) < t := Nat.lt_succ_self _
    have hr : t < block (P.right f) := hstep
    have hn := not_mem_support_between P f hl hr
    rw [h] at hn
    have ht : t ∈ Ioo (block (P.left e)) (block (P.right e)) := by
      simpa only [mem_sdiff, mem_univ, true_and, not_not] using hn
    obtain ⟨ht₁, ht₂⟩ := mem_Ioo.mp ht
    rcases lt_or_gt_of_ne hfe with hlt | hgt
    · exact (hr.trans_le (right_block_le_left_block P hlt)).not_ge ht₁.le
    · exact (ht₂.trans_le (right_block_le_left_block P hgt)).not_ge hl.le

/-- The path on a list with one interval of blocks collapsed has a unique edge
crossing the collapsed interval. -/
theorem existsUnique_collapsed_edge {a b : Vertex len} (P : IncreasingPath a b)
    (ha : block a = 0) (hb : block b = Fin.last n) (p q : Fin (n + 1)) (hpq : p < q)
    (hP : support (len := len) P = univ \ Ioo p q) :
    ∃! e : Fin P.arity, block (P.left e) = p ∧ block (P.right e) = q := by
  have hp : p ∈ support P := by simp [hP]
  have hq : q ∈ support P := by simp [hP]
  let v (i : Fin (P.arity + 1)) := 2 * (block (P.vertex i) : ℕ)
  have hv₀ : v 0 = 0 := by simp [v, P.vertex_zero, ha]
  have hv₁ : v (Fin.last P.arity) = 2 * n := by simp [v, P.vertex_last, hb]
  have hp' : (p : ℕ) < q := hpq
  have hq' := q.isLt
  obtain ⟨e, hl, hr⟩ := TauCeti.exists_mem_Icc_castSucc_succ v P.arity_pos.ne'
    (x := 2 * (p : ℕ) + 1) ⟨by rw [hv₀]; omega, by rw [hv₁]; omega⟩
  change 2 * (block (P.left e) : ℕ) ≤ 2 * (p : ℕ) + 1 at hl
  change 2 * (p : ℕ) + 1 ≤ 2 * (block (P.right e) : ℕ) at hr
  have hle : block (P.left e) ≤ p := by change (block (P.left e) : ℕ) ≤ p; omega
  have hgt : p < block (P.right e) := by change (p : ℕ) < block (P.right e); omega
  have hleft : block (P.left e) = p :=
    hle.antisymm (le_of_not_gt fun h ↦ not_mem_support_between P e h hgt hp)
  have hright : block (P.right e) = q := by
    apply le_antisymm
    · exact le_of_not_gt fun h ↦ not_mem_support_between P e (hle.trans_lt hpq) h hq
    · refine le_of_not_gt fun h ↦ ?_
      have hmem : block (P.right e) ∈ support P := mem_image.mpr ⟨_, P.right_mem e, rfl⟩
      exact (mem_sdiff.mp (hP ▸ hmem)).2 (mem_Ioo.mpr ⟨hgt, h⟩)
  refine ⟨e, ⟨hleft, hright⟩, fun f hf ↦ ?_⟩
  rcases lt_trichotomy f e with h | h | h
  · exact (hpq.not_ge (hf.2 ▸ hleft ▸ right_block_le_left_block P h)).elim
  · exact h
  · exact (hpq.not_ge (hright ▸ hf.1 ▸ right_block_le_left_block P h)).elim

/-- The marked edge in the path on the list with one interval of blocks collapsed. -/
def collapsedEdge {a b : Vertex len} (P : IncreasingPath a b)
    (ha : block a = 0) (hb : block b = Fin.last n) (p q : Fin (n + 1)) (hpq : p < q)
    (hP : support (len := len) P = univ \ Ioo p q) : Fin P.arity :=
  (existsUnique_collapsed_edge P ha hb p q hpq hP).exists.choose

private abbrev PathWithEdge (a b : Vertex len) := Σ P : IncreasingPath a b, Fin P.arity

private def edgeBlocks {a b : Vertex len} (z : PathWithEdge a b) :
    Fin (n + 1) × Fin (n + 1) :=
  (block (z.1.left z.2), block (z.1.right z.2))

private theorem collapsedEdge_blocks {a b : Vertex len} (P : IncreasingPath a b)
    (ha : block a = 0) (hb : block b = Fin.last n) (p q : Fin (n + 1)) (hpq : p < q)
    (hP : support (len := len) P = univ \ Ioo p q) :
    edgeBlocks ⟨P, collapsedEdge P ha hb p q hpq hP⟩ = (p, q) := by
  obtain ⟨hl, hr⟩ := (existsUnique_collapsed_edge P ha hb p q hpq hP).exists.choose_spec
  exact Prod.ext hl hr

private theorem collapsedEdge_eq {a b : Vertex len} (P : IncreasingPath a b)
    (ha : block a = 0) (hb : block b = Fin.last n) (p q : Fin (n + 1)) (hpq : p < q)
    (hP : support (len := len) P = univ \ Ioo p q) (e : Fin P.arity)
    (he : edgeBlocks ⟨P, e⟩ = (p, q)) :
    e = collapsedEdge P ha hb p q hpq hP := by
  have h := existsUnique_collapsed_edge P ha hb p q hpq hP
  exact h.unique ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    h.exists.choose_spec

private def collapsedPathEquiv {a b : Vertex len}
    (ha : block a = 0) (hb : block b = Fin.last n) (p q : Fin (n + 1)) (hpq : p < q) :
    {z : {z : PathWithEdge a b // edgeBlocks z = (p, q)} //
      support (len := len) z.val.1 = univ \ Ioo p q} ≃
    {P : IncreasingPath a b // support (len := len) P = univ \ Ioo p q} where
  toFun z := ⟨z.val.val.1, z.prop⟩
  invFun P := ⟨⟨⟨P.val, collapsedEdge P.val ha hb p q hpq P.prop⟩,
    collapsedEdge_blocks P.val ha hb p q hpq P.prop⟩, P.prop⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact Sigma.ext rfl (heq_of_eq
      (collapsedEdge_eq z.val.val.1 ha hb p q hpq z.prop z.val.val.2 z.val.prop).symm)
  right_inv _ := rfl

/-- A linear insertion sum can be grouped by the interval of marked inputs consumed.
Terms whose marked edge stays within one block or whose other edges skip blocks
are assumed zero, as happens for Maurer–Cartan blocks and the adjacent input matrix. -/
theorem sum_marked_paths_by_blocks {M : Type*} [AddCommMonoid M] {a b : Vertex len}
    (ha : block a = 0) (hb : block b = Fin.last n) (f : ∀ P : IncreasingPath a b, Fin P.arity → M)
    (hdiag : ∀ (P : IncreasingPath a b) (e : Fin P.arity),
      block (P.left e) = block (P.right e) → f P e = 0)
    (hskip : ∀ (P : IncreasingPath a b) (e k : Fin P.arity), k ≠ e →
      (block (P.left k) : ℕ) + 1 < block (P.right k) → f P e = 0) :
    (∑ P : IncreasingPath a b, ∑ e : Fin P.arity, f P e) =
      ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
        if hpq : p < q then
          ∑ P : {P : IncreasingPath a b // support (len := len) P = univ \ Ioo p q},
            f P.val (collapsedEdge P.val ha hb p q hpq P.prop)
        else 0 := by
  let rhs (t : Fin (n + 1) × Fin (n + 1)) : M :=
    if hpq : t.1 < t.2 then
      ∑ P : {P : IncreasingPath a b // support (len := len) P = univ \ Ioo t.1 t.2},
        f P.val (collapsedEdge P.val ha hb t.1 t.2 hpq P.prop)
    else 0
  change _ = ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), rhs (p, q)
  rw [← Fintype.sum_sigma', ← Fintype.sum_prod_type rhs]
  calc
    _ = ∑ t : Fin (n + 1) × Fin (n + 1),
        ∑ z : {z : PathWithEdge a b // edgeBlocks z = t}, f z.val.1 z.val.2 :=
      (Fintype.sum_fiberwise edgeBlocks (fun z : PathWithEdge a b ↦ f z.1 z.2)).symm
    _ = _ := by
      refine sum_congr rfl ?_
      rintro ⟨p, q⟩ -
      unfold rhs
      by_cases hpq : p < q
      · rw [dite_eq_left hpq]
        let S := {z : PathWithEdge a b // edgeBlocks z = (p, q)}
        let g (z : S) := f z.val.1 z.val.2
        let good (z : S) := support (len := len) z.val.1 = univ \ Ioo p q
        have hzero (z : S) (hz : ¬ good z) : g z = 0 := by
          obtain ⟨⟨P, e⟩, he⟩ := z
          have hl : block (P.left e) = p := congrArg Prod.fst he
          have hr : block (P.right e) = q := congrArg Prod.snd he
          have ht := mt (consecutive_except_iff_support P ha hb e).mp (by
            simpa only [good, hl, hr] using hz)
          push Not at ht
          obtain ⟨k, hk, hstep⟩ := ht
          exact hskip P e k hk hstep
        change (∑ z : S, g z) = _
        rw [sum_restrict_support good g hzero]
        refine Fintype.sum_equiv (collapsedPathEquiv ha hb p q hpq) _ _ ?_
        intro z
        change f z.val.val.1 z.val.val.2 =
          f z.val.val.1 (collapsedEdge z.val.val.1 ha hb p q hpq z.prop)
        rw [collapsedEdge_eq z.val.val.1 ha hb p q hpq z.prop z.val.val.2 z.val.prop]
      · rw [dite_eq_right hpq]
        refine sum_eq_zero fun z _ ↦ ?_
        obtain ⟨⟨P, e⟩, he⟩ := z
        have hl : block (P.left e) = p := congrArg Prod.fst he
        have hr : block (P.right e) = q := congrArg Prod.snd he
        exact hdiag P e ((block_monotone (P.left_lt_right e).le).antisymm
          (hr.symm ▸ hl.symm ▸ le_of_not_gt hpq))

end JainFirst.AInfinityCategory.OneSidedTwistedComplex.HigherPath
