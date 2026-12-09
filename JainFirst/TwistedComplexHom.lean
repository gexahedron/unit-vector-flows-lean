module

public import JainFirst.TwistedComplexBlockPaths
import all JainFirst.OneSidedTwistedComplex
import all JainFirst.TwistedComplexPathSums
import all JainFirst.TwistedComplexBlockPaths

/-!
# The twisted Hom complexes

The two marked-length sums in the original Hom formula are the two legs of an increasing
path across the two diagonal blocks. Identifying these indexing sets shows that the
original differential is the mixed block of the Maurer–Cartan expression.
-/

public noncomputable section

open Finset
open scoped Classical

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

open IncreasingPath

universe w u v u' v'

variable {m n : ℕ}

private def withEndpoint (atEnd : Bool) {a : ℕ} (i : Fin m) (p : Fin a → Fin m) :
    Fin (a + 1) → Fin m :=
  if atEnd then Fin.snoc p i else Fin.cons i p

private def endIndex (atEnd : Bool) (a : ℕ) : Fin (a + 1) :=
  if atEnd then Fin.last a else 0

private theorem withEndpoint_at (atEnd : Bool) {a : ℕ} (i : Fin m) (p : Fin a → Fin m) :
    withEndpoint atEnd i p (endIndex atEnd a) = i := by
  cases atEnd <;> simp [withEndpoint, endIndex]

private abbrev PathLeg (atEnd : Bool) (i : Fin m) :=
  {s : Finset (Fin m) // i ∈ s ∧ ∀ x ∈ s, if atEnd then x ≤ i else i ≤ x}

private abbrev RawLeg (atEnd : Bool) (i : Fin m) :=
  Σ a : Fin (m + 1), {p : Fin a.val → Fin m // StrictMono (withEndpoint atEnd i p)}

private def legFromRaw (atEnd : Bool) (i : Fin m) (r : RawLeg atEnd i) :
    PathLeg atEnd i :=
  ⟨univ.image (withEndpoint atEnd i r.2.val),
    mem_image.mpr ⟨endIndex atEnd _, mem_univ _, withEndpoint_at _ _ _⟩, by
      intro x hx
      obtain ⟨k, -, rfl⟩ := mem_image.mp hx
      cases atEnd
      · let v : Fin (r.1.val + 1) → Fin m := Fin.cons i r.2.val
        have h : v 0 ≤ v k := r.2.prop.monotone (Fin.zero_le k)
        have hv : v 0 = i := Fin.cons_zero _ _
        rw [hv] at h
        exact h
      · let v : Fin (r.1.val + 1) → Fin m := Fin.snoc r.2.val i
        have h : v k ≤ v (Fin.last _) := r.2.prop.monotone (Fin.le_last k)
        have hv : v (Fin.last _) = i := Fin.snoc_last _ _
        rw [hv] at h
        exact h⟩

private theorem legFromRaw_range (atEnd : Bool) (i : Fin m) (r : RawLeg atEnd i) :
    Set.range (withEndpoint atEnd i r.2.val) = (legFromRaw atEnd i r).val := by
  ext x
  simp [legFromRaw, Set.mem_range]

private def rawLegEquiv (atEnd : Bool) (i : Fin m) : RawLeg atEnd i ≃ PathLeg atEnd i := by
  refine Equiv.ofBijective (legFromRaw atEnd i) ⟨?_, ?_⟩
  · rintro ⟨a, p, hp⟩ ⟨b, q, hq⟩ h
    have hc (r : RawLeg atEnd i) : (legFromRaw atEnd i r).val.card = r.1.val + 1 := by
      simp [legFromRaw, card_image_of_injective _ r.2.prop.injective]
    have hab : a = b := Fin.ext (by
      simpa only [hc, Nat.add_right_cancel_iff] using
        congrArg (fun r : PathLeg atEnd i ↦ r.val.card) h)
    subst b
    have hv := congrArg (fun r : PathLeg atEnd i ↦ r.val) h
    have hr := legFromRaw_range atEnd i ⟨a, p, hp⟩
    rw [hv] at hr
    have he := (hp.range_inj_of_wellFoundedLT hq).mp
      (hr.trans (legFromRaw_range atEnd i ⟨a, q, hq⟩).symm)
    have hpq : p = q := by
      cases atEnd
      · exact congrArg Fin.tail he
      · simpa only [withEndpoint, ite_true, Fin.init_snoc] using congrArg Fin.init he
    subst q
    rfl
  · intro r
    have hp : 0 < r.val.card := card_pos.mpr ⟨i, r.prop.1⟩
    have hle : r.val.card ≤ m := by simpa using r.val.card_le_univ
    let a : Fin (m + 1) := ⟨r.val.card - 1, by omega⟩
    have ha : r.val.card = a.val + 1 := by dsimp [a]; omega
    let v := r.val.orderEmbOfFin ha
    have hr : Set.range v = (r.val : Set (Fin m)) := Finset.range_orderEmbOfFin _ _
    obtain ⟨k, hk⟩ := hr.symm ▸ (show i ∈ (r.val : Set (Fin m)) from r.prop.1)
    have hv : v (endIndex atEnd a.val) = i := by
      cases h : atEnd
      · change v 0 = i
        have hi : i ≤ v 0 := by
          have he := r.prop.2 _ (r.val.orderEmbOfFin_mem ha 0)
          simpa only [h, Bool.false_eq_true, ite_false] using he
        exact le_antisymm ((v.monotone (Fin.zero_le k)).trans (le_of_eq hk)) hi
      · change v (Fin.last a.val) = i
        have hi : v (Fin.last a.val) ≤ i := by
          have he := r.prop.2 _ (r.val.orderEmbOfFin_mem ha (Fin.last a.val))
          simpa only [h, ite_true] using he
        exact le_antisymm hi ((le_of_eq hk.symm).trans (v.monotone (Fin.le_last k)))
    let mid : Fin a.val → Fin m := if atEnd then Fin.init v else Fin.tail v
    have he : withEndpoint atEnd i mid = v := by
      cases h : atEnd
      · simp only [endIndex, h, Bool.false_eq_true, ite_false] at hv
        simpa only [withEndpoint, mid, h, Bool.false_eq_true, ite_false, hv] using
          Fin.cons_self_tail (v : Fin (a.val + 1) → Fin m)
      · simp only [endIndex, h, ite_true] at hv
        simpa only [withEndpoint, mid, h, ite_true, hv] using
          Fin.snoc_init_self (v : Fin (a.val + 1) → Fin m)
    let s : RawLeg atEnd i := ⟨a, mid, he.symm ▸ v.strictMono⟩
    refine ⟨s, Subtype.ext (Finset.coe_injective ?_)⟩
    rw [← legFromRaw_range atEnd i s]
    change Set.range (withEndpoint atEnd i mid) = _
    rw [he]
    exact hr

private def joinLegs (i : Fin m) (j : Fin n) (L : PathLeg false i) (R : PathLeg true j) :
    IncreasingPath (leftBlock m n i) (rightBlock m n j) :=
  ⟨L.val.map (leftBlock m n).toEmbedding ∪ R.val.map (rightBlock m n).toEmbedding, by
    intro x hx
    rcases mem_union.mp hx with hl | hr
    · obtain ⟨a, ha, rfl⟩ := mem_map.mp hl
      exact mem_Icc.mpr ⟨(leftBlock m n).monotone (L.prop.2 a ha), (leftBlock_lt a j).le⟩
    · obtain ⟨b, hb, rfl⟩ := mem_map.mp hr
      exact mem_Icc.mpr ⟨(leftBlock_lt i b).le, (rightBlock m n).monotone (R.prop.2 b hb)⟩,
    mem_union_left _ (mem_map.mpr ⟨i, L.prop.1, rfl⟩),
    mem_union_right _ (mem_map.mpr ⟨j, R.prop.1, rfl⟩), leftBlock_lt i j⟩

private def pathLegsEquiv (i : Fin m) (j : Fin n) :
    PathLeg false i × PathLeg true j ≃ IncreasingPath (leftBlock m n i) (rightBlock m n j) := by
  refine Equiv.ofBijective (fun x ↦ joinLegs i j x.1 x.2) ⟨?_, ?_⟩
  · rintro ⟨L, R⟩ ⟨L', R'⟩ h
    change joinLegs i j L R = joinLegs i j L' R' at h
    have hl (a : Fin m) (U : PathLeg false i) (V : PathLeg true j) :
        leftBlock m n a ∈ (joinLegs i j U V).val ↔ a ∈ U.val := by
      change leftBlock m n a ∈ U.val.map _ ∪ V.val.map _ ↔ _
      constructor
      · intro hx
        rcases mem_union.mp hx with hx | hx
        · simpa using hx
        · obtain ⟨b, -, hb⟩ := mem_map.mp hx
          exact ((leftBlock_lt a b).ne hb.symm).elim
      · exact fun h ↦ mem_union_left _ (mem_map.mpr ⟨a, h, rfl⟩)
    have hr (b : Fin n) (U : PathLeg false i) (V : PathLeg true j) :
        rightBlock m n b ∈ (joinLegs i j U V).val ↔ b ∈ V.val := by
      change rightBlock m n b ∈ U.val.map _ ∪ V.val.map _ ↔ _
      constructor
      · intro hx
        rcases mem_union.mp hx with hx | hx
        · obtain ⟨a, -, ha⟩ := mem_map.mp hx
          exact ((leftBlock_lt a b).ne ha).elim
        · simpa using hx
      · exact fun h ↦ mem_union_right _ (mem_map.mpr ⟨b, h, rfl⟩)
    apply Prod.ext <;> apply Subtype.ext <;> ext x
    · rw [← hl x L R, ← hl x L' R', h]
    · rw [← hr x L R, ← hr x L' R', h]
  · intro P
    let L : PathLeg false i := ⟨univ.filter (fun a ↦ leftBlock m n a ∈ P.val),
      mem_filter.mpr ⟨mem_univ _, P.prop.2.1⟩, fun a ha ↦
        (leftBlock m n).le_iff_le.mp (mem_Icc.mp (P.prop.1 (mem_filter.mp ha).2)).1⟩
    let R : PathLeg true j := ⟨univ.filter (fun b ↦ rightBlock m n b ∈ P.val),
      mem_filter.mpr ⟨mem_univ _, P.prop.2.2.1⟩, fun b hb ↦
        (rightBlock m n).le_iff_le.mp (mem_Icc.mp (P.prop.1 (mem_filter.mp hb).2)).2⟩
    refine ⟨(L, R), Subtype.ext ?_⟩
    ext x
    change x ∈ L.val.map _ ∪ R.val.map _ ↔ x ∈ P.val
    constructor
    · intro hx
      rcases mem_union.mp hx with hl | hr
      · obtain ⟨a, ha, rfl⟩ := mem_map.mp hl
        exact (mem_filter.mp ha).2
      · obtain ⟨b, hb, rfl⟩ := mem_map.mp hr
        exact (mem_filter.mp hb).2
    · intro hx
      by_cases h : x.val < m
      · obtain ⟨a, rfl⟩ := leftBlock_image x h
        exact mem_union_left _ (mem_map.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩)
      · obtain ⟨b, rfl⟩ := rightBlock_image x (le_of_not_gt h)
        exact mem_union_right _ (mem_map.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩)

private def pathFromLegs (i : Fin m) (j : Fin n) :
    RawLeg false i × RawLeg true j ≃ IncreasingPath (leftBlock m n i) (rightBlock m n j) :=
  ((rawLegEquiv false i).prodCongr (rawLegEquiv true j)).trans (pathLegsEquiv i j)

private def glueTuples {a b : ℕ} (u : Fin (a + 1) → Fin m) (v : Fin (b + 1) → Fin n) :
    Fin (a + 1 + b + 1) → Fin (m + n) :=
  Fin.append (leftBlock m n ∘ u) (rightBlock m n ∘ v) ∘ finCongr (Nat.add_assoc (a + 1) b 1)

private def leftVertex (a b : ℕ) (e : Fin (a + 1)) : Fin (a + 1 + b + 1) :=
  ⟨e.val, by have := e.isLt; omega⟩

private def rightVertex (a b : ℕ) (e : Fin (b + 1)) : Fin (a + 1 + b + 1) :=
  ⟨a + 1 + e.val, by have := e.isLt; omega⟩

private theorem glueTuples_left {a b : ℕ} (u : Fin (a + 1) → Fin m) (v : Fin (b + 1) → Fin n)
    (e : Fin (a + 1)) : glueTuples u v (leftVertex a b e) = leftBlock m n (u e) := by
  change Fin.append (_ ∘ u) (_ ∘ v) ((finCongr _) (leftVertex a b e)) = _
  rw [show (finCongr (Nat.add_assoc (a + 1) b 1)) (leftVertex a b e) = Fin.castAdd _ e from
    Fin.ext rfl, Fin.append_left]
  rfl

private theorem glueTuples_right {a b : ℕ} (u : Fin (a + 1) → Fin m) (v : Fin (b + 1) → Fin n)
    (e : Fin (b + 1)) : glueTuples u v (rightVertex a b e) = rightBlock m n (v e) := by
  change Fin.append (_ ∘ u) (_ ∘ v) ((finCongr _) (rightVertex a b e)) = _
  rw [show (finCongr (Nat.add_assoc (a + 1) b 1)) (rightVertex a b e) = Fin.natAdd _ e from
    Fin.ext rfl, Fin.append_right]
  rfl

private def eitherVertex (a b : ℕ) :
    Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin (a + 1 + b + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_assoc (a + 1) b 1).symm)

private theorem eitherVertex_left (a b : ℕ) (e : Fin (a + 1)) :
    eitherVertex a b (.inl e) = leftVertex a b e := Fin.ext rfl

private theorem eitherVertex_right (a b : ℕ) (e : Fin (b + 1)) :
    eitherVertex a b (.inr e) = rightVertex a b e := Fin.ext rfl

private theorem glueTuples_strictMono {a b : ℕ} (u : Fin (a + 1) → Fin m)
    (v : Fin (b + 1) → Fin n) :
    StrictMono (glueTuples u v) ↔ StrictMono u ∧ StrictMono v := by
  constructor
  · intro h
    refine ⟨fun e f hef ↦ ?_, fun e f hef ↦ ?_⟩
    · have he := h (show leftVertex a b e < leftVertex a b f from hef)
      rw [glueTuples_left, glueTuples_left] at he
      exact (leftBlock m n).lt_iff_lt.mp he
    · have he := h (show rightVertex a b e < rightVertex a b f from by
        change a + 1 + e.val < a + 1 + f.val
        exact Nat.add_lt_add_left hef _)
      rw [glueTuples_right, glueTuples_right] at he
      exact (rightBlock m n).lt_iff_lt.mp he
  · rintro ⟨hu, hv⟩ x y h
    obtain ⟨x | x, rfl⟩ := (eitherVertex a b).surjective x <;>
      obtain ⟨y | y, rfl⟩ := (eitherVertex a b).surjective y
    · simp only [eitherVertex_left, glueTuples_left] at h ⊢
      exact (leftBlock m n).strictMono (hu (show x < y from h))
    · simp only [eitherVertex_left, eitherVertex_right, glueTuples_left, glueTuples_right]
      exact leftBlock_lt _ _
    · simp only [eitherVertex_left, eitherVertex_right] at h
      change a + 1 + x.val < y.val at h
      omega
    · simp only [eitherVertex_right, glueTuples_right] at h ⊢
      have h' : a + 1 + x.val < a + 1 + y.val := h
      exact (rightBlock m n).strictMono (hv (Nat.lt_of_add_lt_add_left h'))

private theorem glueTuples_range (i : Fin m) (j : Fin n)
    (L : RawLeg false i) (R : RawLeg true j) :
    Set.range (glueTuples (Fin.cons i L.2.val) (Fin.snoc R.2.val j)) =
      (pathFromLegs i j (L, R)).val := by
  let u : Fin (L.1.val + 1) → Fin m := Fin.cons i L.2.val
  let v : Fin (R.1.val + 1) → Fin n := Fin.snoc R.2.val j
  have hl : Set.range u = (legFromRaw false i L).val := legFromRaw_range false i L
  have hr : Set.range v = (legFromRaw true j R).val := legFromRaw_range true j R
  have hu (a) : u a ∈ (legFromRaw false i L).val :=
    show u a ∈ ((legFromRaw false i L).val : Set (Fin m)) from hl ▸ Set.mem_range_self a
  have hv (a) : v a ∈ (legFromRaw true j R).val :=
    show v a ∈ ((legFromRaw true j R).val : Set (Fin n)) from hr ▸ Set.mem_range_self a
  ext x
  change (∃ e, glueTuples u v e = x) ↔
    x ∈ (joinLegs i j (legFromRaw false i L) (legFromRaw true j R)).val
  change _ ↔ x ∈ (legFromRaw false i L).val.map _ ∪ (legFromRaw true j R).val.map _
  constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨a | a, rfl⟩ := (eitherVertex L.1.val R.1.val).surjective e
    · rw [eitherVertex_left, glueTuples_left]
      exact mem_union_left _ (mem_map.mpr ⟨u a, hu a, rfl⟩)
    · rw [eitherVertex_right, glueTuples_right]
      exact mem_union_right _ (mem_map.mpr ⟨v a, hv a, rfl⟩)
  · intro hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨z, hz, hzx⟩ := mem_map.mp hx
      obtain ⟨a, ha⟩ := hl.symm ▸
        (show z ∈ ((legFromRaw false i L).val : Set (Fin m)) from hz)
      exact ⟨leftVertex _ _ a, (glueTuples_left u v a).trans
        ((congrArg (leftBlock m n) ha).trans hzx)⟩
    · obtain ⟨z, hz, hzx⟩ := mem_map.mp hx
      obtain ⟨a, ha⟩ := hr.symm ▸
        (show z ∈ ((legFromRaw true j R).val : Set (Fin n)) from hz)
      exact ⟨rightVertex _ _ a, (glueTuples_right u v a).trans
        ((congrArg (rightBlock m n) ha).trans hzx)⟩

private theorem sum_restrict_support {A B : Type*} [Fintype A] [AddCommMonoid B]
    (p : A → Prop) [DecidablePred p] (g : A → B) (h : ∀ a, ¬ p a → g a = 0) :
    (∑ a, g a) = ∑ a : {a // p a}, g a.val := by
  have hu : (univ : Finset {a // p a}) = (univ : Finset A).subtype p := by ext a; simp
  rw [hu, sum_subtype_eq_sum_filter]
  symm
  exact sum_filter_of_ne fun a _ ha ↦ by by_contra hn; exact ha (h a hn)

section OriginalFormula

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} {C : AInfinityCategory Q}

private theorem joinedLabel_glueTuples (T S : C.OneSidedTwistedComplex) {a b : ℕ}
    (u : Fin (a + 1) → Fin T.length) (v : Fin (b + 1) → Fin S.length) :
    joinedLabel T S ∘ glueTuples u v =
      Fin.append (T.label ∘ u) (S.label ∘ v) ∘ finCongr (Nat.add_assoc (a + 1) b 1) := by
  funext k
  obtain ⟨k | k, rfl⟩ := (eitherVertex a b).surjective k
  · rw [eitherVertex_left]
    change joinedLabel T S (glueTuples u v (leftVertex a b k)) =
      Fin.append (T.label ∘ u) (S.label ∘ v) ((finCongr _) (leftVertex a b k))
    rw [glueTuples_left]
    change blockLabels T.label S.label (leftBlock _ _ (u k)) = _
    rw [blockLabels_left]
    exact (Fin.append_left (T.label ∘ u) (S.label ∘ v) k).symm
  · rw [eitherVertex_right]
    change joinedLabel T S (glueTuples u v (rightVertex a b k)) =
      Fin.append (T.label ∘ u) (S.label ∘ v) ((finCongr _) (rightVertex a b k))
    rw [glueTuples_right]
    change blockLabels T.label S.label (rightBlock _ _ (v k)) = _
    rw [blockLabels_right]
    exact (Fin.append_right (T.label ∘ u) (S.label ∘ v) k).symm

private theorem term_eq_glued (T S : C.OneSidedTwistedComplex) (i : Fin T.length)
    (j : Fin S.length) {a b : ℕ} (before : Fin a → Fin T.length)
    (after : Fin b → Fin S.length)
    (f : HomCochains T S) :
    differentialTerm T S i j before after f =
      Q.π (T.label i) (S.label j)
        (evaluate (operationOnPath C.m (joinedLabel T S))
          (glueTuples (Fin.cons i before) (Fin.snoc after j)) (joinedMatrix T S f)) := by
  let u : Fin (a + 1) → Fin T.length := Fin.cons i before
  let v : Fin (b + 1) → Fin S.length := Fin.snoc after j
  let W := glueTuples u v
  let labels := Fin.append (T.label ∘ u) (S.label ∘ v) ∘ finCongr (Nat.add_assoc (a + 1) b 1)
  let inputs : Fin a ⊕ (Unit ⊕ Fin b) → Q.ambient :=
    Sum.elim (fun k ↦ Q.ι _ _ (T.δ (u k.castSucc) (u k.succ))) <|
      Sum.elim (fun _ ↦ 0) (fun k ↦ Q.ι _ _ (S.δ (v k.castSucc) (v k.succ)))
  let z := Q.ι (T.label (u (Fin.last a))) (S.label (v 0)) (f (u (Fin.last a)) (v 0))
  let e := Fin.oneSlotEquiv a b
  change Q.π _ _ (((C.m.extend labels).domDomCongr e.symm).toLinearMap
    inputs (.inr (.inl ())) z) =
      Q.π _ _ (C.m.extend (joinedLabel T S ∘ W)
        (fun k ↦ joinedMatrix T S f (W k.castSucc) (W k.succ)))
  have hW : joinedLabel T S ∘ W = labels := joinedLabel_glueTuples T S u v
  rw [MultilinearMap.toLinearMap_apply, MultilinearMap.domDomCongr_apply, hW]
  apply congrArg (Q.π (T.label i) (S.label j))
  apply congrArg (C.m.extend labels)
  funext k
  obtain ⟨k, rfl⟩ := e.surjective k
  rw [e.symm_apply_apply]
  rcases k with k | (⟨⟩ | k)
  · have h₀ : (e (.inl k)).castSucc = leftVertex a b k.castSucc :=
      Fin.ext (Fin.oneSlotEquiv_inl_val _ _ _)
    have h₁ : (e (.inl k)).succ = leftVertex a b k.succ := Fin.ext (by
      change (e (.inl k)).val + 1 = k.val + 1
      simp only [e, Fin.oneSlotEquiv_inl_val])
    rw [h₀, h₁]
    have hne : (.inl k : Fin a ⊕ (Unit ⊕ Fin b)) ≠ .inr (.inl ()) := Sum.inl_ne_inr
    simp only [Function.update_of_ne hne, W, glueTuples_left, blocks_ll]
    rfl
  · have h₀ : (e (.inr (.inl ()))).castSucc = leftVertex a b (Fin.last a) :=
      Fin.ext (Fin.oneSlotEquiv_middle_val _ _)
    have h₁ : (e (.inr (.inl ()))).succ = rightVertex a b 0 := Fin.ext (by
      change (e (.inr (.inl ()))).val + 1 = a + 1 + 0
      simp only [e, Fin.oneSlotEquiv_middle_val, Nat.add_zero])
    rw [h₀, h₁]
    simp only [Function.update_self, W, glueTuples_left, glueTuples_right, blocks_lr]
    rfl
  · have h₀ : (e (.inr (.inr k))).castSucc = rightVertex a b k.castSucc :=
      Fin.ext (Fin.oneSlotEquiv_suffix_val _ _ _)
    have h₁ : (e (.inr (.inr k))).succ = rightVertex a b k.succ := Fin.ext (by
      change (e (.inr (.inr k))).val + 1 = a + 1 + (k.val + 1)
      simp only [e, Fin.oneSlotEquiv_suffix_val, Nat.add_assoc])
    rw [h₀, h₁]
    have hne : (.inr (.inr k) : Fin a ⊕ (Unit ⊕ Fin b)) ≠ .inr (.inl ()) := by
      intro h
      cases h
    simp only [Function.update_of_ne hne, W, glueTuples_right, blocks_rr]
    rfl

private abbrev AllLegs (l : ℕ) := Σ a : Fin (l + 1), Fin a.val → Fin l

private def strictLegsEquiv (atEnd : Bool) (i : Fin m) :
    {L : AllLegs m // StrictMono (withEndpoint atEnd i L.2)} ≃ RawLeg atEnd i where
  toFun L := ⟨L.val.1, L.val.2, L.prop⟩
  invFun L := ⟨⟨L.1, L.2.val⟩, L.2.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem pathSum_eq_glued (T S : C.OneSidedTwistedComplex) (i : Fin T.length)
    (j : Fin S.length) (f : HomCochains T S) :
    pathSum (operationOnPath C.m (joinedLabel T S)) (joinedMatrix T S f)
        (leftBlock _ _ i) (rightBlock _ _ j) =
      ∑ a : Fin (T.length + 1), ∑ b : Fin (S.length + 1),
        ∑ before : Fin a.val → Fin T.length, ∑ after : Fin b.val → Fin S.length,
          evaluate (operationOnPath C.m (joinedLabel T S))
            (glueTuples (Fin.cons i before) (Fin.snoc after j)) (joinedMatrix T S f) := by
  let g : PathMap K (T.length + S.length) Q.ambient Q.ambient :=
    operationOnPath C.m (joinedLabel T S)
  let h := joinedMatrix T S f
  let t (L : AllLegs T.length) (R : AllLegs S.length) :=
    evaluate g (glueTuples (Fin.cons i L.2) (Fin.snoc R.2 j)) h
  have htri := includeMatrix_triangular (joinedCochains_triangular T S f)
  rw [joinedCochains_inclusion T S f] at htri
  have hvan (L : AllLegs T.length) (R : AllLegs S.length)
      (hs : ¬ (StrictMono (Fin.cons i L.2) ∧ StrictMono (Fin.snoc R.2 j))) :
      t L R = 0 := evaluate_nonmono g _ (hs ∘ (glueTuples_strictMono _ _).mp) h htri
  change pathSum g h _ _ = ∑ a : Fin (T.length + 1), ∑ b : Fin (S.length + 1),
    ∑ before : Fin a.val → Fin T.length, ∑ after : Fin b.val → Fin S.length,
      t ⟨a, before⟩ ⟨b, after⟩
  have hsums : (∑ a : Fin (T.length + 1), ∑ b : Fin (S.length + 1),
      ∑ before : Fin a.val → Fin T.length, ∑ after : Fin b.val → Fin S.length,
        t ⟨a, before⟩ ⟨b, after⟩) =
      ∑ L : AllLegs T.length, ∑ R : AllLegs S.length, t L R := by
    simp only [Fintype.sum_sigma]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
  rw [hsums]
  have hleft (L : AllLegs T.length) (hl : ¬StrictMono (withEndpoint false i L.2)) :
      (∑ R : AllLegs S.length, t L R) = 0 :=
    sum_eq_zero fun R _ ↦ hvan L R (fun hh ↦ hl hh.1)
  have hl : (∑ L : AllLegs T.length, ∑ R : AllLegs S.length, t L R) =
      ∑ L : {L : AllLegs T.length // StrictMono (withEndpoint false i L.2)},
        ∑ R : AllLegs S.length, t L.val R :=
    sum_restrict_support (A := AllLegs T.length) (B := Q.ambient)
      (fun L ↦ StrictMono (withEndpoint false i L.2))
      (fun L ↦ ∑ R : AllLegs S.length, t L R) hleft
  rw [hl]
  have hright (L : AllLegs T.length) :
      (∑ R : AllLegs S.length, t L R) =
      ∑ R : {R : AllLegs S.length // StrictMono (withEndpoint true j R.2)}, t L R.val :=
    sum_restrict_support (A := AllLegs S.length) (B := Q.ambient)
      (fun R ↦ StrictMono (withEndpoint true j R.2)) (fun R ↦ t L R)
      (fun R hr ↦ hvan L R (fun hh ↦ hr hh.2))
  simp_rw [hright]
  let e := ((strictLegsEquiv false i).prodCongr (strictLegsEquiv true j)).trans (pathFromLegs i j)
  have hprod := Fintype.sum_prod_type (fun a :
      {L : AllLegs T.length // StrictMono (withEndpoint false i L.2)} ×
      {R : AllLegs S.length // StrictMono (withEndpoint true j R.2)} ↦ t a.1.val a.2.val)
  rw [← hprod]
  symm
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨L, R⟩
  let L' := strictLegsEquiv false i L
  let R' := strictLegsEquiv true j R
  change t L.val R.val = evaluate g ((pathFromLegs i j (L', R')).vertex) h
  exact evaluate_eq g (pathFromLegs i j (L', R')) _
    ((glueTuples_strictMono _ _).mpr ⟨L.prop, R.prop⟩) (glueTuples_range i j L' R') h

/-- The mixed-block differential is the original twisted Hom differential. -/
theorem homDifferential_eq_matrix (T S : C.OneSidedTwistedComplex) :
    homDifferential T S = matrixHomDifferential T S := by
  apply LinearMap.ext
  intro f
  funext i j
  have h := mixedOperation_included (φ := id) (g := C.m) T S f i j
  change Q.ι (T.label i) (S.label j) (matrixHomDifferential T S f i j) =
    pathSum (operationOnPath C.m (joinedLabel T S)) (joinedMatrix T S f)
      (leftBlock _ _ i) (rightBlock _ _ j) at h
  rw [← Q.π_ι (T.label i) (S.label j) (matrixHomDifferential T S f i j), h,
    pathSum_eq_glued]
  simp only [homDifferential, LinearMap.pi_apply, LinearMap.sum_apply, map_sum]
  simp_rw [term_eq_glued]

/-- The original twisted Hom differential squares to zero. -/
theorem homDifferential_sq (T S : C.OneSidedTwistedComplex) :
    homDifferential T S ∘ₗ homDifferential T S = 0 := by
  rw [homDifferential_eq_matrix]
  exact LinearMap.ext (matrixHomDifferential_sq T S)

/-- The original twisted Hom differential raises parity by one. -/
theorem homDifferential_grade (T S : C.OneSidedTwistedComplex) {p : ZMod 2}
    {f : HomCochains T S} (hf : f ∈ homPiece T S p) :
    homDifferential T S f ∈ homPiece T S (p + 1) := by
  rw [homDifferential_eq_matrix]
  exact matrixHomDifferential_grade T S p f hf

variable {O' : Type u'} {Q' : ParityLinearQuiver.{u', v', w} K O'}
  {D : AInfinityCategory Q'} (F : C.ParityFunctor D)

/-- The functor's unary path sum is a chain map for the original differentials. -/
theorem mapHomLinear_homDifferential (T S : C.OneSidedTwistedComplex) :
    mapHomLinear F T S ∘ₗ homDifferential T S =
      homDifferential (map F T) (map F S) ∘ₗ mapHomLinear F T S := by
  rw [homDifferential_eq_matrix, homDifferential_eq_matrix]
  exact LinearMap.ext (mapHomLinear_chain F T S)

end OriginalFormula

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
