module

public import JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.TrackedCornerCharts
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon

/-!
# Widths before attaching a subtree to its parent

Only the last child can enlarge the width of a component's finite marks.
The contribution persists as a continuous expression when its parameter is
zero. The highest-edge splice realizes the same expression on the smaller tree.
-/

open Filter Function Set
open scoped BigOperators Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open EdgeContraction MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O}

/-- This edge is attached at the final input of its parent. -/
abbrev lastInput (T : DomainTree O) (e : Fin T.edges) : Prop :=
  (T.slot e).val + 1 = T.arity (T.parent e)

private theorem arity_pos (hT : T.Valid) (v : Fin (T.edges + 1)) : 1 ≤ T.arity v :=
  (by decide : 1 ≤ 2).trans (hT.1 v)

private theorem scale_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ oneNodeScale t := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, oneNodeScale_zero]
  · exact (oneNodeScale_pos h).le

/-- Finite width of the subtree in its own root's output frame. -/
def assembledWidth (T : DomainTree O) (hT : T.Valid) (p : Fin T.edges → ℝ) (v : Fin (T.edges + 1)) : ℝ :=
  inputWidth (T.domain v) (arity_pos hT v) + ∑ e : Fin T.edges,
    if h : T.parent e = v ∧ T.lastInput e then
      let w := assembledWidth T hT p e.succ
      (2 * oneNodeScale (p e)) * w / (1 + w)
    else 0
termination_by T.edges - v.val
decreasing_by
  have hr := hT.2.1 e
  rw [h.1] at hr
  change v.val < e.succ.val at hr
  have _he := e.isLt
  simp only [Fin.val_succ] at hr ⊢
  omega

private theorem assembledWidth_nonneg (T : DomainTree O) (hT : T.Valid) (p : Fin T.edges → ℝ)
    (hp : ∀ e, 0 ≤ p e) (v : Fin (T.edges + 1)) : 0 ≤ T.assembledWidth hT p v := by
  rw [assembledWidth]
  apply add_nonneg (inputWidth_nonneg _ _)
  apply Finset.sum_nonneg
  intro e _
  split
  · rename_i h
    have hw := assembledWidth_nonneg T hT p hp e.succ
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (scale_nonneg (hp e))) hw)
      (add_nonneg zero_le_one hw)
  · exact le_rfl
termination_by T.edges - v.val
decreasing_by
  have h : T.parent e = v ∧ T.lastInput e := by assumption
  have hr := hT.2.1 e
  rw [h.1] at hr
  change v.val < e.succ.val at hr
  have _he := e.isLt
  simp only [Fin.val_succ] at hr ⊢
  omega

/-- The width is continuous even on faces where some subtrees collapse. -/
theorem assembledWidth_tendsto (T : DomainTree O) (hT : T.Valid)
    (ps : ℕ → Fin T.edges → ℝ) (p : Fin T.edges → ℝ) (hp : ∀ e, 0 ≤ p e)
    (hlim : ∀ e, Tendsto (fun k ↦ ps k e) atTop (𝓝 (p e))) (v : Fin (T.edges + 1)) :
    Tendsto (fun k ↦ T.assembledWidth hT (ps k) v) atTop (𝓝 (T.assembledWidth hT p v)) := by
  let C := inputWidth (T.domain v) (arity_pos hT v)
  let F (q : Fin T.edges → ℝ) (e : Fin T.edges) : ℝ :=
    if T.parent e = v ∧ T.lastInput e then
      let w := T.assembledWidth hT q e.succ
      (2 * oneNodeScale (q e)) * w / (1 + w)
    else 0
  have H (e : Fin T.edges) : Tendsto (fun k ↦ F (ps k) e) atTop (𝓝 (F p e)) := by
    by_cases h : T.parent e = v ∧ T.lastInput e
    · have hw := assembledWidth_tendsto T hT ps p hp hlim e.succ
      have hr := contDiff_oneNodeScale.continuous.continuousAt.tendsto.comp (hlim e)
      have hn : 1 + T.assembledWidth hT p e.succ ≠ 0 :=
        (add_pos_of_pos_of_nonneg one_pos (assembledWidth_nonneg T hT p hp e.succ)).ne'
      simp only [F, ite_eq_left h]
      have hd := ((hr.const_mul 2).mul hw).div (tendsto_const_nhds.add hw) hn
      exact hd.congr fun k ↦ Pi.div_apply _ _ k
    · simp only [F, ite_eq_right h]
      exact tendsto_const_nhds
  have eqWidth (q : Fin T.edges → ℝ) : T.assembledWidth hT q v = C + ∑ e : Fin T.edges, F q e := by
    rw [assembledWidth]
    simp only [C, F, dite_eq_ite]
  simp only [eqWidth]
  exact tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun e _ ↦ H e)
termination_by T.edges - v.val
decreasing_by
  have h : T.parent e = v ∧ T.lastInput e := by assumption
  have hr := hT.2.1 e
  rw [h.1] at hr
  change v.val < e.succ.val at hr
  have _he := e.isLt
  simp only [Fin.val_succ] at hr ⊢
  omega

private theorem assembledWidth_eq_inputWidth (T : DomainTree O) (hT : T.Valid) (p : Fin T.edges → ℝ)
    (v : Fin (T.edges + 1)) (hv : ∀ e, T.parent e = v → p e = 0) :
    T.assembledWidth hT p v = inputWidth (T.domain v) (arity_pos hT v) := by
  rw [assembledWidth]
  simp only [dite_eq_ite]
  have hs : (∑ e : Fin T.edges, if T.parent e = v ∧ T.lastInput e then
      (2 * oneNodeScale (p e)) * T.assembledWidth hT p e.succ / (1 + T.assembledWidth hT p e.succ)
      else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : T.parent e = v ∧ T.lastInput e
    · simp only [ite_eq_left he, hv e he.1, oneNodeScale_zero, mul_zero, zero_mul, zero_div]
    · simp only [ite_eq_right he]
  rw [hs, add_zero]

private theorem assembledWidth_child_of_greatest (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 ≤ p e) (a : Fin T.edges)
    (ha : ∀ e, 0 < p e → e ≤ a) :
    T.assembledWidth hT p a.succ = inputWidth (T.domain a.succ) (arity_pos hT a.succ) := by
  apply assembledWidth_eq_inputWidth
  intro e he
  by_contra heNe
  have hEa := ha e (lt_of_le_of_ne (hp e) (fun h ↦ heNe h.symm))
  have heP := hT.2.1 e
  rw [he] at heP
  exact (not_lt_of_ge (Fin.succ_le_succ_iff.mpr hEa)) heP

private theorem lastInput_retained_iff (hT : T.Valid) (a : Fin T.edges) (r : ℝ)
    (hr : 0 < r) (hr' : r < 1 / 2) (f : Fin (T.edges - 1))
    (hNotChild : T.parent (retainedEdges a f).val ≠ a.succ) :
    let U := (singleAffineContraction T hT a r hr hr').contraction.tree
    U.lastInput f ↔ T.lastInput (retainedEdges a f).val := by
  let U := (singleAffineContraction T hT a r hr hr').contraction.tree
  let e := (retainedEdges a f).val
  let x := retainedNodalInput hT a f
  have hV : (retainedVertices a (U.parent f)).val = T.parent e := by
    change (retainedVertices a (contractVertex hT a (T.parent e))).val = _
    rw [retainedVertices_contractVertex, ite_eq_right hNotChild]
  change (U.slot f).val + 1 = U.arity (U.parent f) ↔ (T.slot e).val + 1 = T.arity (T.parent e)
  by_cases hp : T.parent e = T.parent a
  · have hMerge := hV.trans hp
    have har : U.arity (U.parent f) = mergedArity a := ite_eq_left hMerge
    have hs : (U.slot f).val = spliceParentIndex (T.slot a).val (T.arity a.succ) (T.slot e).val :=
      contractInput_slot_parent hT a x hp
    have hNe : (T.slot e).val ≠ (T.slot a).val := fun hh ↦ (retainedEdges a f).property (hT.2.2.1 e a hp hh)
    have ha := (T.slot a).isLt
    have hc := childArity_pos hT a
    have hAr := congrArg T.arity hp
    rw [hs, har, mergedArity]
    unfold spliceParentIndex
    split_ifs <;> omega
  · have hCopy : (retainedVertices a (U.parent f)).val ≠ T.parent a := hV ▸ hp
    have har : U.arity (U.parent f) = T.arity (T.parent e) := by
      change contractedArity a (U.parent f) = _
      unfold contractedArity
      rw [ite_eq_right hCopy, hV]
    have hs : (U.slot f).val = (T.slot e).val := contractInput_slot_other hT a x hNotChild hp
    rw [hs, har]

private theorem inputWidth_eq_of_heq {n m : ℕ} (h : n = m) {d : Domain n} {e : Domain m}
    (H : HEq d e) (hn : 1 ≤ n) (hm : 1 ≤ m) : inputWidth d hn = inputWidth e hm := by
  subst m
  rw [eq_of_heq H]

private theorem width_after_greatest (T : DomainTree O) (hT : T.Valid) (p : Fin T.edges → ℝ)
    (hp : ∀ e, 0 ≤ p e) (a : Fin T.edges) (ha : ∀ e, 0 < p e → e ≤ a) (haPos : 0 < p a)
    (v : Fin (T.edges + 1)) (hv : v ≠ a.succ) :
    let r := oneNodeScale (p a)
    let A := singleAffineContraction T hT a r (oneNodeScale_pos haPos)
      ((oneNodeScale_lt _).trans (by norm_num))
    let U := A.contraction.tree
    let w := A.contraction.vertex v
    inputWidth (U.domain w) (arity_pos A.contraction.valid w) =
      inputWidth (T.domain v) (arity_pos hT v) +
        if T.parent a = v ∧ T.lastInput a then
          (2 * r) * T.assembledWidth hT p a.succ / (1 + T.assembledWidth hT p a.succ)
        else 0 := by
  let r := oneNodeScale (p a)
  have hr : 0 < r := oneNodeScale_pos haPos
  have hr' : r < 1 / 2 := (oneNodeScale_lt _).trans (by norm_num)
  let A := singleAffineContraction T hT a r hr hr'
  let U := A.contraction.tree
  let w := A.contraction.vertex v
  let d := T.domain (T.parent a)
  let e := T.domain a.succ
  let b := T.slot a
  let D := sewnDomain hT a r hr hr'
  have hV : (retainedVertices a w).val = v := by
    change (retainedVertices a (contractVertex hT a v)).val = v
    rw [retainedVertices_contractVertex, ite_eq_right hv]
  change inputWidth (U.domain w) (arity_pos A.contraction.valid w) = _
  by_cases hParent : T.parent a = v
  · have hM : (retainedVertices a w).val = T.parent a := hV.trans hParent.symm
    have har : U.arity w = mergedArity a := ite_eq_left hM
    have hD : HEq (U.domain w) D := contractEdge_domain_at_merge hT a D w hM
    have hm : 1 ≤ mergedArity a := har ▸ arity_pos A.contraction.valid w
    rw [inputWidth_eq_of_heq har hD _ hm]
    have hw := assembledWidth_child_of_greatest T hT p hp a ha
    have hWidthParent : inputWidth d (arity_pos hT (T.parent a)) = inputWidth (T.domain v) (arity_pos hT v) := by
      exact inputWidth_eq_of_heq (congrArg T.arity hParent) (dependent_apply_heq T.domain hParent) _ _
    have hW := inputWidth_merged d e b (childArity_pos hT a) r hr hr'
      (arity_pos hT (T.parent a)) hm
    change inputWidth D hm = _ at hW
    rw [hW, hWidthParent, hw]
    by_cases hLast : T.lastInput a
    · have hGap : ¬b.val + 1 < T.arity (T.parent a) := by
        change b.val + 1 = T.arity (T.parent a) at hLast
        omega
      have hGapVal : inputGap d b = 1 := by
        unfold inputGap nextGap
        exact dite_eq_right hGap
      rw [ite_eq_right hGap, ite_eq_left ⟨hParent, hLast⟩, childAffine_scale_eq, hGapVal]
      ring
    · have hGap : b.val + 1 < T.arity (T.parent a) := by
        change ¬ b.val + 1 = T.arity (T.parent a) at hLast
        have hB := b.isLt
        omega
      have hNot : ¬(T.parent a = v ∧ T.lastInput a) := fun h ↦ hLast h.2
      rw [ite_eq_left hGap, ite_eq_right hNot]
  · have hCopy : (retainedVertices a w).val ≠ T.parent a := hV ▸ Ne.symm hParent
    have har : U.arity w = T.arity v := by
      change contractedArity a w = _
      unfold contractedArity
      rw [ite_eq_right hCopy, hV]
    have hD : HEq (U.domain w) (T.domain v) := by
      change HEq (contractedDomain a D w) (T.domain v)
      unfold contractedDomain
      split
      · rename_i hh
        exact (hCopy hh).elim
      · exact (mpr_heq_of_sort_eq _ _).trans (dependent_apply_heq T.domain hV)
    rw [inputWidth_eq_of_heq har hD (arity_pos A.contraction.valid w) (arity_pos hT v)]
    simp [hParent]

private theorem sum_split_retained (T : DomainTree O) (a : Fin T.edges) (F : Fin T.edges → ℝ) :
    (∑ e : Fin T.edges, F e) = F a + ∑ f : Fin (T.edges - 1), F (retainedEdges a f).val := by
  have hSum : (∑ f : Fin (T.edges - 1), F (retainedEdges a f).val) =
      ∑ e ∈ (Finset.univ : Finset (Fin T.edges)).erase a, F e := by
    refine Finset.sum_bij (fun f _ ↦ (retainedEdges a f).val) ?_ ?_ ?_ ?_
    · intro f _
      exact Finset.mem_erase.mpr ⟨(retainedEdges a f).property, Finset.mem_univ _⟩
    · intro f _ g _ h
      exact (retainedEdges a).injective (Subtype.ext h)
    · intro e he
      obtain ⟨f, hf⟩ := (retainedEdges a).surjective ⟨e, (Finset.mem_erase.mp he).1⟩
      exact ⟨f, Finset.mem_univ _, congrArg Subtype.val hf⟩
    · intro f _
      rfl
  rw [hSum]
  exact (Finset.add_sum_erase _ F (Finset.mem_univ a)).symm

set_option maxHeartbeats 1600000 in
private theorem assembledWidth_step (T : DomainTree O) (hT : T.Valid) (p : Fin T.edges → ℝ)
    (hp : ∀ e, 0 ≤ p e) (a : Fin T.edges) (ha : ∀ e, 0 < p e → e ≤ a) (haPos : 0 < p a)
    (v : Fin (T.edges + 1)) (hv : v ≠ a.succ) :
    let A := singleAffineContraction T hT a (oneNodeScale (p a)) (oneNodeScale_pos haPos)
      ((oneNodeScale_lt _).trans (by norm_num))
    let U := A.contraction.tree
    let q (f : Fin U.edges) := p (A.contraction.retained f).val
    U.assembledWidth A.contraction.valid q (A.contraction.vertex v) = T.assembledWidth hT p v := by
  let r := oneNodeScale (p a)
  have hr : 0 < r := oneNodeScale_pos haPos
  have hr' : r < 1 / 2 := (oneNodeScale_lt _).trans (by norm_num)
  let A := singleAffineContraction T hT a r hr hr'
  let U := A.contraction.tree
  let w := A.contraction.vertex v
  let q (f : Fin U.edges) := p (retainedEdges a f).val
  let C (e : Fin T.edges) := if T.parent e = v ∧ T.lastInput e then
    (2 * oneNodeScale (p e)) * T.assembledWidth hT p e.succ / (1 + T.assembledWidth hT p e.succ)
    else 0
  let D (f : Fin U.edges) := if U.parent f = w ∧ U.lastInput f then
    (2 * oneNodeScale (q f)) * U.assembledWidth A.contraction.valid q f.succ /
      (1 + U.assembledWidth A.contraction.valid q f.succ) else 0
  change U.assembledWidth A.contraction.valid q w = T.assembledWidth hT p v
  have hCoord : inputWidth (U.domain w) (arity_pos A.contraction.valid w) =
      inputWidth (T.domain v) (arity_pos hT v) + C a :=
    width_after_greatest T hT p hp a ha haPos v hv
  have termEq (f : Fin U.edges) : D f = C (retainedEdges a f).val := by
    let e := (retainedEdges a f).val
    have heNe : e ≠ a := (retainedEdges a f).property
    by_cases he0 : p e = 0
    · change D f = C e
      have hq0 : q f = 0 := he0
      simp [D, C, hq0, he0, oneNodeScale_zero]
    · have hPos : 0 < p e := lt_of_le_of_ne (hp e) (fun h ↦ he0 h.symm)
      have hlt : e < a := lt_of_le_of_ne (ha e hPos) heNe
      have hE := Fin.succ_lt_succ_iff.mpr hlt
      have hP : T.parent e ≠ a.succ := ((hT.2.1 e).trans hE).ne
      have hPar : A.contraction.vertex (T.parent e) = U.parent f := A.contraction.parent f
      have hChild : A.contraction.vertex e.succ = f.succ := A.contraction.vertex_child f
      have hParEq : U.parent f = w ↔ T.parent e = v := by
        rw [← hPar]
        change contractVertex hT a (T.parent e) = contractVertex hT a v ↔ _
        rw [contractVertex_eq_iff]
        exact ⟨fun h ↦ h.elim id (fun h ↦ h.elim (fun h ↦ (hv h.2).elim) (fun h ↦ (hP h.1).elim)), Or.inl⟩
      have hLast : U.lastInput f ↔ T.lastInput e := lastInput_retained_iff hT a r hr hr' f hP
      by_cases h : T.parent e = v ∧ T.lastInput e
      · have hD : U.parent f = w ∧ U.lastInput f := ⟨hParEq.2 h.1, hLast.2 h.2⟩
        have hele : e.succ ≠ a.succ := hE.ne
        have hsub := assembledWidth_step T hT p hp a ha haPos e.succ hele
        change U.assembledWidth A.contraction.valid q (A.contraction.vertex e.succ) = _ at hsub
        rw [hChild] at hsub
        change D f = C e
        simp only [D, C, ite_eq_left hD, ite_eq_left h, hsub, q, e]
      · have hD : ¬(U.parent f = w ∧ U.lastInput f) := fun hf ↦ h ⟨hParEq.1 hf.1, hLast.1 hf.2⟩
        change D f = C e
        simp only [D, C, ite_eq_right hD, ite_eq_right h]
  have hSum : (∑ f : Fin U.edges, D f) = ∑ f : Fin (T.edges - 1), C (retainedEdges a f).val :=
    Finset.sum_congr rfl (fun f _ ↦ termEq f)
  have hU : U.assembledWidth A.contraction.valid q w =
      inputWidth (U.domain w) (arity_pos A.contraction.valid w) + ∑ f : Fin U.edges, D f := by
    rw [assembledWidth]
    simp only [D, dite_eq_ite]
  have hT' : T.assembledWidth hT p v =
      inputWidth (T.domain v) (arity_pos hT v) + ∑ e : Fin T.edges, C e := by
    rw [assembledWidth]
    simp only [C, dite_eq_ite]
  rw [hU, hCoord, hSum, hT', sum_split_retained T a C, add_assoc]
termination_by T.edges - v.val
decreasing_by
  have h : T.parent e = v ∧ T.lastInput e := by assumption
  have hRank := hT.2.1 e
  rw [h.1] at hRank
  change v.val < e.succ.val at hRank
  have _he := e.isLt
  simp only [Fin.val_succ] at hRank ⊢
  omega

set_option maxHeartbeats 1600000 in
private theorem affineBounded_width (fuel : ℕ) (T : DomainTree O) (hT : T.Valid) (p : Fin T.edges → ℝ)
    (hp : ∀ e, 0 ≤ p e) (hf : T.edges ≤ fuel) :
    let A := (affineBounded fuel T hT p hp hf).contraction
    ∀ v, inputWidth (A.tree.domain v) (arity_pos A.valid v) =
      T.assembledWidth hT p (A.origin v) := by
  dsimp only
  induction fuel generalizing T with
  | zero =>
    rw [affineBounded]
    change ∀ v, inputWidth (T.domain v) (arity_pos hT v) = T.assembledWidth hT p v
    intro v
    refine (assembledWidth_eq_inputWidth T hT p v fun e _ ↦ ?_).symm
    have he := e.isLt
    omega
  | succ fuel ih =>
    rw [affineBounded]
    by_cases hZ : ∀ e, p e = 0
    · rw [dite_eq_left hZ]
      change ∀ v, inputWidth (T.domain v) (arity_pos hT v) = T.assembledWidth hT p v
      intro v
      exact (assembledWidth_eq_inputWidth T hT p v fun e _ ↦ hZ e).symm
    · rw [dite_eq_right hZ]
      let sewn := Finset.univ.filter (fun e : Fin T.edges ↦ p e ≠ 0)
      have hn : sewn.Nonempty := by
        obtain ⟨e, he⟩ := not_forall.mp hZ
        exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
      let a := sewn.max' hn
      have hPos : 0 < p a := lt_of_le_of_ne (hp a)
        ((Finset.mem_filter.1 (Finset.max'_mem sewn hn)).2).symm
      have ha (e : Fin T.edges) (he : 0 < p e) : e ≤ a :=
        Finset.le_max' sewn e (Finset.mem_filter.2 ⟨Finset.mem_univ _, he.ne'⟩)
      let A := singleAffineContraction T hT a (oneNodeScale (p a)) (oneNodeScale_pos hPos)
        ((oneNodeScale_lt _).trans (by norm_num))
      let q (f : Fin A.contraction.tree.edges) := p (A.contraction.retained f).val
      have hq (f : Fin A.contraction.tree.edges) : 0 ≤ q f := hp _
      have hFuel : A.contraction.tree.edges ≤ fuel := by
        change T.edges - 1 ≤ fuel
        omega
      let B := (affineBounded fuel A.contraction.tree A.contraction.valid q hq hFuel).contraction
      change ∀ v, inputWidth (B.tree.domain v) (arity_pos B.valid v) =
        T.assembledWidth hT p (A.contraction.origin (B.origin v))
      intro v
      have hSmall : inputWidth (B.tree.domain v) (arity_pos B.valid v) =
          A.contraction.tree.assembledWidth A.contraction.valid q (B.origin v) :=
        ih A.contraction.tree A.contraction.valid q hq hFuel v
      have hv : A.contraction.origin (B.origin v) ≠ a.succ :=
        (retainedVertices a (B.origin v)).property
      have hStep := assembledWidth_step T hT p hp a ha hPos (A.contraction.origin (B.origin v)) hv
      change A.contraction.tree.assembledWidth A.contraction.valid q
          (A.contraction.vertex (A.contraction.origin (B.origin v))) =
        T.assembledWidth hT p (A.contraction.origin (B.origin v)) at hStep
      rw [A.contraction.vertex_origin] at hStep
      exact hSmall.trans hStep

/-- The numerical last-input recursion is the actual width of the merged fibre. -/
theorem affineContract_width (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) :
    let A := (T.affineContract hT p hp).contraction
    ∀ v, inputWidth (A.tree.domain v) ((by decide : 1 ≤ 2).trans (A.valid.1 v)) =
      T.assembledWidth hT p.1 (A.origin v) :=
  affineBounded_width T.edges T hT p.1 hp le_rfl

end JainFirst.NativeInterface.V2.DomainTree

