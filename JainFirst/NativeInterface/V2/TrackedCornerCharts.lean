module

public import JainFirst.NativeInterface.V2.TrackedCornerPlumbing
public import JainFirst.NativeInterface.V2.OneNodeRecovery
public import JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.OneNodeRecovery
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.Coherence

/-!
# Tracking the corner trees of the explicit sewing charts

The charts supply the actual conformal representatives at their corners.
The contraction certificates use those representatives and their fixed label lists.
-/

public noncomputable section

open Filter Set
open scoped Topology

namespace JainFirst.NativeInterface.V2

open DomainTree

private theorem mpr_heq_of_sort_eq {α β : Sort _} (h : α = β) (x : β) : HEq (h.mpr x) x := by
  cases h
  rfl

private theorem dependent_apply_heq {α : Sort*} {β : α → Sort*}
    (f : ∀ x, β x) {x y : α} (h : x = y) : HEq (f x) (f y) := by
  cases h
  rfl

private theorem finLabels_heq {O : Type} {m n : ℕ} (h : m = n)
    {L : Fin m → O} {L' : Fin n → O}
    (hlabels : ∀ j : Fin n, L (Fin.cast h.symm j) = L' j) : HEq L L' := by
  subst n
  exact heq_of_eq (funext hlabels)

private theorem spliceLabels_congr {O : Type} {p c p' c' : ℕ}
    (hp : p = p') (hc : c = c') {X : Fin (p + 1) → O} {Y : Fin (c + 1) → O}
    {X' : Fin (p' + 1) → O} {Y' : Fin (c' + 1) → O} (hX : HEq X X') (hY : HEq Y Y')
    {s : Fin p} {s' : Fin p'} (hs : s.val = s'.val) {hpos : 1 ≤ c} {hpos' : 1 ≤ c'}
    {i : Fin (p + c - 1 + 1)} {i' : Fin (p' + c' - 1 + 1)} (hi : i.val = i'.val) :
    EdgeContraction.spliceLabels X Y s hpos i = EdgeContraction.spliceLabels X' Y' s' hpos' i' := by
  subst p'
  subst c'
  have eX := eq_of_heq hX
  subst X'
  have eY := eq_of_heq hY
  subst Y'
  have eS := Fin.ext hs
  subst s'
  have eI := Fin.ext hi
  subst i'
  rfl

private theorem zeroEdgeTree_eq_of_data {O : Type} (U V : DomainTree O)
    (hU : U.edges = 0) (hV : V.edges = 0) (ha : U.arity 0 = V.arity 0)
    (hd : HEq (U.domain 0) (V.domain 0)) (hl : HEq (U.labels 0) (V.labels 0)) : U = V := by
  cases U with
  | mk ue ua ud ul up us =>
      cases V with
      | mk ve va vd vl vp vs =>
          change ue = 0 at hU
          change ve = 0 at hV
          subst ue
          subst ve
          have eA : ua = va := by
            funext v
            rw [show v = 0 from Fin.ext (Nat.lt_one_iff.mp v.isLt)]
            exact ha
          subst va
          have eD : ud = vd := by
            funext v
            rw [show v = 0 from Fin.ext (Nat.lt_one_iff.mp v.isLt)]
            exact eq_of_heq hd
          subst vd
          have eL : ul = vl := by
            funext v
            rw [show v = 0 from Fin.ext (Nat.lt_one_iff.mp v.isLt)]
            exact eq_of_heq hl
          subst vl
          have eP : up = vp := funext fun i ↦ Fin.elim0 i
          subst vp
          have eS : us = vs := funext fun i ↦ Fin.elim0 i
          subst vs
          rfl

private theorem contractEdge_domain_at_merge {O : Type} {T : DomainTree O} (hT : T.Valid)
    (a : Fin T.edges) (merged : Domain (mergedArity a)) (v : Fin (T.edges - 1 + 1))
    (h : (retainedVertices a v).val = T.parent a) : HEq ((contractEdge hT a merged).domain v) merged := by
  change HEq (contractedDomain a merged v) merged
  unfold contractedDomain
  split
  · apply mpr_heq_of_sort_eq
  · rename_i hn
    exact (hn h).elim

private theorem oneNodeSmoothedTree_eq_contract {O : Type} (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2) (p : SewingParameters 1 0) :
    contractEdge (oneNodeTree_valid X Y hleft hright) (0 : Fin 1) (oneNodeParentDomain p) =
      oneNodeSmoothedTree X Y p := by
  let T := oneNodeTree X Y
  let hT := oneNodeTree_valid X Y hleft hright
  let e : Fin T.edges := (0 : Fin 1)
  let U := contractEdge hT e (oneNodeParentDomain p)
  have hv : (retainedVertices (T := T) e 0).val = T.parent e := retainedVertices_zero e
  have ha : U.arity 0 = 3 := by
    change contractedArity (T := T) e 0 = mergedArity e
    unfold contractedArity
    exact ite_eq_left hv
  have hd : HEq (U.domain 0) (oneNodeParentDomain p) :=
    contractEdge_domain_at_merge hT e (oneNodeParentDomain p) 0 hv
  have hl : HEq (U.labels 0) (oneNodeParentLabels X Y) := by
    apply finLabels_heq (congrArg (· + 1) ha)
    intro j
    have h := contractEdge_label_at_mergedIndex hT e (oneNodeParentDomain p) hv
      (i := Fin.cast (congrArg (· + 1) ha).symm j) (j := j) rfl
    exact h.trans (congrFun (EdgeContraction.spliceLabels_twoTriangles X Y) j)
  exact zeroEdgeTree_eq_of_data U (oneNodeSmoothedTree X Y p) rfl rfl ha hd hl

/-- The one-node chart realizes the tracked corner clause at both strata. -/
theorem oneNodeSewing_trackedCorner {O : Type} (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2) (p : SewingParameters 1 0)
    (hnonneg : ∀ e, 0 ≤ p.1 e) :
    TrackedCornerLimit (oneNodeTree X Y) (oneNodeTree_valid X Y hleft hright)
      (oneNodeParentLabels X Y) oneNodeParentDomain p := by
  let hT := oneNodeTree_valid X Y hleft hright
  by_cases hp : SewingPositive p
  · have hzero (e : Fin 1) (he : e ≠ 0) : p.1 e = 0 :=
      (he (Subsingleton.elim _ _)).elim
    have hmatch := cornerTreeMatches_singleEdge hT p (0 : Fin 1) (hp 0) hzero (oneNodeParentDomain p)
    rw [oneNodeSmoothedTree_eq_contract X Y hleft hright p] at hmatch
    refine trackedCornerLimit_of_matches hmatch fun seq hseq hlim ↦ ?_
    exact ⟨_, oneNodeSewing_positiveLimit X Y seq hseq hp hlim⟩
  · have hz (e : Fin 1) : p.1 e = 0 := by
      refine le_antisymm (le_of_not_gt fun he ↦ hp (fun j ↦ ?_)) (hnonneg e)
      rw [show j = e from Subsingleton.elim _ _]
      exact he
    have hparam : p = oneNodeParameter 0 := by
      have h := oneNodeParameter_parameter p
      change oneNodeParameter (p.1 0) = p at h
      rw [hz 0] at h
      exact h.symm
    refine trackedCornerLimit_of_matches (cornerTreeMatches_allZero (oneNodeTree X Y) hT p hz)
      fun seq hseq hlim ↦ ?_
    rw [hparam] at hlim
    exact ⟨_, oneNodeSewing_treeConformalLimit X Y hleft hright seq hseq hlim⟩

namespace TwoEdgeCorner

/-- The two-edge origin retains the original tree and both actual node flags. -/
theorem trackedCorner_origin {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2) (hZL : X 1 = Z 0) (hZR : X 2 = Z 2) :
    TrackedCornerLimit (tree X Y Z) (tree_valid X Y Z hYL hYR hZL hZR)
      (parentLabels X Y Z) parentDomain (parameter 0 0) := by
  let hT := tree_valid X Y Z hYL hYR hZL hZR
  have hz (i : Fin 2) : (parameter 0 0).1 i = 0 := by fin_cases i <;> rfl
  refine trackedCornerLimit_of_matches (cornerTreeMatches_allZero (tree X Y Z) hT (parameter 0 0) hz)
    fun seq hseq hlim ↦ ?_
  exact ⟨_, treeConformalLimit_origin X Y Z hYL hYR hZL hZR seq hseq hlim⟩

/-- Each codimension-one face uses exactly the contracted tree built by the chart. -/
theorem trackedCorner_partial {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2) (hZL : X 1 = Z 0) (hZR : X 2 = Z 2)
    (sewn : Fin 2) (u : ℝ) (hu : 0 < u) :
    TrackedCornerLimit (tree X Y Z) (tree_valid X Y Z hYL hYR hZL hZR)
      (parentLabels X Y Z) parentDomain (partialParameter sewn u) := by
  let hT := tree_valid X Y Z hYL hYR hZL hZR
  have hpos : 0 < (partialParameter sewn u).1 sewn := by fin_cases sewn <;> exact hu
  have hzero (e : Fin 2) (he : e ≠ sewn) : (partialParameter sewn u).1 e = 0 := by
    fin_cases sewn <;> fin_cases e
    · exact (he rfl).elim
    · rfl
    · rfl
    · exact (he rfl).elim
  have hm : CornerTreeMatches (tree X Y Z) hT (partialParameter sewn u) (partialTree hT sewn u) := by
    exact cornerTreeMatches_singleEdge hT (partialParameter sewn u) sewn hpos hzero
      (Fin.cases (leftMergedDomain u) (fun _ ↦ rightMergedDomain u) sewn)
  exact trackedCornerLimit_of_matches hm fun seq hseq hlim ↦
    treeConformalLimit_partial X Y Z hYL hYR hZL hZR seq hseq sewn u hu hlim

/-- When both coordinates are positive, the certificate uses the actual pentagon. -/
theorem trackedCorner_positive {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2) (hZL : X 1 = Z 0) (hZR : X 2 = Z 2)
    (p : SewingParameters 2 0) (hp : SewingPositive p) :
    TrackedCornerLimit (tree X Y Z) (tree_valid X Y Z hYL hYR hZL hZR)
      (parentLabels X Y Z) parentDomain p := by
  let hT := tree_valid X Y Z hYL hYR hZL hZR
  let u := p.1 (0 : Fin 2)
  let Q := partialTree hT (0 : Fin 2) u
  let hQ := partialTree_valid hT (0 : Fin 2) u
  let e : Fin Q.edges := (0 : Fin 1)
  have hP : Q.parent e = (0 : Fin 2) := partialTree_parent hT 0 u
  have hRoot : Q.arity (0 : Fin 2) = 3 := partialTree_arity_root hT 0 u
  have hAP : Q.arity (Q.parent e) = 3 := (congrArg Q.arity hP).trans hRoot
  have hC : Q.arity e.succ = 2 := partialTree_arity_child hT 0 u
  have hN : mergedArity (T := Q) e = 4 := by
    unfold mergedArity
    rw [hAP, hC]
  let d : Domain (mergedArity (T := Q) e) := (congrArg Domain hN).mpr (parentDomain p)
  let U := contractEdge hQ e d
  have hv : (retainedVertices (T := Q) e 0).val = Q.parent e :=
    (retainedVertices_zero e).trans hP.symm
  have ha : U.arity 0 = 4 := by
    change contractedArity (T := Q) e 0 = 4
    unfold contractedArity
    rw [ite_eq_left hv, hN]
  have hd : HEq (U.domain 0) (parentDomain p) :=
    (contractEdge_domain_at_merge hQ e d 0 hv).trans (mpr_heq_of_sort_eq (congrArg Domain hN) _)
  have hRootLabels : HEq (Q.labels (Q.parent e)) (oneNodeParentLabels X Y) :=
    (dependent_apply_heq Q.labels hP).trans
      (finLabels_heq (congrArg (· + 1) hRoot) (partialTree_root_labels hT 0 u))
  have hChildLabels : HEq (Q.labels e.succ) Z :=
    finLabels_heq (congrArg (· + 1) hC) (partialTree_child_labels hT 0 u)
  have hs : (Q.slot e).val = (2 : Fin 3).val := by
    change ((partialTree hT (0 : Fin 2) u).slot (0 : Fin 1)).val = 2
    simpa using partialTree_retained_slot hT (0 : Fin 2) u
  have hSplice : EdgeContraction.spliceLabels (oneNodeParentLabels X Y) Z (2 : Fin 3)
      (by decide : 1 ≤ 2) = parentLabels X Y Z := by
    funext j
    fin_cases j <;> rfl
  have hl : HEq (U.labels 0) (parentLabels X Y Z) := by
    apply finLabels_heq (congrArg (· + 1) ha)
    intro j
    let i := Fin.cast (congrArg (· + 1) ha).symm j
    let j' := Fin.cast (congrArg (· + 1) hN).symm j
    have hf := contractEdge_label_at_mergedIndex hQ e d hv (i := i) (j := j') rfl
    refine hf.trans ?_
    exact (spliceLabels_congr hAP hC hRootLabels hChildLabels hs (i := j') (i' := j)
      (hpos' := (by decide : 1 ≤ 2)) rfl).trans (congrFun hSplice j)
  have hEq : U = smoothedTree X Y Z p :=
    zeroEdgeTree_eq_of_data U (smoothedTree X Y Z p) rfl rfl ha hd hl
  have hmatch : CornerTreeMatches (tree X Y Z) hT p U :=
    cornerTreeMatches_twoSews hT p hp (0 : Fin 2) (leftMergedDomain u) rfl e d
  rw [hEq] at hmatch
  exact trackedCornerLimit_of_matches hmatch fun seq hseq hlim ↦
    ⟨_, treeConformalLimit_positive X Y Z seq hseq hp hlim⟩

/-- The explicit two-edge star chart realizes all its tracked corner strata. -/
theorem trackedCorner {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2) (hZL : X 1 = Z 0) (hZR : X 2 = Z 2)
    (p : SewingParameters 2 0) (hnonneg : ∀ e, 0 ≤ p.1 e) :
    TrackedCornerLimit (tree X Y Z) (tree_valid X Y Z hYL hYR hZL hZR)
      (parentLabels X Y Z) parentDomain p := by
  by_cases hs : 0 < p.1 (0 : Fin 2)
  · by_cases ht : 0 < p.1 (1 : Fin 2)
    · exact trackedCorner_positive X Y Z hYL hYR hZL hZR p (by
        intro e
        fin_cases e
        · exact hs
        · exact ht)
    · have hEq : p = partialParameter 0 (p.1 0) := by
        refine Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ Fin.elim0 e)
        fin_cases e
        · rfl
        · exact le_antisymm (le_of_not_gt ht) (hnonneg 1)
      exact hEq.symm ▸ trackedCorner_partial X Y Z hYL hYR hZL hZR 0 (p.1 0) hs
  · by_cases ht : 0 < p.1 (1 : Fin 2)
    · have hEq : p = partialParameter 1 (p.1 1) := by
        refine Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ Fin.elim0 e)
        fin_cases e
        · exact le_antisymm (le_of_not_gt hs) (hnonneg 0)
        · rfl
      exact hEq.symm ▸ trackedCorner_partial X Y Z hYL hYR hZL hZR 1 (p.1 1) ht
    · have hEq : p = parameter 0 0 := by
        refine Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ Fin.elim0 e)
        fin_cases e
        · exact le_antisymm (le_of_not_gt hs) (hnonneg 0)
        · exact le_antisymm (le_of_not_gt ht) (hnonneg 1)
      exact hEq.symm ▸ trackedCorner_origin X Y Z hYL hYR hZL hZR

end TwoEdgeCorner

end JainFirst.NativeInterface.V2

