module

public import JainFirst.NativeInterface.V2.NestedChainPlumbing
import all JainFirst.NativeInterface.V2.NestedChainPlumbing
import all JainFirst.NativeInterface.V2.TrackedCornerCharts
import all JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeRecovery
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.Disc
import all JainFirst.Floer.V4.Coherence

/-!
# Partial and positive faces of the nested chain

Each partial face contracts one edge using its four-marked sewing
representative, with the remaining node kept at the actual first input.
-/

open Filter Function Set
open scoped BigOperators Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.NestedChainPlumbing

open Floer DomainTree

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {X Y Z : Fin 3 → O}

/-- The actual partial corner, with the marked quadrilateral in its merged fibre. -/
@[expose] def partialTree (hT : (tree X Y Z).Valid) (sewn : Fin 2) (u : ℝ) : DomainTree O :=
  contractEdge hT sewn (TwoEdgeCorner.leftMergedDomain u)

private theorem retained_edge (sewn : Fin 2) :
    ((retainedEdges (T := tree X Y Z) sewn) (0 : Fin 1)).val = sewn.rev := by
  apply Fin.ext
  simp only [retainedEdges, omitEquiv_val]
  fin_cases sewn <;> rfl

private theorem retained_vertex_zero (sewn : Fin 2) :
    ((retainedVertices (T := tree X Y Z) sewn) (0 : Fin 2)).val = 0 :=
  retainedVertices_zero (T := tree X Y Z) sewn

private theorem retained_vertex_one (sewn : Fin 2) :
    ((retainedVertices (T := tree X Y Z) sewn) (1 : Fin 2)).val = sewn.rev.succ := by
  change ((retainedVertices (T := tree X Y Z) sewn) (0 : Fin 1).succ).val = sewn.rev.succ
  rw [retainedVertices_succ, retained_edge]

private theorem partial_parent (hT : (tree X Y Z).Valid) (sewn : Fin 2) (u : ℝ) :
    (partialTree hT sewn u).parent (0 : Fin 1) = (0 : Fin 2) := by
  have h := (contractEdge_valid hT sewn (TwoEdgeCorner.leftMergedDomain u)).2.1 (0 : Fin 1)
  apply Fin.ext
  exact Nat.lt_one_iff.mp h

private theorem partial_slot (hT : (tree X Y Z).Valid) (sewn : Fin 2) (u : ℝ) :
    ((partialTree hT sewn u).slot (0 : Fin 1)).val = 0 := by
  fin_cases sewn
  · let a : Fin 2 := 0
    let x := retainedNodalInput hT a (0 : Fin 1)
    have hx : x.val.1 = a.succ := by
      change (tree X Y Z).parent ((retainedEdges (T := tree X Y Z) a) (0 : Fin 1)).val = a.succ
      rw [retained_edge]
      rfl
    change (contractInput hT a x).2.val = 0
    exact contractInput_slot_child hT a x hx
  · let a : Fin 2 := 1
    let x := retainedNodalInput hT a (0 : Fin 1)
    have hx : x.val.1 = (0 : Fin 3) := by
      change (tree X Y Z).parent ((retainedEdges (T := tree X Y Z) a) (0 : Fin 1)).val = 0
      rw [retained_edge]
      rfl
    have hc : x.val.1 ≠ a.succ := by rw [hx]; change (0 : Fin 3) ≠ 2; decide
    have hp : x.val.1 ≠ (tree X Y Z).parent a := by rw [hx]; change (0 : Fin 3) ≠ 1; decide
    change (contractInput hT a x).2.val = 0
    exact contractInput_slot_other hT a x hc hp

private theorem partial_at_merge (hT : (tree X Y Z).Valid) (sewn : Fin 2) (u : ℝ) (v : Fin 2)
    (hv : ((retainedVertices (T := tree X Y Z) sewn) v).val = (tree X Y Z).parent sewn) :
    (partialTree hT sewn u).arity v = 3 ∧
      HEq ((partialTree hT sewn u).domain v) (TwoEdgeCorner.leftMergedDomain u) ∧
      HEq ((partialTree hT sewn u).labels v)
        (oneNodeParentLabels ((tree X Y Z).labels ((tree X Y Z).parent sewn)) ((tree X Y Z).labels sewn.succ)) := by
  have ha : (partialTree hT sewn u).arity v = 3 := by
    change contractedArity (T := tree X Y Z) sewn v = 3
    unfold contractedArity
    exact ite_eq_left hv
  refine ⟨ha, contractEdge_domain_at_merge hT sewn (TwoEdgeCorner.leftMergedDomain u) v hv, ?_⟩
  apply finLabels_heq (congrArg (· + 1) ha)
  intro j
  let i := Fin.cast (congrArg (· + 1) ha).symm j
  have H := contractEdge_label_at_mergedIndex hT sewn (TwoEdgeCorner.leftMergedDomain u) hv
    (i := i) (j := j) rfl
  refine H.trans ?_
  exact congrFun (EdgeContraction.spliceLabels_twoTriangles
    ((tree X Y Z).labels ((tree X Y Z).parent sewn)) ((tree X Y Z).labels sewn.succ)) j

private theorem partial_at_copy (hT : (tree X Y Z).Valid) (sewn : Fin 2) (u : ℝ) (v : Fin 2)
    (w : Fin 3) (hv : ((retainedVertices (T := tree X Y Z) sewn) v).val = w)
    (hw : w ≠ (tree X Y Z).parent sewn) :
    (partialTree hT sewn u).arity v = 2 ∧
      HEq ((partialTree hT sewn u).domain v) normalizedTriangle ∧
      HEq ((partialTree hT sewn u).labels v) ((tree X Y Z).labels w) := by
  have hne : ((retainedVertices (T := tree X Y Z) sewn) v).val ≠ (tree X Y Z).parent sewn := hv ▸ hw
  have ha : (partialTree hT sewn u).arity v = 2 := by
    change contractedArity (T := tree X Y Z) sewn v = 2
    unfold contractedArity
    exact ite_eq_right hne
  refine ⟨ha, ?_, ?_⟩
  · change HEq (contractedDomain (T := tree X Y Z) sewn (TwoEdgeCorner.leftMergedDomain u) v) normalizedTriangle
    unfold contractedDomain
    split
    · rename_i hb
      exact (hne hb).elim
    · apply mpr_heq_of_sort_eq
  · apply finLabels_heq (congrArg (· + 1) ha)
    intro j
    exact contractedLabel_at_copy hT sewn hv hw
      (i := Fin.cast (congrArg (· + 1) ha).symm j) (j := j) rfl

private def oneEdgeArity (r s : ℕ) (v : Fin 2) : ℕ :=
  Fin.cases (motive := fun _ : Fin 2 ↦ ℕ) (r + 1) (fun _ ↦ s + 1) v

private def oneEdgeTree {r s : ℕ} (d : Domain (r + 1)) (e : Domain (s + 1))
    (R : Fin (r + 2) → O) (C : Fin (s + 2) → O) : DomainTree O where
  edges := 1
  arity := oneEdgeArity r s
  domain := Fin.cases (motive := fun v : Fin 2 ↦ Domain (oneEdgeArity r s v)) d (fun _ ↦ e)
  labels := Fin.cases (motive := fun v : Fin 2 ↦ Fin (oneEdgeArity r s v + 1) → O) R (fun _ ↦ C)
  parent := fun _ ↦ 0
  slot := fun _ ↦ (0 : Fin (r + 1))

private theorem oneEdgeTree_eq_of_data (U V : DomainTree O) (hU : U.edges = 1) (hV : V.edges = 1)
    (hA : ∀ v : Fin 2, U.arity (Fin.cast (congrArg (· + 1) hU.symm) v) =
      V.arity (Fin.cast (congrArg (· + 1) hV.symm) v))
    (hD : ∀ v : Fin 2, HEq (U.domain (Fin.cast (congrArg (· + 1) hU.symm) v))
      (V.domain (Fin.cast (congrArg (· + 1) hV.symm) v)))
    (hL : ∀ v : Fin 2, HEq (U.labels (Fin.cast (congrArg (· + 1) hU.symm) v))
      (V.labels (Fin.cast (congrArg (· + 1) hV.symm) v)))
    (hP : (U.parent (Fin.cast hU.symm 0)).val = (V.parent (Fin.cast hV.symm 0)).val)
    (hS : (U.slot (Fin.cast hU.symm 0)).val = (V.slot (Fin.cast hV.symm 0)).val) :
    U = V := by
  cases U with
  | mk ne ar dm lb pa sl =>
      cases V with
      | mk ne' ar' dm' lb' pa' sl' =>
          change ne = 1 at hU
          change ne' = 1 at hV
          subst ne
          subst ne'
          have eA : ar = ar' := funext hA
          subst ar'
          have eD : dm = dm' := funext fun v ↦ eq_of_heq (hD v)
          subst dm'
          have eL : lb = lb' := funext fun v ↦ eq_of_heq (hL v)
          subst lb'
          have eP : pa = pa' := by funext e; fin_cases e; exact Fin.ext hP
          subst pa'
          have eS : sl = sl' := by funext e; fin_cases e; exact Fin.ext hS
          subst sl'
          rfl

private theorem partialTree_eq_outer (hT : (tree X Y Z).Valid) (u : ℝ) :
    partialTree hT (0 : Fin 2) u =
      oneEdgeTree (TwoEdgeCorner.leftMergedDomain u) normalizedTriangle (oneNodeParentLabels X Y) Z := by
  have hM := partial_at_merge hT 0 u 0 (retained_vertex_zero 0)
  have hC := partial_at_copy hT 0 u 1 (2 : Fin 3) (retained_vertex_one 0)
    (by change (2 : Fin 3) ≠ 0; decide)
  refine oneEdgeTree_eq_of_data _ _ rfl rfl ?_ ?_ ?_ ?_ (partial_slot hT 0 u)
  · intro v
    fin_cases v
    · exact hM.1
    · exact hC.1
  · intro v
    fin_cases v
    · exact hM.2.1
    · exact hC.2.1
  · intro v
    fin_cases v
    · exact hM.2.2
    · exact hC.2.2
  · exact congrArg Fin.val (partial_parent hT 0 u)

private theorem partialTree_eq_inner (hT : (tree X Y Z).Valid) (u : ℝ) :
    partialTree hT (1 : Fin 2) u =
      oneEdgeTree normalizedTriangle (TwoEdgeCorner.leftMergedDomain u) X (oneNodeParentLabels Y Z) := by
  have hC := partial_at_copy hT 1 u 0 (0 : Fin 3) (retained_vertex_zero 1)
    (by change (0 : Fin 3) ≠ 1; decide)
  have hM := partial_at_merge hT 1 u 1 (retained_vertex_one 1)
  refine oneEdgeTree_eq_of_data _ _ rfl rfl ?_ ?_ ?_ ?_ (partial_slot hT 1 u)
  · intro v
    fin_cases v
    · exact hC.1
    · exact hM.1
  · intro v
    fin_cases v
    · exact hC.2.1
    · exact hM.2.1
  · intro v
    fin_cases v
    · exact hC.2.2
    · exact hM.2.2
  · exact congrArg Fin.val (partial_parent hT 1 u)

private def twoGauges (gR gC : ℕ → DiscAutomorphism) (v : Fin 2) : ℕ → DiscAutomorphism :=
  Fin.cases gR (fun _ ↦ gC) v

private theorem oneEdge_limit {r s : ℕ} (d : Domain (r + 1)) (e : Domain (s + 1))
    (P : Fin 5 → O) (R : Fin (r + 2) → O) (C : Fin (s + 2) → O)
    (hV : (oneEdgeTree d e R C).Valid) (har : r + s = 3)
    (ds : ℕ → Domain 4) (gR gC : ℕ → DiscAutomorphism)
    (πR : Fin 5 → Fin (r + 2)) (πC : Fin 5 → Fin (s + 2))
    (hR : Floer.V4.ComponentLimit P R ds d gR πR)
    (hC : Floer.V4.ComponentLimit P C ds e gC πC)
    (hf : ∀ K : Set ℂ, IsCompact K → K ⊆ e.surface →
      TendstoUniformlyOn (fun k z ↦ (gR k).invFun ((gC k).toFun z))
        (fun _ ↦ d.puncture 1) atTop K)
    (hb : ∀ K : Set ℂ, IsCompact K → K ⊆ d.surface →
      TendstoUniformlyOn (fun k z ↦ (gC k).invFun ((gR k).toFun z))
        (fun _ ↦ e.puncture 0) atTop K) :
    TreeConformalLimit P ds (oneEdgeTree d e R C) (twoGauges gR gC) := by
  refine ⟨hV, ?_, ?_, ?_⟩
  · change 4 = (∑ v : Fin 2, (oneEdgeTree d e R C).arity v) - 1
    rw [Fin.sum_univ_two]
    change 4 = ((r + 1) + (s + 1)) - 1
    omega
  · intro v
    fin_cases v
    · exact ⟨3, r, rfl, rfl, πR, hR⟩
    · exact ⟨3, s, rfl, rfl, πC, hC⟩
  · intro edge
    have he : edge = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst edge
    exact ⟨hf, hb⟩

private theorem quad_surface_subset (u : ℝ) :
    (TwoEdgeCorner.leftMergedDomain u).surface ⊆ normalizedTriangle.surface :=
  TwoEdgeCorner.changedRootDomain_surface_subset (0 : Fin 2) u

private theorem quad_puncture_one (u : ℝ) :
    (TwoEdgeCorner.leftMergedDomain u).puncture 1 = normalizedTriangle.puncture 1 :=
  normalized_anchor_puncture _ (oneNodeParentDomain_normalized _) (1 : Fin 3)

private theorem quad_puncture_zero (u : ℝ) :
    (TwoEdgeCorner.leftMergedDomain u).puncture 0 = normalizedTriangle.puncture 0 :=
  normalized_anchor_puncture _ (oneNodeParentDomain_normalized _) 0

private theorem treeConformalLimit_outer {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2) (hZL : Y 0 = Z 0) (hZR : Y 1 = Z 2)
    (seq : ℕ → SewingParameters 2 0) (hseq : ∀ k, SewingPositive (seq k))
    (u : ℝ) (hu : 0 < u) (hlim : Tendsto seq atTop (𝓝 (TwoEdgeCorner.parameter u 0))) :
    ∃ g, TreeConformalLimit (parentLabels X Y Z) (fun k ↦ parentDomain (seq k))
      (partialTree (tree_valid X Y Z hYL hYR hZL hZR) 0 u) g := by
  let hT := tree_valid X Y Z hYL hYR hZL hZR
  let s (k : ℕ) := scale (seq k) 0
  let t (k : ℕ) := scale (seq k) 1
  have hS : Tendsto s atTop (𝓝 (oneNodeScale u)) := scale_tendsto hlim 0
  have hzT : Tendsto t atTop (𝓝 0) := by
    simpa only [t, (scale_parameter u 0).2, oneNodeScale_zero] using scale_tendsto hlim 1
  have hzST : Tendsto (fun k ↦ s k * t k) atTop (𝓝 0) := by simpa only [mul_zero] using hS.mul hzT
  let gR : ℕ → DiscAutomorphism := fun _ ↦ oneNodeChildGauge 1 one_pos
  have hst (k : ℕ) : 0 < s k * t k := mul_pos (scale_pos (hseq k) 0) (scale_pos (hseq k) 1)
  let gC : ℕ → DiscAutomorphism := fun k ↦ oneNodeChildGauge (s k * t k) (hst k)
  change ∃ g, TreeConformalLimit _ _ (partialTree hT 0 u) g
  rw [partialTree_eq_outer hT u]
  refine ⟨twoGauges gR gC, ?_⟩
  have hv := contractEdge_valid hT (0 : Fin 2) (TwoEdgeCorner.leftMergedDomain u)
  change (partialTree hT 0 u).Valid at hv
  rw [partialTree_eq_outer hT u] at hv
  refine oneEdge_limit _ _ _ _ _ hv (by decide) _ gR gC _ _
    (rootMergedComponentLimit X Y Z u hu seq hseq hS hzST)
    (leafComponentLimit X Y Z hYL hZL hZR seq hseq hzT hzST) ?_ ?_
  · intro K hK hKS
    rw [quad_puncture_one]
    simpa only [gR, gC, one_mul] using
      relativeForwardLimit (fun _ ↦ 1) (fun k ↦ s k * t k) (fun _ ↦ one_pos) hst hzST K hK hKS
  · intro K hK hKS
    simpa only [gR, gC, one_mul] using
      relativeBackwardLimit (fun _ ↦ 1) (fun k ↦ s k * t k) (fun _ ↦ one_pos) hst hzST K hK
        (hKS.trans (quad_surface_subset u))

private theorem treeConformalLimit_inner {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2) (hZL : Y 0 = Z 0) (hZR : Y 1 = Z 2)
    (seq : ℕ → SewingParameters 2 0) (hseq : ∀ k, SewingPositive (seq k))
    (u : ℝ) (hu : 0 < u) (hlim : Tendsto seq atTop (𝓝 (TwoEdgeCorner.parameter 0 u))) :
    ∃ g, TreeConformalLimit (parentLabels X Y Z) (fun k ↦ parentDomain (seq k))
      (partialTree (tree_valid X Y Z hYL hYR hZL hZR) 1 u) g := by
  let hT := tree_valid X Y Z hYL hYR hZL hZR
  let s (k : ℕ) := scale (seq k) 0
  let t (k : ℕ) := scale (seq k) 1
  have hTend : Tendsto t atTop (𝓝 (oneNodeScale u)) := scale_tendsto hlim 1
  have hzS : Tendsto s atTop (𝓝 0) := by
    simpa only [s, (scale_parameter 0 u).1, oneNodeScale_zero] using scale_tendsto hlim 0
  have hzST : Tendsto (fun k ↦ s k * t k) atTop (𝓝 0) := by simpa only [zero_mul] using hzS.mul hTend
  let gR : ℕ → DiscAutomorphism := fun _ ↦ oneNodeChildGauge 1 one_pos
  have hs (k : ℕ) : 0 < s k := scale_pos (hseq k) 0
  let gC : ℕ → DiscAutomorphism := fun k ↦ oneNodeChildGauge (s k) (hs k)
  change ∃ g, TreeConformalLimit _ _ (partialTree hT 1 u) g
  rw [partialTree_eq_inner hT u]
  refine ⟨twoGauges gR gC, ?_⟩
  have hv := contractEdge_valid hT (1 : Fin 2) (TwoEdgeCorner.leftMergedDomain u)
  change (partialTree hT 1 u).Valid at hv
  rw [partialTree_eq_inner hT u] at hv
  refine oneEdge_limit _ _ _ _ _ hv (by decide) _ gR gC _ _
    (rootComponentLimit X Y Z seq hseq hzS hzST)
    (middleMergedComponentLimit X Y Z hYL hYR u hu seq hseq hzS hTend) ?_ ?_
  · intro K hK hKS
    simpa only [gR, gC, one_mul] using
      relativeForwardLimit (fun _ ↦ 1) s (fun _ ↦ one_pos) hs hzS K hK
        (hKS.trans (quad_surface_subset u))
  · intro K hK hKS
    rw [quad_puncture_zero]
    simpa only [gR, gC, one_mul] using
      relativeBackwardLimit (fun _ ↦ 1) s (fun _ ↦ one_pos) hs hzS K hK hKS

/-- At a partial face the retained node has the exact contracted conformal limit. -/
theorem treeConformalLimit_partial {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2) (hZL : Y 0 = Z 0) (hZR : Y 1 = Z 2)
    (seq : ℕ → SewingParameters 2 0) (hseq : ∀ k, SewingPositive (seq k))
    (sewn : Fin 2) (u : ℝ) (hu : 0 < u)
    (hlim : Tendsto seq atTop (𝓝 (TwoEdgeCorner.partialParameter sewn u))) :
    ∃ g, TreeConformalLimit (parentLabels X Y Z) (fun k ↦ parentDomain (seq k))
      (partialTree (tree_valid X Y Z hYL hYR hZL hZR) sewn u) g := by
  fin_cases sewn
  · exact treeConformalLimit_outer X Y Z hYL hYR hZL hZR seq hseq u hu hlim
  · exact treeConformalLimit_inner X Y Z hYL hYR hZL hZR seq hseq u hu hlim

/-- The smooth stratum is represented by the same five-marked sewn parent. -/
@[expose] def smoothedTree {O : Type} (X Y Z : Fin 3 → O) (p : SewingParameters 2 0) : DomainTree O where
  edges := 0
  arity := fun _ ↦ 4
  domain := fun _ ↦ parentDomain p
  labels := fun _ ↦ parentLabels X Y Z
  parent := Fin.elim0
  slot := Fin.elim0

theorem treeConformalLimit_positive {O : Type} (X Y Z : Fin 3 → O)
    (seq : ℕ → SewingParameters 2 0) (hseq : ∀ k, SewingPositive (seq k)) {p : SewingParameters 2 0}
    (hp : SewingPositive p) (hlim : Tendsto seq atTop (𝓝 p)) :
    TreeConformalLimit (parentLabels X Y Z) (fun k ↦ parentDomain (seq k)) (smoothedTree X Y Z p)
      (fun _ _ ↦ DiscAutomorphism.refl) := by
  have hV : (smoothedTree X Y Z p).Valid :=
    ⟨fun _ ↦ (by decide : 2 ≤ (4 : ℕ)), fun e ↦ Fin.elim0 e, fun e ↦ Fin.elim0 e, fun e ↦ Fin.elim0 e⟩
  refine ⟨hV, by simp [smoothedTree], ?_, fun e ↦ Fin.elim0 e⟩
  intro v
  exact ⟨3, 3, rfl, rfl, id, componentLimit_of_tendsto_domain (parentLabels X Y Z)
    (fun k ↦ parentDomain (seq k)) (parentDomain p) (parentDomain_tendsto_positive hseq hp hlim)⟩

theorem trackedCorner_origin {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2) (hZL : Y 0 = Z 0) (hZR : Y 1 = Z 2) :
    TrackedCornerLimit (tree X Y Z) (tree_valid X Y Z hYL hYR hZL hZR)
      (parentLabels X Y Z) parentDomain (TwoEdgeCorner.parameter 0 0) := by
  let hT := tree_valid X Y Z hYL hYR hZL hZR
  have hzero (i : Fin 2) : (TwoEdgeCorner.parameter 0 0).1 i = 0 := by fin_cases i <;> rfl
  refine trackedCornerLimit_of_matches
    (cornerTreeMatches_allZero (tree X Y Z) hT (TwoEdgeCorner.parameter 0 0) hzero) fun seq hp hlim ↦ ?_
  exact ⟨_, treeConformalLimit_origin X Y Z hYL hYR hZL hZR seq hp hlim⟩

theorem trackedCorner_partial {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2) (hZL : Y 0 = Z 0) (hZR : Y 1 = Z 2)
    (sewn : Fin 2) (u : ℝ) (hu : 0 < u) :
    TrackedCornerLimit (tree X Y Z) (tree_valid X Y Z hYL hYR hZL hZR)
      (parentLabels X Y Z) parentDomain (TwoEdgeCorner.partialParameter sewn u) := by
  let hT := tree_valid X Y Z hYL hYR hZL hZR
  have hpos : 0 < (TwoEdgeCorner.partialParameter sewn u).1 sewn := by fin_cases sewn <;> exact hu
  have hzero (e : Fin 2) (he : e ≠ sewn) : (TwoEdgeCorner.partialParameter sewn u).1 e = 0 := by
    fin_cases sewn <;> fin_cases e
    · exact (he rfl).elim
    · rfl
    · rfl
    · exact (he rfl).elim
  have hm : CornerTreeMatches (tree X Y Z) hT (TwoEdgeCorner.partialParameter sewn u) (partialTree hT sewn u) :=
    cornerTreeMatches_singleEdge hT _ sewn hpos hzero (TwoEdgeCorner.leftMergedDomain u)
  exact trackedCornerLimit_of_matches hm fun seq hseq hlim ↦
    treeConformalLimit_partial X Y Z hYL hYR hZL hZR seq hseq sewn u hu hlim

theorem trackedCorner_positive {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2) (hZL : Y 0 = Z 0) (hZR : Y 1 = Z 2)
    (p : SewingParameters 2 0) (hp : SewingPositive p) :
    TrackedCornerLimit (tree X Y Z) (tree_valid X Y Z hYL hYR hZL hZR)
      (parentLabels X Y Z) parentDomain p := by
  let hT := tree_valid X Y Z hYL hYR hZL hZR
  let u := p.1 (1 : Fin 2)
  let Q := partialTree hT (1 : Fin 2) u
  let hQ := contractEdge_valid hT (1 : Fin 2) (TwoEdgeCorner.leftMergedDomain u)
  let e : Fin Q.edges := (0 : Fin 1)
  have hRoot := partial_at_copy hT 1 u 0 (0 : Fin 3) (retained_vertex_zero 1)
    (by change (0 : Fin 3) ≠ 1; decide)
  have hChild := partial_at_merge hT 1 u 1 (retained_vertex_one 1)
  have hP : Q.parent e = (0 : Fin 2) := partial_parent hT 1 u
  have hAP : Q.arity (Q.parent e) = 2 := (congrArg Q.arity hP).trans hRoot.1
  have hC : Q.arity e.succ = 3 := hChild.1
  have hN : mergedArity (T := Q) e = 4 := by
    unfold mergedArity
    rw [hAP, hC]
  let d : Domain (mergedArity (T := Q) e) := (congrArg Domain hN).mpr (parentDomain p)
  let U := contractEdge hQ e d
  have hv : (retainedVertices (T := Q) e 0).val = Q.parent e := (retainedVertices_zero e).trans hP.symm
  have ha : U.arity 0 = 4 := by
    change contractedArity (T := Q) e 0 = 4
    unfold contractedArity
    rw [ite_eq_left hv, hN]
  have hd : HEq (U.domain 0) (parentDomain p) :=
    (contractEdge_domain_at_merge hQ e d 0 hv).trans (mpr_heq_of_sort_eq (congrArg Domain hN) _)
  have hRootLabels : HEq (Q.labels (Q.parent e)) X :=
    (dependent_apply_heq Q.labels hP).trans hRoot.2.2
  have hChildLabels : HEq (Q.labels e.succ) (oneNodeParentLabels Y Z) := hChild.2.2
  have hs : (Q.slot e).val = (0 : Fin 2).val := partial_slot hT 1 u
  have hSplice : EdgeContraction.spliceLabels X (oneNodeParentLabels Y Z) (0 : Fin 2)
      (by decide : 1 ≤ 3) = parentLabels X Y Z := by
    funext i
    fin_cases i <;> rfl
  have hl : HEq (U.labels 0) (parentLabels X Y Z) := by
    apply finLabels_heq (congrArg (· + 1) ha)
    intro j
    let i := Fin.cast (congrArg (· + 1) ha).symm j
    let j' := Fin.cast (congrArg (· + 1) hN).symm j
    have hf := contractEdge_label_at_mergedIndex hQ e d hv (i := i) (j := j') rfl
    exact hf.trans ((spliceLabels_congr hAP hC hRootLabels hChildLabels hs (i := j') (i' := j)
      (hpos' := (by decide : 1 ≤ 3)) rfl).trans (congrFun hSplice j))
  have hEq : U = smoothedTree X Y Z p :=
    zeroEdgeTree_eq_of_data U (smoothedTree X Y Z p) rfl rfl ha hd hl
  have hmatch : CornerTreeMatches (tree X Y Z) hT p U :=
    cornerTreeMatches_twoSews hT p hp (1 : Fin 2) (TwoEdgeCorner.leftMergedDomain u) rfl e d
  rw [hEq] at hmatch
  exact trackedCornerLimit_of_matches hmatch fun seq hseq hlim ↦
    ⟨_, treeConformalLimit_positive X Y Z seq hseq hp hlim⟩

private theorem parameter_eta (p : SewingParameters 2 0) :
    p = TwoEdgeCorner.parameter (p.1 0) (p.1 1) := by
  refine Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ Fin.elim0 e)
  fin_cases e <;> rfl

/-- All nonnegative sewing parameters have the exact tracked corner tree. -/
theorem trackedCorner {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2) (hZL : Y 0 = Z 0) (hZR : Y 1 = Z 2)
    (p : SewingParameters 2 0) (hnonneg : ∀ e, 0 ≤ p.1 e) :
    TrackedCornerLimit (tree X Y Z) (tree_valid X Y Z hYL hYR hZL hZR)
      (parentLabels X Y Z) parentDomain p := by
  have hp := parameter_eta p
  by_cases hs : 0 < p.1 (0 : Fin 2)
  · by_cases ht : 0 < p.1 (1 : Fin 2)
    · exact trackedCorner_positive X Y Z hYL hYR hZL hZR p (by
        intro i
        fin_cases i
        · exact hs
        · exact ht)
    · rw [show p.1 1 = 0 from le_antisymm (le_of_not_gt ht) (hnonneg 1)] at hp
      exact hp.symm ▸ trackedCorner_partial X Y Z hYL hYR hZL hZR 0 (p.1 0) hs
  · rw [show p.1 0 = 0 from le_antisymm (le_of_not_gt hs) (hnonneg 0)] at hp
    by_cases ht : 0 < p.1 (1 : Fin 2)
    · exact hp.symm ▸ trackedCorner_partial X Y Z hYL hYR hZL hZR 1 (p.1 1) ht
    · rw [show p.1 1 = 0 from le_antisymm (le_of_not_gt ht) (hnonneg 1)] at hp
      exact hp.symm ▸ trackedCorner_origin X Y Z hYL hYR hZL hZR

end JainFirst.NativeInterface.V2.NestedChainPlumbing

