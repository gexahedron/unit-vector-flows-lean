module

public import JainFirst.NativeInterface.V2.TreeLimitExternalOrder
public import JainFirst.NativeInterface.V2.SingleComponentClusterLabels
import all JainFirst.Floer.V4.Coherence
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.V2.TreeLimitExternalOrder
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.AffineTreeParent

/-! A labelled conformal tree limit has the exact parent label list
obtained by sewing its ordered external flags. -/

open Filter Function Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer DomainTree

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private theorem component_cluster_labels_cast {O : Type} {n m r s : ℕ}
    (X : Fin (n+1) → O) (Y : Fin (m+1) → O) (ds : ℕ → Domain n) (d : Domain m)
    (φ : ℕ → DiscAutomorphism) (hmStable : 2 ≤ m) (en : n = r+1) (em : m = s+1)
    (π : Fin (r+2) → Fin (s+2))
    (h : V4.ComponentLimit
      (fun i ↦ X (Fin.cast (congrArg (·+1) en.symm) i))
      (fun i ↦ Y (Fin.cast (congrArg (·+1) em.symm) i))
      (fun k ↦ en ▸ ds k) (em ▸ d) φ π)
    (ρ : Fin (n+1) → Fin (m+1))
    (hρ : ∀ i, Tendsto (fun k ↦ (φ k).invFun ((ds k).puncture i)) atTop
      (𝓝 (d.puncture (ρ i)))) :
    (∀ i, Y i ∈ range X) ∧
      ∀ (i : Fin m) (j : Fin n), (∀ k : Fin n, ρ k.succ = i.succ → k = j) →
        X j.castSucc = Y i.castSucc ∧
          (i.succ = Fin.last m → X j.succ = Y i.succ) := by
  subst n
  subst m
  change V4.ComponentLimit X Y ds d φ π at h
  have hEq (i : Fin (r+2)) : π i = ρ i :=
    V4.polygonDomain_puncture_injective d (tendsto_nhds_unique (h.2.2.1 i) (hρ i))
  let L := firstFiniteClusterIndex (componentLimit_surjective h) (componentLimit_output h)
  let R := lastFiniteClusterIndex (componentLimit_surjective h) (componentLimit_output h)
  obtain ⟨hL,hR⟩ := componentLimit_clusterBoundaryLabels (by omega : 1 ≤ s) h
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact ⟨(R (Fin.last s)).succ,hR⟩
    · exact ⟨(L j).castSucc,hL j⟩
  · intro i j hUnique
    have hFirst : L i = j := hUnique (L i) (by
      rw [← hEq]
      exact cluster_firstFiniteClusterIndex _ _ i)
    refine ⟨?_ ,?_⟩
    · exact (congrArg (fun z : Fin (r+1) ↦ X z.castSucc) hFirst).symm.trans (hL i)
    · intro hi
      have hs : (Fin.last s).succ = Fin.last (s+1) := Fin.ext rfl
      have hI : i = Fin.last s := Fin.succ_injective _ (hi.trans hs.symm)
      subst i
      have hLast : R (Fin.last s) = j := hUnique (R (Fin.last s)) (by
        rw [← hEq]
        exact cluster_lastFiniteClusterIndex _ _ _)
      exact (congrArg (fun z : Fin (r+1) ↦ X z.succ) hLast).symm.trans hR

private theorem TreeConformalLimit.component_cluster_labels {O : Type} {n : ℕ}
    {X : Fin (n+1) → O} {ds : ℕ → Domain n} {T : DomainTree O}
    {φ : Fin (T.edges+1) → ℕ → DiscAutomorphism}
    (h : TreeConformalLimit X ds T φ) (v : Fin (T.edges+1)) :
    (∀ i, T.labels v i ∈ range X) ∧
      ∀ (i : Fin (T.arity v)) (j : Fin n),
        (∀ k : Fin n, h.markClusters.cluster v k.succ = i.succ → k = j) →
        X j.castSucc = T.labels v i.castSucc ∧
          (i.succ = Fin.last (T.arity v) → X j.succ = T.labels v i.succ) := by
  obtain ⟨r,s,hn,hm,π,hπ⟩ := h.2.2.1 v
  exact component_cluster_labels_cast X (T.labels v) ds (T.domain v) (φ v)
    (h.1.1 v) hn hm π hπ (h.markClusters.cluster v) (h.markClusters.limit v)

/-- At a fixed ordered parent list all component labels are drawn from its
finite range, even when the ambient label type is uncountable. -/
theorem TreeConformalLimit.labels_mem_range {O : Type} {n : ℕ}
    {X : Fin (n+1) → O} {ds : ℕ → Domain n} {T : DomainTree O}
    {φ : Fin (T.edges+1) → ℕ → DiscAutomorphism}
    (h : TreeConformalLimit X ds T φ) (v : Fin (T.edges+1)) (i : Fin (T.arity v+1)) :
    T.labels v i ∈ range X :=
  (h.component_cluster_labels v).1 i

/-- The exact ordered parent labels are forced by the external singleton
clusters of the tree limit. -/
theorem TreeConformalLimit.affineParentLabels_eq {O : Type} {T : DomainTree O}
    {X : Fin (T.sewnArity+1) → O} {ds : ℕ → Domain T.sewnArity}
    {φ : Fin (T.edges+1) → ℕ → DiscAutomorphism}
    (h : TreeConformalLimit X ds T φ) (b : ℕ) : T.affineParentLabels h.1 b = X := by
  let p := T.unitSewingParameter b
  let hp := T.unitSewingParameter_positive b
  let E := T.affineParentExternalIndex h.1 p hp
  let C := h.markClusters
  have hE : C.externalIndex h.1 = E := C.externalIndex_eq_affine h.1 p hp
  have hLabel (x : T.ExternalInput) :
      X (E x).castSucc = T.labels x.val.1 x.val.2.castSucc ∧
        (x.val.2.succ = Fin.last (T.arity x.val.1) →
          X (E x).succ = T.labels x.val.1 x.val.2.succ) :=
    (h.component_cluster_labels x.val.1).2 x.val.2 (E x) (fun k hk ↦
      (C.externalIndex_unique h.1 x k hk).trans
        (congrArg (fun f : T.ExternalInput ≃ Fin T.sewnArity ↦ f x) hE))
  funext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · have hN := T.sewnArity_stable h.1
    let last : Fin T.sewnArity := ⟨T.sewnArity-1,by omega⟩
    have hLast : last.succ = Fin.last T.sewnArity := by
      apply Fin.ext
      change T.sewnArity - 1 + 1 = T.sewnArity
      omega
    let x := E.symm last
    have hx : E x = last := E.apply_symm_apply last
    have hMk : C.cluster x.val.1 last.succ = x.val.2.succ := by
      have H := C.externalIndex_mark h.1 x
      rwa [hE,hx] at H
    have hF : x.val.2.succ = Fin.last (T.arity x.val.1) := by
      by_contra hne
      obtain ⟨k,hk⟩ := C.surj x.val.1 (Fin.last (T.arity x.val.1))
      have hLt : C.cluster x.val.1 last.succ < C.cluster x.val.1 k := by
        rw [hMk,hk]
        exact lt_of_le_of_ne (Fin.le_last _) hne
      have hNe : C.cluster x.val.1 last.succ ≠ 0 := hMk ▸ Fin.succ_ne_zero _
      have H := C.finite_order x.val.1 last.succ k hNe hLt
      rw [hLast] at H
      exact (not_lt_of_ge (Fin.le_last k)) H
    have H := (congrArg Prod.snd (T.affineParentExternalIndex_labels h.1 p hp x)).trans
      ((hLabel x).2 hF).symm
    rwa [hx,hLast] at H
  · obtain ⟨x,hx⟩ := E.surjective i
    have H := (congrArg Prod.fst (T.affineParentExternalIndex_labels h.1 p hp x)).trans
      (hLabel x).1.symm
    rwa [hx] at H

end JainFirst.NativeInterface.V2
