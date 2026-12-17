module

public import JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.OneNodeRecovery
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon

/-!
# Positive conformal limits for the arbitrary affine recurrence
-/

open Filter Set
open scoped BigOperators Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

private theorem sum_arity_zeroEdges (U : DomainTree O) (hU : U.edges = 0) :
    (∑ v, U.arity v) = U.arity 0 := by
  cases U with
  | mk edges ar dm lb pa sl =>
    change edges = 0 at hU
    subst edges
    exact Fin.sum_univ_one _

private theorem continuous_domainTransport {n m : ℕ} (h : n = m) :
    Continuous (fun d : Domain n ↦ (h ▸ d : Domain m)) := by
  subst m
  exact continuous_id

theorem affineContract_positive_edges (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) :
    (T.affineContract hT p (fun e ↦ (hp e).le)).contraction.tree.edges = 0 := by
  let A := (T.affineContract hT p (fun e ↦ (hp e).le)).contraction
  have hEmpty : IsEmpty {e : Fin T.edges // p.1 e = 0} := ⟨fun e ↦ (hp e.val).ne' e.property⟩
  exact A.edges_eq_card.trans (Finite.card_eq_zero_iff.mpr hEmpty)

/-- The actual sewn domains, with their fixed labels, converge to the exact
one-component tree of the positive limit parameter. -/
theorem affineContract_positive_conformalLimit (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (seq : ℕ → SewingParameters T.edges b) (p : SewingParameters T.edges b)
    (hseq : ∀ k, SewingPositive (seq k)) (hp : SewingPositive p)
    (hlim : Tendsto seq atTop (𝓝 p)) :
    let U := (T.affineContract hT p (fun e ↦ (hp e).le)).contraction.tree
    let Us (k : ℕ) := (T.affineContract hT (seq k) (fun e ↦ (hseq k e).le)).contraction.tree
    ∃ ds : ℕ → Domain (U.arity 0),
      (∀ k, HEq ((Us k).domain 0) (ds k)) ∧
      (∀ k, HEq ((Us k).labels 0) (U.labels 0)) ∧
      TreeConformalLimit (U.labels 0) ds U (fun _ _ ↦ DiscAutomorphism.refl) := by
  let A := (T.affineContract hT p (fun e ↦ (hp e).le)).contraction
  let U := A.tree
  let Us (k : ℕ) := (T.affineContract hT (seq k) (fun e ↦ (hseq k e).le)).contraction.tree
  have hz : U.edges = 0 := affineContract_positive_edges T hT p hp
  obtain ⟨es, hEs, hCon⟩ := affineContract_positive_family T hT seq p hseq hp hlim
  change ∃ ds : ℕ → Domain (U.arity 0), (∀ k, HEq ((Us k).domain 0) (ds k)) ∧
      (∀ k, HEq ((Us k).labels 0) (U.labels 0)) ∧ TreeConformalLimit _ ds U _
  refine ⟨fun k ↦ es k 0, ?_, ?_, A.valid, ?_, ?_, ?_⟩
  · intro k
    change HEq ((Us k).domain 0) (es k 0)
    have H : Us k = U.withComponentDomains (es k) := hEs k
    rw [H]
    rfl
  · intro k
    have H : Us k = U.withComponentDomains (es k) := hEs k
    rw [H]
    rfl
  · rw [sum_arity_zeroEdges U hz]
    omega
  · intro v
    have hv : v = 0 := Fin.ext (by have := v.isLt; omega)
    subst v
    let n := U.arity 0 - 1
    have hStable : 2 ≤ U.arity 0 := A.valid.1 0
    have hn : U.arity 0 = n + 1 := by dsimp only [n]; omega
    let X (i : Fin (n + 2)) := U.labels 0 (Fin.cast (congrArg (· + 1) hn.symm) i)
    let ds (k : ℕ) : Domain (n + 1) := hn ▸ es k 0
    let d : Domain (n + 1) := hn ▸ U.domain 0
    have hD : Tendsto ds atTop (𝓝 d) := by
      have hc := continuous_domainTransport hn
      exact hc.continuousAt.tendsto.comp (hCon 0)
    exact ⟨n,n,hn,hn,id,componentLimit_of_tendsto_domain X ds d hD⟩
  · intro e
    have he := e.isLt
    omega

end JainFirst.NativeInterface.V2.DomainTree

