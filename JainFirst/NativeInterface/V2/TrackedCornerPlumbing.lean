module

public import JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
# Retained flags in the realized plumbing corner

The contraction certificate and the sequential conformal limit refer to one
and the same tree, including its component domains.
-/

public noncomputable section

open Filter Set Relation
open scoped BigOperators Topology

namespace JainFirst.NativeInterface.V2

open DomainTree

variable {O : Type} {T : DomainTree O} {hT : T.Valid} {b n : ℕ}

/-- The unchanged geometric tree when no node is sewn. -/
def DomainTree.retainAllContraction (T : DomainTree O) (hT : T.Valid)
    (keep : Set (Fin T.edges)) (h : ∀ e, e ∈ keep) : EdgeSetContraction T hT keep :=
  DomainTree.identityContraction T hT keep h

/-- Each input slot of a derived contraction comes from an actual ordered
one-edge splice. Installing conformal domains preserves those slots. -/
inductive DomainTree.EdgeSetContraction.OrderedSplices :
    {T : DomainTree O} → {hT : T.Valid} → {keep : Set (Fin T.edges)} →
    EdgeSetContraction T hT keep → Prop
  | retainAll (T : DomainTree O) (hT : T.Valid) (keep : Set (Fin T.edges)) (h : ∀ e, e ∈ keep) :
      OrderedSplices (T.retainAllContraction hT keep h)
  | splice {T : DomainTree O} {hT : T.Valid} {keep : Set (Fin T.edges)}
      (a : Fin T.edges) (domain : Domain (mergedArity a)) (hsub : keep ⊆ {e | e ≠ a})
      (B : EdgeSetContraction (singleEdgeContraction hT a domain).tree
        (singleEdgeContraction hT a domain).valid ((singleEdgeContraction hT a domain).pullbackKeep keep))
      (hB : OrderedSplices B) : OrderedSplices ((singleEdgeContraction hT a domain).compose hsub B)
  | installDomains {T : DomainTree O} {hT : T.Valid} {keep : Set (Fin T.edges)}
      {A : EdgeSetContraction T hT keep} (hA : OrderedSplices A)
      (d : ∀ v, (∃ e, e ∉ keep ∧ A.vertex (T.parent e) = v) → Domain (A.tree.arity v)) :
      OrderedSplices (A.withMergedDomains d)

private theorem contractBounded_ordered (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (keep : Set (Fin T.edges)) (hf : T.edges ≤ fuel) : (contractBounded fuel T hT keep hf).OrderedSplices := by
  induction fuel generalizing T with
  | zero =>
      rw [contractBounded]
      exact .retainAll _ _ _ _
  | succ fuel ih =>
      rw [contractBounded]
      split
      · exact .retainAll _ _ _ _
      · exact .splice _ _ _ _ (ih _ _ _ _)

theorem DomainTree.contractEdgeSet_ordered (T : DomainTree O) (hT : T.Valid)
    (keep : Set (Fin T.edges)) : (T.contractEdgeSet hT keep).OrderedSplices :=
  contractBounded_ordered T.edges T hT keep le_rfl

/-- The actual corner tree has the retained edges, connected fibres and ordered
labelled flags of the source tree at these coordinates. -/
def CornerTreeMatches (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges b) (U : DomainTree O) : Prop :=
  ∃ A : EdgeSetContraction T hT {e | p.1 e = 0}, A.OrderedSplices ∧ A.tree = U

theorem DomainTree.EdgeSetContraction.cornerTreeMatches {p : SewingParameters T.edges b}
    (A : EdgeSetContraction T hT {e | p.1 e = 0}) (hA : A.OrderedSplices) : CornerTreeMatches T hT p A.tree :=
  ⟨A, hA, rfl⟩

theorem contractCorner_matches (T : DomainTree O) (hT : T.Valid) (p : SewingParameters T.edges b) :
    CornerTreeMatches T hT p (T.contractCorner hT p).tree :=
  (T.contractCorner hT p).cornerTreeMatches (T.contractEdgeSet_ordered hT _)

theorem CornerTreeMatches.valid_edges {p : SewingParameters T.edges b} {U : DomainTree O}
    (h : CornerTreeMatches T hT p U) : U.Valid ∧ U.edges = Nat.card {e : Fin T.edges | p.1 e = 0} := by
  obtain ⟨A, _, rfl⟩ := h
  exact ⟨A.valid, A.edges_eq_card⟩

/-- On a nonnegative sewing face every matched fibre is a component of the
positive-edge subgraph. This applies to the actual geometric witnesses as well. -/
theorem DomainTree.EdgeSetContraction.cornerFibre {p : SewingParameters T.edges b}
    (A : EdgeSetContraction T hT {e | p.1 e = 0}) (hp : ∀ e, 0 ≤ p.1 e)
    (v w : Fin (T.edges + 1)) : A.vertex v = A.vertex w ↔
      EqvGen (fun x y ↦ ∃ e : Fin T.edges, 0 < p.1 e ∧ x = T.parent e ∧ y = e.succ) v w := by
  rw [A.fibre]
  let R (x y : Fin (T.edges + 1)) := ∃ e : Fin T.edges, 0 < p.1 e ∧ x = T.parent e ∧ y = e.succ
  have h₁ : T.removedJoin {e | p.1 e = 0} ≤ R := by
    rintro x y ⟨e, he, hx, hy⟩
    exact ⟨e, lt_of_le_of_ne (hp e) (Ne.symm he), hx, hy⟩
  have h₂ : R ≤ T.removedJoin {e | p.1 e = 0} := by
    rintro x y ⟨e, he, hx, hy⟩
    exact ⟨e, he.ne', hx, hy⟩
  exact ⟨EqvGen.mono h₁ v w, EqvGen.mono h₂ v w⟩

/-- At the all-zero corner the original geometric tree is its own contraction. -/
theorem cornerTreeMatches_allZero (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges b) (hp : ∀ e, p.1 e = 0) : CornerTreeMatches T hT p T := by
  exact ⟨identityContraction T hT {e | p.1 e = 0} hp, .retainAll _ _ _ _, rfl⟩

/-- Sewing a single edge matches the exact tree with the supplied merged domain. -/
theorem cornerTreeMatches_singleEdge (hT : T.Valid) (p : SewingParameters T.edges b)
    (a : Fin T.edges) (ha : 0 < p.1 a) (hzero : ∀ e, e ≠ a → p.1 e = 0)
    (merged : Domain (mergedArity a)) : CornerTreeMatches T hT p (contractEdge hT a merged) := by
  let keep : Set (Fin T.edges) := {e | p.1 e = 0}
  let A := singleEdgeContraction hT a merged
  have hsub : keep ⊆ {e | e ≠ a} := fun _ he hEq ↦ ha.ne' (hEq ▸ he)
  have hkeep (e : Fin A.tree.edges) : e ∈ A.pullbackKeep keep :=
    hzero (A.retained e).val (A.retained e).property
  let B := identityContraction A.tree A.valid (A.pullbackKeep keep) hkeep
  exact ⟨A.compose hsub B, .splice a merged hsub B (.retainAll _ _ _ _), rfl⟩

/-- When two edges sew, the second contraction can use the actual smooth
parent domain. The intermediate representative can also be supplied by the chart. -/
theorem cornerTreeMatches_twoSews (hT : T.Valid) (p : SewingParameters T.edges b)
    (hp : SewingPositive p) (a : Fin T.edges) (d : Domain (mergedArity a))
    (hcard : (contractEdge hT a d).edges = 1) (e : Fin (contractEdge hT a d).edges)
    (d' : Domain (mergedArity e)) : CornerTreeMatches T hT p
      (contractEdge (contractEdge_valid hT a d) e d') := by
  let keep : Set (Fin T.edges) := {i | p.1 i = 0}
  let A := singleEdgeContraction hT a d
  have hsub : keep ⊆ {i | i ≠ a} := fun i hi ↦ ((hp i).ne' hi).elim
  have hsub' : A.pullbackKeep keep ⊆ {f | f ≠ e} :=
    fun f hf ↦ ((hp (A.retained f).val).ne' hf).elim
  let B := singleEdgeContraction A.valid e d'
  have hnone (f : Fin B.tree.edges) : f ∈ B.pullbackKeep (A.pullbackKeep keep) := by
    have hf := f.isLt
    change f.val < (contractEdge hT a d).edges - 1 at hf
    omega
  let C := identityContraction B.tree B.valid (B.pullbackKeep (A.pullbackKeep keep)) hnone
  refine ⟨A.compose hsub (B.compose hsub' C), .splice a d hsub _ ?_, rfl⟩
  exact .splice e d' hsub' C (.retainAll _ _ _ _)

/-- The corner certificate and the conformal limit use the same component domains. -/
def TrackedCornerLimit (T : DomainTree O) (hT : T.Valid)
    (X : Fin (n + 1) → O) (parentDomain : SewingParameters T.edges b → Domain n)
    (p : SewingParameters T.edges b) : Prop :=
  ∃ A : EdgeSetContraction T hT {e | p.1 e = 0}, A.OrderedSplices ∧
    ∀ seq, (∀ k, SewingPositive (seq k)) → Tendsto seq atTop (𝓝 p) →
      ∃ r, TreeConformalLimit X (fun k ↦ parentDomain (seq k)) A.tree r

theorem trackedCornerLimit_of_matches {X : Fin (n + 1) → O}
    {parentDomain : SewingParameters T.edges b → Domain n} {p : SewingParameters T.edges b}
    {U : DomainTree O} (h : CornerTreeMatches T hT p U)
    (hlimit : ∀ seq, (∀ k, SewingPositive (seq k)) → Tendsto seq atTop (𝓝 p) →
      ∃ r, TreeConformalLimit X (fun k ↦ parentDomain (seq k)) U r) :
    TrackedCornerLimit T hT X parentDomain p := by
  obtain ⟨A, hA, rfl⟩ := h
  exact ⟨A, hA, hlimit⟩

theorem TrackedCornerLimit.toCounted {X : Fin (n + 1) → O}
    {parentDomain : SewingParameters T.edges b → Domain n} {p : SewingParameters T.edges b}
    (h : TrackedCornerLimit T hT X parentDomain p) :
    ∃ U : DomainTree O, U.Valid ∧ U.edges = Nat.card {e : Fin T.edges | p.1 e = 0} ∧
      ∀ seq, (∀ k, SewingPositive (seq k)) → Tendsto seq atTop (𝓝 p) →
        ∃ r, TreeConformalLimit X (fun k ↦ parentDomain (seq k)) U r := by
  obtain ⟨A, _, hlimit⟩ := h
  exact ⟨A.tree, A.valid, A.edges_eq_card, hlimit⟩

/-- A replacement for `TreePlumbingRealization` that tracks the exact corner
tree of the same common family used for the rest of the plumbing clauses. -/
def TrackedTreePlumbingRealization (atlas : ∀ q b n m, Set (SewingPatch O q b n m)) : Prop :=
  ∀ (T : DomainTree O) (hT : T.Valid),
    ∃ (b n : ℕ) (C : ∀ v, SewingPatch O T.edges b n (T.arity v))
      (p₀ : SewingParameters T.edges b)
      (φ : Fin (T.edges + 1) → SewingParameters T.edges b → Floer.DiscAutomorphism),
      SewingNodal p₀ ∧ n = (∑ v, T.arity v) - T.edges ∧
      (∀ v, C v ∈ atlas T.edges b n (T.arity v) ∧
        (C v).componentDomain p₀ = T.domain v ∧ (C v).componentLabels = T.labels v) ∧
      (∀ v w p, (C v).parentDomain p = (C w).parentDomain p ∧
        (C v).parentLabels = (C w).parentLabels) ∧
      (∀ v p, SewingPositive p → EqOn ((C v).embed p) (φ v p).toFun
        {z | (p, z) ∈ (C v).region}) ∧
      (∀ seq, (∀ k, SewingPositive (seq k)) → Tendsto seq atTop (𝓝 p₀) →
        TreeConformalLimit (C 0).parentLabels (fun k ↦ (C 0).parentDomain (seq k))
          T (fun v k ↦ φ v (seq k))) ∧
      (∀ ds, (∀ k, ds k ∈ NormalizedDomain n) →
        (∃ r, TreeConformalLimit (C 0).parentLabels ds T r) →
        ∃ seq, (∀ᶠ k in atTop, SewingPositive (seq k) ∧
          (C 0).parentDomain (seq k) = ds k) ∧ Tendsto seq atTop (𝓝 p₀)) ∧
      ∀ p : SewingParameters T.edges b, (∀ e, 0 ≤ p.1 e) →
        TrackedCornerLimit T hT (C 0).parentLabels (C 0).parentDomain p

theorem TrackedTreePlumbingRealization.toTreePlumbingRealization
    {atlas : ∀ q b n m, Set (SewingPatch O q b n m)} (h : TrackedTreePlumbingRealization atlas) :
    TreePlumbingRealization atlas := by
  intro T hT
  obtain ⟨b, n, C, p₀, φ, h₀, hn, hC, hfamily, hembed, hlimit, hrecover, hcorner⟩ := h T hT
  exact ⟨b, n, C, p₀, φ, h₀, hn, hC, hfamily, hembed, hlimit, hrecover,
    fun p hp ↦ (hcorner p hp).toCounted⟩

end JainFirst.NativeInterface.V2

