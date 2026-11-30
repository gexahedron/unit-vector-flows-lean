module

public import JainFirst.NativeInterface.V2.AffineCenteredCornerSpace
public import JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffineCenteredCornerSpace
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.Coherence
import Mathlib.Data.Set.Finite.Range
import Mathlib.Basic.Countable.Basic

/-! Countably many actual normalized prototype charts suffice to index
all possible finite tree shapes and component labels in a fixed parent list. -/

open Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2

open DomainTree

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

variable {O : Type} {n : ℕ}

/-- A finite chart code records the tree incidence and labels in the
finite range of the given parent list. -/
abbrev AffineCenteredChartCode (X : Fin (n+1) → O) :=
  Σ q : ℕ, Σ a : Fin (q+1) → ℕ, Σ p : Fin q → Fin (q+1),
    ((e : Fin q) → Fin (a (p e))) × ((v : Fin (q+1)) → Fin (a v+1) → range X)

instance (X : Fin (n+1) → O) : Countable (AffineCenteredChartCode X) := by
  let : Finite (range X) := Finite.to_subtype (finite_range X)
  unfold AffineCenteredChartCode
  infer_instance

/-- A reference body for each arity. On every stable arity its three
marked coordinates are in the fixed normalization. -/
def centeredPrototypeDomain (a : ℕ) : Domain a :=
  if ha : 2 ≤ a then (stableNormalizedDomain ha (equallySpacedDomain a)).val else equallySpacedDomain a

theorem centeredPrototypeDomain_normalized (a : ℕ) (ha : 2 ≤ a) :
    centeredPrototypeDomain a ∈ NormalizedDomain a := by
  unfold centeredPrototypeDomain
  rw [dite_eq_left ha]
  exact (stableNormalizedDomain ha (equallySpacedDomain a)).property

namespace DomainTree

variable (T : DomainTree O)

@[expose] def centeredPrototypeTree : DomainTree O :=
  T.withComponentDomains (fun v ↦ centeredPrototypeDomain (T.arity v))

theorem centeredPrototypeTree_valid (hT : T.Valid) : T.centeredPrototypeTree.Valid := hT

theorem centeredPrototypeTree_labels (hT : T.Valid) :
    HEq (T.centeredPrototypeTree.affineParentLabels (T.centeredPrototypeTree_valid hT)
        T.centeredPrototypeTree.bodyCount)
      (T.affineParentLabels hT T.bodyCount) := by
  let d (v : Fin (T.edges+1)) := centeredPrototypeDomain (T.arity v)
  let U := T.centeredPrototypeTree
  let hU := T.centeredPrototypeTree_valid hT
  let p := T.unitSewingParameter T.bodyCount
  let hp := T.unitSewingParameter_positive T.bodyCount
  have hb : U.bodyCount = T.bodyCount := by
    unfold bodyCount
    rfl
  change HEq (U.affineParentLabels hU U.bodyCount) _
  rw [hb]
  exact (heq_of_eq (U.affineParentLabels_eq hU p hp)).trans
    ((T.affineParentLabelsAt_withComponentDomains hT d p hp).trans
      (heq_of_eq (T.affineParentLabels_eq hT p hp).symm))

end DomainTree

namespace AffineCenteredChartCode

variable {X : Fin (n+1) → O}

@[expose] def tree : AffineCenteredChartCode X → DomainTree O
  | ⟨q,a,p,s,Y⟩ => ⟨q,a,fun v ↦ centeredPrototypeDomain (a v),fun v i ↦ (Y v i).val,p,s⟩

@[expose] def ofTree (T : DomainTree O) (hX : ∀ v i, T.labels v i ∈ range X) : AffineCenteredChartCode X :=
  ⟨T.edges,T.arity,T.parent,T.slot,fun v i ↦ ⟨T.labels v i,hX v i⟩⟩

theorem ofTree_tree (T : DomainTree O) (hX : ∀ v i, T.labels v i ∈ range X) :
    (ofTree T hX).tree = T.centeredPrototypeTree := by
  cases T
  rfl

/-- A code indexes a chart only when it has the specified ordered parent
labels and sewn arity. -/
structure Admissible (c : AffineCenteredChartCode X) : Prop where
  valid : c.tree.Valid
  arity_eq : c.tree.sewnArity = n
  labels_eq : HEq (c.tree.affineNormalizedCenteredSewingPatch valid 0).parentLabels X

def chart (c : {c : AffineCenteredChartCode X // c.Admissible}) : AffineCenteredChart X :=
  ⟨c.val.tree,c.property.valid,0,c.property.arity_eq,c.property.labels_eq⟩

/-- The prototype of a chart whose labels occur in the fixed list is
one of the countable admissible charts. -/
def ofChart (A : AffineCenteredChart X) (hX : ∀ v i, A.tree.labels v i ∈ range X) :
    {c : AffineCenteredChartCode X // c.Admissible} := by
  let c := ofTree A.tree hX
  let U := A.tree.centeredPrototypeTree
  let hU := A.tree.centeredPrototypeTree_valid A.valid
  have hAr : U.sewnArity = n :=
    (withComponentDomains_sewnArity A.tree _).trans A.arity_eq
  have hLab : HEq (U.affineNormalizedCenteredSewingPatch hU 0).parentLabels X :=
    (A.tree.centeredPrototypeTree_labels A.valid).trans A.labels_eq
  exact ⟨c,hU,hAr,hLab⟩

theorem ofChart_chart_tree (A : AffineCenteredChart X)
    (hX : ∀ v i, A.tree.labels v i ∈ range X) :
    (chart (ofChart A hX)).tree = A.tree.centeredPrototypeTree :=
  ofTree_tree A.tree hX

end AffineCenteredChartCode
end JainFirst.NativeInterface.V2
