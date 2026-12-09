module

public import JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.V5.TreedDisks
import all JainFirst.Floer.V5.GeometricPremises

/-!
# Coherence at flow breaking and edge collapse

Internal outgoing edges are parametrized from their parent towards their child.
Their initial perturbation must therefore be the parent's input-port perturbation.
Their distant end is pure gradient by `MorseFlows`. Root half-edges are pure on the
negative half-line. Local input-port restriction then identifies the new leaf after
breaking with the original long edge. Collapse removes an interval of length tending
to zero with smooth bounded vector field; surviving local port data are unchanged.

This is an open predicate on the SAME flow family as the native equations. It does not
assert the existence of coherent regular fields or of a flow compactification.
-/

public noncomputable section

open TauCeti

namespace JainFirst.Floer.V5_1

open V5

/-- Root, internal-edge and local-port restriction equations needed for coherent flows.
`HEq` only transports the identical support tangent spaces across label equalities. -/
def FlowCoherence {V E : Type} [Fintype V] [Fintype E]
    (F : FlowData (V := V) (E := E)) : Prop :=
  (∀ X Y : Option V2.Label, V2.decoration X = V2.decoration Y →
    HEq (F.pure X) (F.pure Y)) ∧
  (∀ n X (S : TreedShape n) v s, s ≤ 0 →
    F.vector n X S ⟨v, 0⟩ s = F.pure (S.left X ⟨v, 0⟩)) ∧
  (∀ n X (S : TreedShape n) v w i, S.Valid → S.parent v = some ⟨w, i⟩ →
    ∀ s, 0 ≤ s → HEq (F.vector n X S ⟨v, 0⟩ s)
      (F.vector n X S ⟨w, i.succ⟩ s)) ∧
  ∀ n m X Y (S : TreedShape n) (T : TreedShape m) (p : S.Port) (q : T.Port),
    p.2 ≠ 0 → q.2 ≠ 0 → S.arity p.1 = T.arity q.1 → p.2.val = q.2.val →
    (∀ (i : Fin (S.arity p.1 + 1)) (j : Fin (T.arity q.1 + 1)), i.val = j.val →
      X (S.position p.1 i) = Y (T.position q.1 j)) →
    ∀ s, HEq (F.vector n X S p s) (F.vector m Y T q s)

end JainFirst.Floer.V5_1
