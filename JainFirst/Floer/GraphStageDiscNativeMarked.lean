module

public import JainFirst.Floer.GraphStageDiscNativeMarkedGeometry
import all JainFirst.Floer.GraphStageDiscNativeMarkedGeometry
import all JainFirst.Floer.GraphStageDiscEvaluation
import all JainFirst.Floer.GraphStageDiscProjection
import all JainFirst.Floer.GraphStageDiscRegroup
import all JainFirst.Floer.GraphStageDiscClass
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all TauCeti.Topology.Category.TopPair
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The original stage quotient and its single moving edge

The full original marked conformal quotient is the original one-edge
hemisphere quotient times the actual constant edge supports.  The
inverse is realized by literal insertion of every supplied active
representative, preserving its mark, physical map, and integral class.
-/

public noncomputable section

open CategoryTheory Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Pairwise.GraphCoefficients
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The selected full integral hemisphere class on the original moving
one-edge pair. -/
abbrev graphStageNativeActiveClass (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s) :=
  graphStageDiscClass (graphStageSingleEdge s e) ()
    (by simp [graphStageSingleEdge, he]) b k (graphStageNativeEdgePoint s e p₀)

/-- Actual one-edge conformal orbits are parametrized by their literal
boundary evaluation in the original two-sphere edge support. -/
def graphStageNativeActiveEvaluation (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s) :
    DiscModuli (potentialProductStructure (Dart Unit)) 1
      (graphStageNativeActiveClass s e he b k p₀) ≃ₜ graphStageNativeEdgeSupport s e :=
  (graphStageClassEvaluationHomeomorph (graphStageSingleEdge s e) ()
    (by simp [graphStageSingleEdge, he]) b k (graphStageNativeEdgePoint s e p₀)).trans
      (graphStageNativeSingleEdgeBoundaryHomeomorph s e)

omit [Fintype E] in
theorem graphStageNativeActiveEvaluation_apply (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s)
    (q : DiscModuli (potentialProductStructure (Dart Unit)) 1
      (graphStageNativeActiveClass s e he b k p₀)) :
    graphStageNativeActiveEvaluation s e he b k p₀ q =
      graphStageNativeSingleEdgeBoundaryHomeomorph s e (DiscModuli.eval 0 q) := by
  simp only [graphStageNativeActiveEvaluation, Homeomorph.trans_apply,
    graphStageClassEvaluationHomeomorph_apply]

/-- The original full-stage quotient splits into the same active
one-edge quotient and all the original constant edge points. -/
def graphStageNativeMarkedDecomposition (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s) :
    DiscModuli (potentialProductStructure (Dart E)) 1
      (graphStageDiscClass s e he b k p₀) ≃ₜ
      (DiscModuli (potentialProductStructure (Dart Unit)) 1
        (graphStageNativeActiveClass s e he b k p₀) ×
        ((j : {j : E // j ≠ e}) → graphStageNativeEdgeSupport s j.val)) :=
  (graphStageClassEvaluationHomeomorph s e he b k p₀).trans
    ((graphStageNativeBoundaryHomeomorph s).trans
      ((Homeomorph.piSplitAt e (fun j ↦ ↥(graphStageNativeEdgeSupport s j))).trans
        ((graphStageNativeActiveEvaluation s e he b k p₀).symm.prodCongr
          (Homeomorph.refl _))))

/-- Reconstruct the actual full boundary point from the same moving
orbit and the actual inactive edge points. -/
def graphStageNativeMarkedPoint (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s)
    (q : DiscModuli (potentialProductStructure (Dart Unit)) 1
      (graphStageNativeActiveClass s e he b k p₀))
    (c : (j : {j : E // j ≠ e}) → graphStageNativeEdgeSupport s j.val) : edgeStage s :=
  (graphStageNativeBoundaryHomeomorph s).symm
    ((Homeomorph.piSplitAt e (fun j ↦ ↥(graphStageNativeEdgeSupport s j))).symm
      (graphStageNativeActiveEvaluation s e he b k p₀ q, c))

omit [Fintype E] in
theorem graphStageNativeMarkedPoint_split (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s)
    (q : DiscModuli (potentialProductStructure (Dart Unit)) 1
      (graphStageNativeActiveClass s e he b k p₀))
    (c : (j : {j : E // j ≠ e}) → graphStageNativeEdgeSupport s j.val) :
    Homeomorph.piSplitAt e (fun j ↦ ↥(graphStageNativeEdgeSupport s j))
      (graphStageNativeBoundaryHomeomorph s (graphStageNativeMarkedPoint s e he b k p₀ q c)) =
      (graphStageNativeActiveEvaluation s e he b k p₀ q, c) := by
  rw [graphStageNativeMarkedPoint, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

omit [Fintype E] in
theorem graphStageNativeMarkedPoint_active (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s)
    (q : DiscModuli (potentialProductStructure (Dart Unit)) 1
      (graphStageNativeActiveClass s e he b k p₀))
    (c : (j : {j : E // j ≠ e}) → graphStageNativeEdgeSupport s j.val) :
    graphStageNativeBoundaryHomeomorph s (graphStageNativeMarkedPoint s e he b k p₀ q c) e =
      graphStageNativeActiveEvaluation s e he b k p₀ q :=
  congrArg Prod.fst (graphStageNativeMarkedPoint_split s e he b k p₀ q c)

omit [Fintype E] in
theorem graphStageNativeMarkedPoint_inactive (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s)
    (q : DiscModuli (potentialProductStructure (Dart Unit)) 1
      (graphStageNativeActiveClass s e he b k p₀))
    (c : (j : {j : E // j ≠ e}) → graphStageNativeEdgeSupport s j.val)
    (j : {j : E // j ≠ e}) :
    graphStageNativeBoundaryHomeomorph s
      (graphStageNativeMarkedPoint s e he b k p₀ q c) j.val = c j :=
  congrArg (fun x ↦ x.2 j) (graphStageNativeMarkedPoint_split s e he b k p₀ q c)

/-- Inserting the supplied active marked representative keeps its
source mark and its full original hemisphere class. -/
def graphStageNativeMarkedProduct (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s)
    (u : MarkedDisc (potentialProductStructure (Dart Unit)) 1
      (graphStageNativeActiveClass s e he b k p₀))
    (c : (j : {j : E // j ≠ e}) → graphStageNativeEdgeSupport s j.val) :
    MarkedDisc (potentialProductStructure (Dart E)) 1
      (graphStageDiscClass s e he b k p₀) := by
  let p := graphStageNativeMarkedPoint s e he b k p₀ (Quotient.mk _ u) c
  exact {
    map := graphStageNativeEdgeHolomorphicDisc s e p u.map
    class_eq := graphStageNativeEdgeDisc_class s e he b k p₀ p u.map.val u.class_eq
    mark := u.mark }

private theorem stageMarkedProduct_mark (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s)
    (u : MarkedDisc (potentialProductStructure (Dart Unit)) 1
      (graphStageNativeActiveClass s e he b k p₀))
    (c : (j : {j : E // j ≠ e}) → graphStageNativeEdgeSupport s j.val) :
    (graphStageNativeMarkedProduct s e he b k p₀ u c).mark = u.mark := rfl

@[simp] theorem graphStageNativeMarkedProduct_mark (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s)
    (u : MarkedDisc (potentialProductStructure (Dart Unit)) 1
      (graphStageNativeActiveClass s e he b k p₀))
    (c : (j : {j : E // j ≠ e}) → graphStageNativeEdgeSupport s j.val) :
    (graphStageNativeMarkedProduct s e he b k p₀ u c).mark = u.mark :=
  stageMarkedProduct_mark s e he b k p₀ u c

/-- The whole physical inserted disc, regrouped into original graph
edges, is the literal update by the supplied active representative. -/
theorem graphStageNativeMarkedProduct_grouped (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s)
    (u : MarkedDisc (potentialProductStructure (Dart Unit)) 1
      (graphStageNativeActiveClass s e he b k p₀))
    (c : (j : {j : E // j ≠ e}) → graphStageNativeEdgeSupport s j.val) (z : ℂ) :
    graphStageRegroupDiffeomorph (E := E)
      ((graphStageNativeMarkedProduct s e he b k p₀ u c).map.val z) =
      Function.update
        (fun j ↦ (graphStageNativeBoundaryHomeomorph s
          (graphStageNativeMarkedPoint s e he b k p₀ (Quotient.mk _ u) c) j).val)
        e (u.map.val z ((),false), u.map.val z ((),true)) := by
  funext j
  change (if j = e then u.map.val z ((),false) else
      (graphStageNativeMarkedPoint s e he b k p₀ (Quotient.mk _ u) c).val (j,false),
    if j = e then u.map.val z ((),true) else
      (graphStageNativeMarkedPoint s e he b k p₀ (Quotient.mk _ u) c).val (j,true)) = _
  by_cases hj : j = e
  · subst j
    rw [Function.update_self]
    simp only [ite_true]
  · rw [Function.update_of_ne hj, graphStageNativeBoundaryHomeomorph_val]
    simp only [hj, ite_false]

/-- The exact original boundary evaluation of the same inserted
representative, with no change of source mark. -/
theorem graphStageNativeMarkedProduct_eval (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s)
    (u : MarkedDisc (potentialProductStructure (Dart Unit)) 1
      (graphStageNativeActiveClass s e he b k p₀))
    (c : (j : {j : E // j ≠ e}) → graphStageNativeEdgeSupport s j.val) :
    DiscModuli.eval 0 (Quotient.mk _ (graphStageNativeMarkedProduct s e he b k p₀ u c)) =
      graphStageNativeMarkedPoint s e he b k p₀ (Quotient.mk _ u) c := by
  apply Subtype.ext
  apply (graphStageRegroupDiffeomorph (E := E)).injective
  change graphStageRegroupDiffeomorph (E := E)
      ((graphStageNativeMarkedProduct s e he b k p₀ u c).map.val
        ((graphStageNativeMarkedProduct s e he b k p₀ u c).mark 0)) =
    graphStageRegroupDiffeomorph (E := E)
      (graphStageNativeMarkedPoint s e he b k p₀ (Quotient.mk _ u) c).val
  rw [graphStageNativeMarkedProduct_mark, graphStageNativeMarkedProduct_grouped]
  have hp := congrArg Subtype.val
    (graphStageNativeMarkedPoint_active s e he b k p₀ (Quotient.mk _ u) c)
  rw [graphStageNativeActiveEvaluation_apply,
    graphStageNativeSingleEdgeBoundaryHomeomorph_val] at hp
  change (graphStageNativeBoundaryHomeomorph s
    (graphStageNativeMarkedPoint s e he b k p₀ (Quotient.mk _ u) c) e).val =
      (u.map.val (u.mark 0) ((),false), u.map.val (u.mark 0) ((),true)) at hp
  rw [← hp, Function.update_eq_self]
  funext j
  exact graphStageNativeBoundaryHomeomorph_val s _ j

/-- The quotient decomposition of a literal inserted representative
returns its original active conformal orbit and original inactive points. -/
theorem graphStageNativeMarkedDecomposition_product (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s)
    (u : MarkedDisc (potentialProductStructure (Dart Unit)) 1
      (graphStageNativeActiveClass s e he b k p₀))
    (c : (j : {j : E // j ≠ e}) → graphStageNativeEdgeSupport s j.val) :
    graphStageNativeMarkedDecomposition s e he b k p₀
      (Quotient.mk _ (graphStageNativeMarkedProduct s e he b k p₀ u c)) =
      (Quotient.mk _ u, c) := by
  change ((graphStageNativeActiveEvaluation s e he b k p₀).symm.prodCongr
    (Homeomorph.refl _))
    ((Homeomorph.piSplitAt e (fun j ↦ ↥(graphStageNativeEdgeSupport s j)))
      (graphStageNativeBoundaryHomeomorph s
        (DiscModuli.eval 0 (Quotient.mk _
          (graphStageNativeMarkedProduct s e he b k p₀ u c))))) = _
  rw [graphStageNativeMarkedProduct_eval, graphStageNativeMarkedPoint_split]
  exact Prod.ext ((graphStageNativeActiveEvaluation s e he b k p₀).symm_apply_apply
    (Quotient.mk _ u)) rfl

/-- The inverse native quotient homeomorphism is represented by the
same supplied active disc and its source mark. -/
theorem graphStageNativeMarkedDecomposition_symm_rep (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s)
    (u : MarkedDisc (potentialProductStructure (Dart Unit)) 1
      (graphStageNativeActiveClass s e he b k p₀))
    (c : (j : {j : E // j ≠ e}) → graphStageNativeEdgeSupport s j.val) :
    (graphStageNativeMarkedDecomposition s e he b k p₀).symm (Quotient.mk _ u, c) =
      Quotient.mk _ (graphStageNativeMarkedProduct s e he b k p₀ u c) := by
  apply (graphStageNativeMarkedDecomposition s e he b k p₀).injective
  rw [Homeomorph.apply_symm_apply, graphStageNativeMarkedDecomposition_product]

end JainFirst.NativeInterface.V2
