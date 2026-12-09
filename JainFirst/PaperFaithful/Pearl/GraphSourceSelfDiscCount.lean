module

public import JainFirst.PaperFaithful.Pearl.GraphSourceSelfChordCaps
public import JainFirst.Floer.SplitProductCounts

/-! Closed classes on the original source pullback carry the prescribed
relative-brane character in finite capped counts. -/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl

open SplitProduct

set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype E] (G : Graph V E) (a : V2.Label)
  (q : Dart E → Kˣ) (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))

local notation "S" => (V2.decoratedLabels G ∘ (some : V2.Label → Option V2.Label))
local notation "χ" => V4.pinnedSourceWeight G q βV βE (criticalLift G q)

/-- The closed part of the capped strip sum uses the original brane lift,
with its full integral relative classes. -/
theorem graphSourceSelfDisc_weightedCount {T : Type*} [Finite T]
    (c : T → DiscClass (S a)) :
    weightedCount c (fun B ↦ characterValue χ
      (PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere)) S a B)) =
    weightedCount (fun u ↦ transportDiscClass (congrFun (V4.decoratedLabels_some G) a) (c u))
      (characterValue ((V2.sourceLifts G q βV βE (criticalLift G q) a).evaluate.toAddMonoidHom)) := by
  unfold weightedCount
  apply Finset.sum_congr rfl
  intro u _
  exact congrArg (fun v : Additive Kˣ ↦ (v.toMul : K))
    (graphSourceSelfDisc_character G a q βV βE (c u))

end JainFirst.PaperFaithful.Pearl
