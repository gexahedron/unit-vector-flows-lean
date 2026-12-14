module

public import JainFirst.Unconditional.SelectedGraphIntersection.Select
public import JainFirst.Unconditional.RetainedPairSquare.Paper
public import JainFirst.SphereIntersection

/-! The vertex and edge constraints intersect for every finite loopless bridgeless cubic graph. -/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.SelectedGraphIntersection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem graph_intersection {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (_hl : G.Loopless) (hc : G.Cubic) (hb : G.Bridgeless) :
    (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  classical
  cases isEmpty_or_nonempty E with
  | inl he =>
    let _ := he
    exact G.sphereIntersection_iff.mpr
      ⟨isEmptyElim, fun e ↦ isEmptyElim e, fun _ ↦ by simp [Graph.divergence]⟩
  | inr he =>
    obtain ⟨e⟩ := he
    let φ (v : V) : Fin 3 ≃ G.Incident v := by
      let _ := Fintype.ofFinite (G.Incident v)
      exact (Fintype.equivFinOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hc v)).symm
    exact with_selection G φ e hb RetainedPairSquare.select_six_terms

end JainFirst.Unconditional.SelectedGraphIntersection
