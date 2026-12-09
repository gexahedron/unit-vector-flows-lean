module

public import JainFirst.Floer.GraphWeights

/-! # The three incident dart weights at each cubic vertex -/

public noncomputable section

open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- Fix an incident-dart order using the actual cubicity equation. -/
def incidentEnumeration (hc : G.Cubic) (v : V) : Fin 3 ≃ G.Incident v :=
  (finCongr (hc v).symm).trans (Finite.equivFin (G.Incident v)).symm

/-- The local vertex weights are literally the original dart weights in this order. -/
abbrev vertexWeights (hc : G.Cubic) (q : Dart E → Kˣ)
    (v : Fin (Fintype.card V)) (i : Fin 3) : Kˣ :=
  q (incidentEnumeration G hc ((Fintype.equivFin V).symm v) i).val

/-- Graph-compatible inverse weights imply every required local inverse-weight equation. -/
theorem vertexWeights_inverse_sum (hc : G.Cubic) (q : Dart E → Kˣ)
    (hq : ∀ v : V, letI := Fintype.ofFinite (G.Incident v)
      ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0) (v : Fin (Fintype.card V)) :
    ∑ i, ((vertexWeights G hc q v i : K)⁻¹) = 0 := by
  let w := (Fintype.equivFin V).symm v
  let := Fintype.ofFinite (G.Incident w)
  exact (Fintype.sum_equiv (incidentEnumeration G hc w) _ _ (fun _ ↦ rfl)).trans (hq w)

end JainFirst.PaperFaithful
