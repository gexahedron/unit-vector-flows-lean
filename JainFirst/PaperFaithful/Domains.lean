module

public import JainFirst.Floer.V4.GraphCountConstruction
public import JainFirst.FiniteFieldFlow
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# A nonempty domain for the paper-faithful obligations

The two-vertex, three-edge multigraph is loopless, cubic and bridgeless. The integrated
finite-field and relative-background constructions provide compatible nonzero weights
and both lifts on this particular graph. Thus universal graph/weight/lift obligations
in the conditional reduction cannot be true merely because their input domain is empty.
No Floer datum, regularity theorem or curve count is constructed by this argument.
-/

public noncomputable section

open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful

/-- Two vertices joined by three labelled edges, with the same orientation. -/
def thetaGraph : Graph Bool (Fin 3) := ⟨fun _ ↦ false, fun _ ↦ true⟩

/-- The theta multigraph has no loops. -/
theorem thetaGraph_loopless : thetaGraph.Loopless := by
  intro e
  exact Bool.false_ne_true

private def thetaIncidence (v : Bool) : Fin 3 ≃ thetaGraph.Incident v where
  toFun e := ⟨(e, v), by cases v <;> rfl⟩
  invFun d := d.val.1
  left_inv _ := rfl
  right_inv d := by
    apply Subtype.ext
    change (d.val.1, v) = d.val
    have h : d.val.2 = v := by
      have hv := d.property
      change (if d.val.2 then true else false) = v at hv
      cases hb : d.val.2 <;> simpa only [hb, Bool.false_eq_true, ↓reduceIte] using hv
    exact Prod.ext rfl h.symm

/-- Each vertex of the theta multigraph has exactly three incident darts. -/
theorem thetaGraph_cubic : thetaGraph.Cubic := by
  intro v
  exact (Nat.card_congr (thetaIncidence v).symm).trans (Nat.card_fin 3)

/-- Every cut crossing one theta edge also crosses a different theta edge. -/
theorem thetaGraph_bridgeless : thetaGraph.Bridgeless := by
  intro cut e hcut
  by_cases he : e = 0
  · exact ⟨1, by simp [he], hcut⟩
  · exact ⟨0, Ne.symm he, hcut⟩

/-- A concrete inhabited graph/weight/lift domain, without any analytic assumption. -/
theorem exists_compatible_theta_lifts :
    ∃ q : Dart (Fin 3) → Kˣ,
      (∀ e, q (e, false) = q (e, true)) ∧
      (∀ v : Bool, letI := Fintype.ofFinite (thetaGraph.Incident v)
        ∑ d : thetaGraph.Incident v, (↑(q d.val) : K)⁻¹ = 0) ∧
      Nonempty (Lift thetaGraph.vertexBranePair (twistingClass q)) ∧
      Nonempty (Lift (Graph.edgeBranePair (Fin 3)) (twistingClass q)) := by
  obtain ⟨q, he, hv⟩ := thetaGraph.exists_compatible_sphereWeights thetaGraph_bridgeless
  have hv' : ∀ v : Bool, letI := Fintype.ofFinite (thetaGraph.Incident v)
      ∑ d : thetaGraph.Incident v, (↑(q d.val) : K)⁻¹ = 0 :=
    fun v ↦ @hv v (Fintype.ofFinite (thetaGraph.Incident v))
  obtain ⟨hV, hE, _⟩ := exists_graph_lifts thetaGraph thetaGraph_cubic q he hv'
  exact ⟨q, he, hv', hV, hE⟩

end JainFirst.PaperFaithful
