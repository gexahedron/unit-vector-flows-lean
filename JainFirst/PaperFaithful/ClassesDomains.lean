module

public import JainFirst.PaperFaithful.Domains
import all JainFirst.PaperFaithful.Domains
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# The inhabited input domain of the three assertion classes

DS08 (adaptation, discharged). This record contains only a graph, coefficients, prescribed
lifts and their elementary admissibility conditions. It contains no analytic theorem.
The theta graph supplies an unconditional element. Existence of counted map data remains
a separate, nonvacuous construction assertion on every element of this domain.
-/

public noncomputable section

open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful

/-- DS08, adaptation, discharged: one instance of the exact weighted graph problem used
by `ResidualCountConstruction`, including arbitrary prescribed lifts of the same class. -/
structure ClassesInput where
  /-- The finite vertex type. -/
  Vertex : Type
  /-- The finite edge type. -/
  Edge : Type
  /-- The chosen enumeration of vertices. -/
  vertexFintype : Fintype Vertex
  /-- The chosen enumeration of edges. -/
  edgeFintype : Fintype Edge
  /-- The edge set in this reduction is nonempty. -/
  edgeNonempty : Nonempty Edge
  /-- The actual finite multigraph. -/
  graph : Graph Vertex Edge
  /-- The graph has no loops. -/
  loopless : graph.Loopless
  /-- Every vertex has three incident darts. -/
  cubic : graph.Cubic
  /-- The original nonzero dart weights. -/
  weight : Dart Edge → Kˣ
  /-- The two dart weights of each edge agree. -/
  edgeWeights : ∀ e, weight (e, false) = weight (e, true)
  /-- The original compatible-weight equation at every vertex. -/
  vertexWeights : letI := edgeFintype
    ∀ v, letI := Fintype.ofFinite (graph.Incident v)
    ∑ d : graph.Incident v, (↑(weight d.val) : K)⁻¹ = 0
  /-- The prescribed vertex lift of the common twisting class. -/
  vertexLift : letI := edgeFintype
    Lift graph.vertexBranePair (twistingClass weight)
  /-- The prescribed edge lift of that same twisting class. -/
  edgeLift : letI := edgeFintype
    Lift (Graph.edgeBranePair Edge) (twistingClass weight)

attribute [instance] ClassesInput.vertexFintype ClassesInput.edgeFintype
  ClassesInput.edgeNonempty

/-- DS08, adaptation, discharged: the class input type is inhabited independently of any
Floer, CO/OC, pearl, regularity, compactness or comparison hypothesis. -/
theorem classesInput_nonempty : Nonempty ClassesInput := by
  obtain ⟨q, he, hv, ⟨βV⟩, ⟨βE⟩⟩ := exists_compatible_theta_lifts
  exact ⟨{
    Vertex := Bool
    Edge := Fin 3
    vertexFintype := inferInstance
    edgeFintype := inferInstance
    edgeNonempty := inferInstance
    graph := thetaGraph
    loopless := thetaGraph_loopless
    cubic := thetaGraph_cubic
    weight := q
    edgeWeights := he
    vertexWeights := hv
    vertexLift := βV
    edgeLift := βE }⟩

/-- DS08, adaptation, discharged: universal assertions over class inputs have an actual
instance. This is the nonvacuity test used before applying assertions to constructed maps. -/
theorem exists_classesInput (P : ClassesInput → Prop) (h : ∀ i, P i) : ∃ i, P i := by
  obtain ⟨i⟩ := classesInput_nonempty
  exact ⟨i, h i⟩

end JainFirst.PaperFaithful
