module

public import JainFirst.Pairwise.GraphEndpoint

/-! The graph conclusion needs only the actual stage counts, a nonempty
base carrier with zero count matrix, and the edge comparisons. The geometric
and analytic construction of those inputs remains an explicit hypothesis.
The older graph-strip witness maps to this smaller interface. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Classical

namespace JainFirst.Pairwise

open Floer TwoBlockAcyclicity

variable {V E : Type} [Fintype E] (G : Graph V E)

/-- Inputs to the graph argument after the base count has been evaluated.
The generators and isolated-strip carriers are those of the native stage
data. No vertex coordinates, stationary-isolation assertion, or separate
comparison of inserted weights is part of this interface. -/
structure CountWitness (f : E → Kˣ) where
  stage : ∀ s : Finset E, StageCounts G s
  square : ∀ s, ((stage s).differential f).comp ((stage s).differential f) = 0
  baseNonempty : Nonempty (stage ∅).Gen
  baseZero : (stage ∅).matrix f = 0
  replaceEdge : ∀ s (e : E), e ∉ s →
    EdgeComparison ((stage (insert e s)).differential f) ((stage s).differential f)
  finalHamiltonian : ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty →
    ∀ t x, (stage Finset.univ).datum.hamiltonian (t, x) = 0

namespace CountWitness

variable {G} {f : E → Kˣ} (W : CountWitness G f)

/-- A zero differential on a nonempty actual chord carrier is not acyclic. -/
theorem base_nonacyclic : ¬ Acyclic ((W.stage ∅).differential f) := by
  have hd : (W.stage ∅).differential f = 0 := by
    simp [StageCounts.differential, W.baseZero]
  intro h
  obtain ⟨z, hz⟩ := h (fun _ ↦ 1) (by simp [hd])
  obtain ⟨x⟩ := W.baseNonempty
  have := congrFun hz x
  simp [hd] at this

/-- Each edge comparison transports nonacyclicity to the next stage. -/
theorem stage_nonacyclic (s : Finset E) : ¬ Acyclic ((W.stage s).differential f) := by
  induction s using Finset.induction_on with
  | empty => exact W.base_nonacyclic
  | insert e s he ih =>
    exact fun h ↦ ih ((W.replaceEdge s e he).torus_acyclic (W.square _) (W.square _) h)

include W in
/-- The final stage cannot have an empty geometric intersection. -/
theorem intersection : (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  by_contra hn
  have empty : IsEmpty (W.stage Finset.univ).Gen := ⟨fun x ↦ hn (by
    rw [← edgeStage_univ]
    exact (nonempty_chord_iff_of_zero_hamiltonian (W.finalHamiltonian hn)).mp ⟨x⟩)⟩
  let := empty
  exact W.stage_nonacyclic Finset.univ (fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩)

end CountWitness

variable [Fintype V]

namespace GraphStripWitness

variable {G} {φ : ∀ v, Fin 3 ≃ G.Incident v} {f : E → Kˣ} {o : VertexEndOrder}
    (W : GraphStripWitness G φ f o)

/-- Every existing strip witness supplies the reduced count witness. -/
def toCountWitness : CountWitness G f where
  stage := W.stage
  square := W.square
  baseNonempty := ⟨W.base.tuples.symm (fun _ ↦ 0)⟩
  baseZero := W.base.matrix_zero_in_order o W.identities
  replaceEdge := W.replaceEdge
  finalHamiltonian := W.finalHamiltonian

end GraphStripWitness

/-- The remaining construction supplies actual stage counts and their
comparison data for conserved weights on nonempty loopless cubic graphs. -/
def CountWitnessConstruction : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [Nonempty E] (G : Graph V E),
    G.Loopless → G.Cubic → ∀ hb : G.Bridgeless,
    Nonempty (CountWitness G (graphCirculation G hb))

/-- The existing construction hypothesis implies the reduced one. -/
theorem WitnessConstruction.toCountWitnessConstruction {o : VertexEndOrder}
    (h : WitnessConstruction o) : CountWitnessConstruction := by
  intro V E _ _ _ G hl hc hb
  obtain ⟨φ, ⟨W⟩⟩ := h G hl hc hb
  exact ⟨W.toCountWitness⟩

/-- The reduced count construction is sufficient for Jain's first conjecture. -/
theorem jainFirstConjecture_of_countWitnesses (h : CountWitnessConstruction) :
    JainFirstConjecture := by
  apply jainFirst_of_small
  intro V E _ _ G hb
  apply G.exists_unitFlow_of_cubic hb
  intro V E _ _ G hl hc hb
  cases isEmpty_or_nonempty E with
  | inl he =>
    let := he
    exact ⟨isEmptyElim, fun e ↦ isEmptyElim e, fun _ ↦ by simp [Graph.divergence]⟩
  | inr he =>
    let := he
    obtain ⟨W⟩ := h G hl hc hb
    exact G.sphereIntersection_iff.mp W.intersection

end JainFirst.Pairwise
