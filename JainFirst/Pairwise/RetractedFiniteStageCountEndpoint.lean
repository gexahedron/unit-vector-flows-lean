module

public import JainFirst.Pairwise.RawGenericFiniteEndpoint
public import JainFirst.Pairwise.RetractedEdgeComparison

/-!
# The native graph endpoint with independent comparison data

The ordinary stages, full native chord and strip carriers, integer
exponents, coefficients and terminal Hamiltonian convention are unchanged.
The edge certificate retains an auxiliary triangle with concrete one-sided
retracts, so the independently selected cylindrical end operators need not
be made into a strict triangle on the ordinary stage spaces.

The generic auxiliary operators in `RetractedEdgeComparison` must be
instantiated by the selected native incoming and outgoing count matrices.
This file proves the graph implication from those data; it does not
construct their continuation maps, homotopies or geometric provenance.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Classical

namespace JainFirst.Pairwise

open Floer TwoBlockAcyclicity

variable {V E : Type} [Fintype E] {G : Graph V E}
variable {𝕜 : Type} [Field 𝕜]

/-- The original ordinary stage counts, with an explicit retracted
auxiliary triangle at each replacement and no all-stage square field. -/
structure RetractedFiniteCountWitness (G : Graph V E) (f : E → 𝕜ˣ) where
  stage : ∀ s : Finset E, StageCounts G s
  baseNonempty : Nonempty (stage ∅).Gen
  baseZero : (stage ∅).matrixOver f = 0
  replaceEdge : ∀ s (e : E), e ∉ s →
    RetractedEdgeComparison ((stage (insert e s)).differentialOver f)
      ((stage s).differentialOver f)
  finalHamiltonian : ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty →
    ∀ t x, (stage Finset.univ).datum.hamiltonian (t, x) = 0

namespace RetractedFiniteCountWitness

variable {f : E → 𝕜ˣ} (W : RetractedFiniteCountWitness G f)

/-- The unchanged nonempty base carrier and zero matrix fail the primitive
property. -/
theorem base_nonacyclic : ¬ Acyclic ((W.stage ∅).differentialOver f) := by
  have hd : (W.stage ∅).differentialOver f = 0 := by
    simp [StageCounts.differentialOver, W.baseZero]
  intro h
  obtain ⟨z, hz⟩ := h (fun _ ↦ 1) (by simp [hd])
  obtain ⟨x⟩ := W.baseNonempty
  have := congrFun hz x
  simp [hd] at this

/-- Independent comparison data propagate the same ordinary-stage
nonacyclicity without strictifying the auxiliary triangle. -/
theorem stage_nonacyclic (s : Finset E) :
    ¬ Acyclic ((W.stage s).differentialOver f) := by
  induction s using Finset.induction_on with
  | empty => exact W.base_nonacyclic
  | insert e s he ih =>
    exact fun h ↦ ih ((W.replaceEdge s e he).torus_acyclic h)

include W in
/-- The terminal full native chord carrier yields the original graph
intersection. -/
theorem intersection : (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  by_contra hn
  have empty : IsEmpty (W.stage Finset.univ).Gen := ⟨fun x ↦ hn (by
    rw [← edgeStage_univ]
    exact (nonempty_chord_iff_of_zero_hamiltonian (W.finalHamiltonian hn)).mp ⟨x⟩)⟩
  let := empty
  exact W.stage_nonacyclic Finset.univ (fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩)

end RetractedFiniteCountWitness

/-- Existing strict comparisons are retained verbatim as the identity
endpoint special case of the more flexible certificate. -/
def RawFiniteCountWitness.toRetractedFiniteCountWitness {f : E → 𝕜ˣ}
    (W : RawFiniteCountWitness G f) : RetractedFiniteCountWitness G f where
  stage := W.stage
  baseNonempty := W.baseNonempty
  baseZero := W.baseZero
  replaceEdge s e he := (W.replaceEdge s e he).toRetractedEdgeComparison
  finalHamiltonian := W.finalHamiltonian

/-- The remaining actual-count construction, allowing the selected
cylindrical triangle to retain its independent end data. -/
def RetractedGenericFiniteCountWitnessConstruction : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [Nonempty E] (G : Graph V E),
    G.Loopless → G.Cubic → ∀ hb : G.Bridgeless,
    Nonempty (RetractedFiniteCountWitness G (GenericCirculation.circulation G hb))

/-- The earlier reduced construction supplies this endpoint without
changing any selected ordinary stage data. -/
theorem RawGenericFiniteCountWitnessConstruction.toRetracted
    (h : RawGenericFiniteCountWitnessConstruction) :
    RetractedGenericFiniteCountWitnessConstruction := by
  intro V E _ _ _ G hl hc hb
  obtain ⟨W⟩ := h G hl hc hb
  exact ⟨W.toRetractedFiniteCountWitness⟩

/-- Concrete auxiliary triangles and the four counted retractions suffice
for Jain's conjecture through the unchanged geometric graph reduction. -/
theorem jainFirstConjecture_of_retractedGenericFiniteCountWitnesses
    (h : RetractedGenericFiniteCountWitnessConstruction) : JainFirstConjecture := by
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
