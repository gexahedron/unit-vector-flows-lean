module

public import JainFirst.Pairwise.LaurentStageCounts
public import JainFirst.Pairwise.GraphEndpoint

/-!
# The graph endpoint for complete discrete Laurent counts

The graph induction requires the actual finite chord sets and complete count
matrices, their square-zero identities, a nonzero base complex, and the proper
two-ended comparisons. Total finiteness of the isolated-strip carrier is not
an input. Constructing these geometric fields remains a separate obligation.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Classical

namespace JainFirst.Pairwise

open Floer TwoBlockAcyclicity

variable {V E : Type} [Fintype E] (G : Graph V E)
variable {𝕜 : Type} [Field 𝕜]

/-- The same six geometric inputs, now with the complete Laurent-series counts. -/
structure LaurentCountWitness (f : E → 𝕜ˣ) where
  stage : ∀ s : Finset E, LaurentStageCounts G s
  square : ∀ s, ((stage s).differential f).comp ((stage s).differential f) = 0
  baseNonempty : Nonempty (stage ∅).Gen
  baseZero : (stage ∅).matrix f = 0
  replaceEdge : ∀ s (e : E), e ∉ s →
    EdgeComparison ((stage (insert e s)).differential f) ((stage s).differential f)
  finalHamiltonian : ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty →
    ∀ t x, (stage Finset.univ).datum.hamiltonian (t, x) = 0

namespace LaurentCountWitness

variable {G} {f : E → 𝕜ˣ} (W : LaurentCountWitness G f)

/-- The completed base complex remains nonacyclic. -/
theorem base_nonacyclic : ¬ Acyclic ((W.stage ∅).differential f) := by
  have hd : (W.stage ∅).differential f = 0 := by
    simp [LaurentStageCounts.differential, W.baseZero]
  intro h
  obtain ⟨z, hz⟩ := h (fun _ ↦ 1) (by simp [hd])
  obtain ⟨x⟩ := W.baseNonempty
  have := congrFun hz x
  simp [hd] at this

/-- The ordinary two-block algebra transports nonacyclicity over the Laurent field. -/
theorem stage_nonacyclic (s : Finset E) : ¬ Acyclic ((W.stage s).differential f) := by
  induction s using Finset.induction_on with
  | empty => exact W.base_nonacyclic
  | insert e s he ih =>
    exact fun h ↦ ih ((W.replaceEdge s e he).torus_acyclic (W.square _) (W.square _) h)

include W in
/-- Completed counts still force a genuine geometric intersection. -/
theorem intersection : (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  by_contra hn
  have empty : IsEmpty (W.stage Finset.univ).Gen := ⟨fun x ↦ hn (by
    rw [← edgeStage_univ]
    exact (nonempty_chord_iff_of_zero_hamiltonian (W.finalHamiltonian hn)).mp ⟨x⟩)⟩
  let := empty
  exact W.stage_nonacyclic Finset.univ (fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩)

end LaurentCountWitness

/-- The remaining geometric construction for the complete discrete-energy route. -/
def LaurentCountWitnessConstruction : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [Nonempty E] (G : Graph V E),
    G.Loopless → G.Cubic → ∀ hb : G.Bridgeless,
    Nonempty (LaurentCountWitness G (graphCirculation G hb))

/-- The Laurent count construction suffices for Jain's first conjecture,
including the existing multigraph reductions. -/
theorem jainFirstConjecture_of_laurentCountWitnesses (h : LaurentCountWitnessConstruction) :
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
