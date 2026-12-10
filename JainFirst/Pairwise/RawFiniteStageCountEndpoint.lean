module

public import JainFirst.Pairwise.FiniteStageCountEndpoint
public import JainFirst.Pairwise.RawStripExactness

/-!
# The graph endpoint without ordinary-stage square-zero hypotheses

Keep the original `StageCounts`, its full native chord and isolated-strip
carriers, its integral exponents and its actual weighted matrix. The graph
intersection argument requires five pieces of data: those counts, a nonempty
base carrier, zero base matrix, the existing `EdgeComparison` at each edge,
and the original terminal Hamiltonian convention. The all-stage `square`
field of `FiniteCountWitness` is unnecessary for this implication.

The local four-generator square-zero identity used to prove `baseZero`
remains a separate analytic obligation. No finite count, cross-block
identity, continuation operator or homotopy is constructed here.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Classical

namespace JainFirst.Pairwise

open Floer TwoBlockAcyclicity

variable {V E : Type} [Fintype E] {G : Graph V E}
variable {𝕜 : Type} [Field 𝕜]

/-- The original geometric finite-count input with only the unused
all-stage square-zero field removed. No native object is replaced. -/
structure RawFiniteCountWitness (G : Graph V E) (f : E → 𝕜ˣ) where
  stage : ∀ s : Finset E, StageCounts G s
  baseNonempty : Nonempty (stage ∅).Gen
  baseZero : (stage ∅).matrixOver f = 0
  replaceEdge : ∀ s (e : E), e ∉ s →
    EdgeComparison ((stage (insert e s)).differentialOver f)
      ((stage s).differentialOver f)
  finalHamiltonian : ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty →
    ∀ t x, (stage Finset.univ).datum.hamiltonian (t, x) = 0

namespace RawFiniteCountWitness

variable {f : E → 𝕜ˣ} (W : RawFiniteCountWitness G f)

/-- A zero count on the original nonempty base carrier fails the primitive
property, independently of any later stage square-zero theorem. -/
theorem base_nonacyclic : ¬ Acyclic ((W.stage ∅).differentialOver f) := by
  have hd : (W.stage ∅).differentialOver f = 0 := by
    simp [StageCounts.differentialOver, W.baseZero]
  intro h
  obtain ⟨z, hz⟩ := h (fun _ ↦ 1) (by simp [hd])
  obtain ⟨x⟩ := W.baseNonempty
  have := congrFun hz x
  simp [hd] at this

/-- The same original edge comparisons propagate the failure of the
primitive property through the actual selected stage matrices. -/
theorem stage_nonacyclic (s : Finset E) :
    ¬ Acyclic ((W.stage s).differentialOver f) := by
  induction s using Finset.induction_on with
  | empty => exact W.base_nonacyclic
  | insert e s he ih =>
    exact fun h ↦ ih ((W.replaceEdge s e he).torus_acyclic_of_cross h)

include W in
/-- The unchanged terminal chord convention turns the reduced finite-count
input into the geometric graph intersection. -/
theorem intersection : (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  by_contra hn
  have empty : IsEmpty (W.stage Finset.univ).Gen := ⟨fun x ↦ hn (by
    rw [← edgeStage_univ]
    exact (nonempty_chord_iff_of_zero_hamiltonian (W.finalHamiltonian hn)).mp ⟨x⟩)⟩
  let := empty
  exact W.stage_nonacyclic Finset.univ (fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩)

/-- Supplying the omitted square-zero statements recovers exactly the old
interface, with all selected stage objects and comparison maps retained. -/
def withSquare
    (hs : ∀ s,
      ((W.stage s).differentialOver f).comp ((W.stage s).differentialOver f) = 0) :
    FiniteCountWitness G f where
  stage := W.stage
  square := hs
  baseNonempty := W.baseNonempty
  baseZero := W.baseZero
  replaceEdge := W.replaceEdge
  finalHamiltonian := W.finalHamiltonian

end RawFiniteCountWitness

/-- Every previous finite-count witness gives the reduced witness by
forgetting only its square-zero field. -/
def FiniteCountWitness.toRawFiniteCountWitness {f : E → 𝕜ˣ}
    (W : FiniteCountWitness G f) : RawFiniteCountWitness G f where
  stage := W.stage
  baseNonempty := W.baseNonempty
  baseZero := W.baseZero
  replaceEdge := W.replaceEdge
  finalHamiltonian := W.finalHamiltonian

end JainFirst.Pairwise
