module

public import JainFirst.Pairwise.GraphCountEndpoint

/-!
# Finite native stage counts over an arbitrary coefficient field

`StageCounts` already retains the actual datum, its finite chord carrier,
every complete finite isolated-strip fibre, and the geometric exponents.
Only its original matrix reader was specialized to a fixed rational
function field. The readers below use the same carriers and exponents
over any field. The graph argument has the same six geometric inputs.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Classical

namespace JainFirst.Pairwise

open Floer Floer.SplitProduct TwoBlockAcyclicity

variable {V E : Type} [Fintype E] {G : Graph V E}
variable {𝕜 : Type} [Field 𝕜]

namespace StageCounts

variable {s : Finset E} (C : StageCounts G s)

/-- The complete finite native count, with coefficients in the chosen field. -/
def matrixOver (f : E → 𝕜ˣ) : Matrix C.Gen C.Gen 𝕜 := fun y x ↦
  ∑ u : IsolatedStrip x y, (stripWeight f (C.exponent u) : 𝕜)

/-- The linear map read from the same complete finite count matrix. -/
def differentialOver (f : E → 𝕜ˣ) : (C.Gen → 𝕜) →ₗ[𝕜] (C.Gen → 𝕜) :=
  (C.matrixOver f).mulVecLin

/-- At the original coefficient field the new matrix is unchanged. -/
theorem matrixOver_eq_matrix (f : E → Kˣ) : C.matrixOver f = C.matrix f := rfl

/-- At the original coefficient field the differential is unchanged. -/
theorem differentialOver_eq_differential (f : E → Kˣ) :
    C.differentialOver f = C.differential f := rfl

end StageCounts

/-- The six native count inputs over an arbitrary field. In particular,
the finite fibres are the entire original isolated-strip carriers. -/
structure FiniteCountWitness (G : Graph V E) (f : E → 𝕜ˣ) where
  stage : ∀ s : Finset E, StageCounts G s
  square : ∀ s,
    ((stage s).differentialOver f).comp ((stage s).differentialOver f) = 0
  baseNonempty : Nonempty (stage ∅).Gen
  baseZero : (stage ∅).matrixOver f = 0
  replaceEdge : ∀ s (e : E), e ∉ s →
    EdgeComparison ((stage (insert e s)).differentialOver f)
      ((stage s).differentialOver f)
  finalHamiltonian : ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty →
    ∀ t x, (stage Finset.univ).datum.hamiltonian (t, x) = 0

namespace FiniteCountWitness

variable {f : E → 𝕜ˣ} (W : FiniteCountWitness G f)

/-- The finite base count is nonacyclic on its nonempty native carrier. -/
theorem base_nonacyclic : ¬ Acyclic ((W.stage ∅).differentialOver f) := by
  have hd : (W.stage ∅).differentialOver f = 0 := by
    simp [StageCounts.differentialOver, W.baseZero]
  intro h
  obtain ⟨z, hz⟩ := h (fun _ ↦ 1) (by simp [hd])
  obtain ⟨x⟩ := W.baseNonempty
  have := congrFun hz x
  simp [hd] at this

/-- The existing two-ended comparison propagates finite-count nonacyclicity. -/
theorem stage_nonacyclic (s : Finset E) :
    ¬ Acyclic ((W.stage s).differentialOver f) := by
  induction s using Finset.induction_on with
  | empty => exact W.base_nonacyclic
  | insert e s he ih =>
    exact fun h ↦ ih ((W.replaceEdge s e he).torus_acyclic (W.square _) (W.square _) h)

include W in
/-- The final actual chord carrier forces the geometric graph intersection. -/
theorem intersection : (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  by_contra hn
  have empty : IsEmpty (W.stage Finset.univ).Gen := ⟨fun x ↦ hn (by
    rw [← edgeStage_univ]
    exact (nonempty_chord_iff_of_zero_hamiltonian (W.finalHamiltonian hn)).mp ⟨x⟩)⟩
  let := empty
  exact W.stage_nonacyclic Finset.univ (fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩)

/-- Specialization to the old field gives the original, unchanged predicate. -/
def toCountWitness {f : E → Kˣ} (W : FiniteCountWitness G f) : CountWitness G f where
  stage := W.stage
  square := W.square
  baseNonempty := W.baseNonempty
  baseZero := W.baseZero
  replaceEdge := W.replaceEdge
  finalHamiltonian := W.finalHamiltonian

end FiniteCountWitness

/-- The old witness is a special case, with every field retained verbatim. -/
def CountWitness.toFiniteCountWitness {f : E → Kˣ} (W : CountWitness G f) :
    FiniteCountWitness G f where
  stage := W.stage
  square := W.square
  baseNonempty := W.baseNonempty
  baseZero := W.baseZero
  replaceEdge := W.replaceEdge
  finalHamiltonian := W.finalHamiltonian

end JainFirst.Pairwise
