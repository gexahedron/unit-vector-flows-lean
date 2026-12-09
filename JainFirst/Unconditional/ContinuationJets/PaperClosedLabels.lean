module

public import JainFirst.Pairwise.NativeCylindricalEndsLagrangian
public import JainFirst.Pairwise.HamiltonianImageStripData
public import JainFirst.Floer.V4.Cards.Generators

/-!
# Closed supports of the original compact paper labels

These are geometric properties of the actual stage, trace-end, and
Hamiltonian-image labels. No closed-label assumption is added to the paper
application of continuation jet convergence.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationJets

open Floer Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Every original stage label is closed, including the empty stage. -/
theorem paper_stage_isClosed {E : Type} (s : Finset E) : IsClosed (edgeStage s) := by
  unfold edgeStage
  simp only [ofPred_forall]
  refine isClosed_iInter fun e ↦ ?_
  by_cases he : e ∈ s
  · simp only [he, ↓reduceIte]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  · simp only [he, ↓reduceIte, ofPred_forall]
    exact isClosed_iInter fun b ↦ isClosed_eq (by fun_prop) continuous_const

/-- The literal full compact trace-end brane is compact, hence closed.
Its original compact source includes all outgoing sphere poles. -/
theorem paper_compact_upper_isClosed {E : Type} [Fintype E] [DecidableEq E]
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (edge : E) (i : Finset E × Bool) :
    IsClosed (nativeTraceEndStageBrane hR hsmall edge i).support :=
  (nativeTraceEndStageBrane_valid hR hsmall edge i).2.2.isClosed

/-- A closed support in the compact sphere product remains closed under
the literal time-one Hamiltonian flow. -/
theorem compact_chordFinalLower_isClosed {D : Type} [Fintype D]
    (P : StripData (sphereProductForm D)) {L : Set (D → UnitSphere)}
    (hL : IsClosed L) : IsClosed (chordFinalLower P L) := by
  exact (hL.isCompact.image
    ((chordFlow_contMDiff P (sphereProductForm_isSymplectic D).isNondegenerate).comp
      ((contMDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk contMDiff_id)).continuous).isClosed

/-- In particular, the original final-frame lower vertex label is closed. -/
theorem paper_final_lower_isClosed {V E : Type} [Fintype E]
    (G : Graph V E) (P : StripData (sphereProductForm (Dart E))) :
    IsClosed (chordFinalLower P G.vertexConstraint) :=
  compact_chordFinalLower_isClosed P (isClosed_vertexConstraint G)

end JainFirst.Unconditional.ContinuationJets
