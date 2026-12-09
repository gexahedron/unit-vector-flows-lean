module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumTopology
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseClosure

/-!
# A compact interval completion of the actual unary interior

The dense open subspace is the geometric quotient with its native
map, marks, and compact-open rays. The two phase sectors give two
intervals and four manifold boundary points.
-/

public noncomputable section

open Function Set Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary

local instance : Fact ((0 : ℝ) < Real.pi) := ⟨Real.pi_pos⟩

/-- The interior quotient embeds into the two closed physical phase sectors. -/
def embedMinimumFibre (i : Fin 3) : MinimumFibre i → ClosedPhaseArcs :=
  includePhaseArcs ∘ minimumPhaseHomeomorphArcs ∘ minimumFibreHomeomorphPhase i

theorem embedMinimumFibre_open (i : Fin 3) : IsOpenEmbedding (embedMinimumFibre i) :=
  includePhaseArcs_open.comp
    (minimumPhaseHomeomorphArcs.isOpenEmbedding.comp (minimumFibreHomeomorphPhase i).isOpenEmbedding)

theorem embedMinimumFibre_dense (i : Fin 3) : DenseRange (embedMinimumFibre i) := by
  have hRange : range (embedMinimumFibre i) = range includePhaseArcs := by
    unfold embedMinimumFibre
    rw [range_comp, range_comp, (minimumFibreHomeomorphPhase i).surjective.range_eq, image_univ,
      minimumPhaseHomeomorphArcs.surjective.range_eq, image_univ]
  intro x
  rw [hRange]
  exact includePhaseArcs_dense x

theorem closedPhaseArcs_compact : CompactSpace ClosedPhaseArcs := inferInstance

theorem closedPhaseArcs_hausdorff : T2Space ClosedPhaseArcs := inferInstance

theorem closedPhaseArcs_smooth : IsManifold (𝓡∂ 1) ∞ ClosedPhaseArcs := inferInstance

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
