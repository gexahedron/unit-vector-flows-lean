module

public import JainFirst.PaperFaithful.CO2.CyclicBarComparison
public import JainFirst.PaperFaithful.CO.OpenClosed
import all JainFirst.PaperFaithful.CO2.CyclicBarComparison
import all JainFirst.PaperFaithful.CO2.CyclicBoundary
import all JainFirst.PaperFaithful.CO.OpenClosed
import all JainFirst.FloerCountData
import all Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Square-zero for the literal counted cyclic source

The operator here is the unchanged `CO.hochschildBoundary`, on actual chord words
and actual A-infinity operations. The marked cut comparison proves its square zero.
The direct-sum tensor identification sends the same boundary to its usual tensor
presentation. OC compactification and its boundary identity remain geometric inputs.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.PaperFaithful.CO
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) (T : O) [Fintype (D.Generators T T)]
  {k : Type} [CommRing k] [CharP k 2]
  (C : AInfinityCategory (FloerCountData.cochainQuiver (R := k) D.degree))

/-- The cyclic basis formula is exactly the unchanged operator on native chord words. -/
theorem countedBoundary_eq :
    CO.hochschildBoundary D T C = CyclicEmbedding.boundary C T Finsupp.basisSingleOne := by
  classical
  simp [CO.hochschildBoundary, CyclicEmbedding.boundary, CO.cyclicBlock,
    CyclicEmbedding.block, CO.collapseWord, CyclicEmbedding.collapse, Finsupp.basisSingleOne]

/-- The original CE08 square-zero proposition follows solely from Stasheff.
No OC count identity, cyclicity of a pairing, or native analytic theorem is assumed. -/
theorem countedHochschildSquare : CO.HochschildSquare D T C := by
  have h := CyclicEmbedding.boundary_square
    (k := k) (Γ := D.Generators T T)
    (Q := FloerCountData.cochainQuiver (R := k) D.degree)
    T Finsupp.basisSingleOne C
  change CO.hochschildBoundary D T C ∘ₗ CO.hochschildBoundary D T C = 0
  simpa only [← countedBoundary_eq D T C] using h

/-- The same cyclic operator on the ordinary direct sum of chord tensor powers. -/
def countedTensorBoundary : Module.End k (TensorChains k (D.Generators T T)) :=
  (tensorWordEquiv k (D.Generators T T)).symm.toLinearMap ∘ₗ
    CO.hochschildBoundary D T C ∘ₗ (tensorWordEquiv k (D.Generators T T)).toLinearMap

/-- The source identification is a chain map for the actual displayed cyclic operator. -/
theorem tensorWordEquiv_chain :
    (tensorWordEquiv k (D.Generators T T)).toLinearMap ∘ₗ countedTensorBoundary D T C =
      CO.hochschildBoundary D T C ∘ₗ (tensorWordEquiv k (D.Generators T T)).toLinearMap := by
  apply LinearMap.ext
  intro x
  simp [countedTensorBoundary]

/-- The tensor presentation of the actual source is a differential module. -/
theorem countedTensorBoundary_square :
    countedTensorBoundary D T C ∘ₗ countedTensorBoundary D T C = 0 := by
  apply LinearMap.ext
  intro x
  apply (tensorWordEquiv k (D.Generators T T)).injective
  have h := LinearMap.congr_fun (countedHochschildSquare D T C)
    (tensorWordEquiv k (D.Generators T T) x)
  simpa [countedTensorBoundary] using h

end JainFirst.PaperFaithful.CO2
