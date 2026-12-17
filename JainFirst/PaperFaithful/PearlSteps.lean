module

public import JainFirst.PaperFaithful.LocalSteps
public import JainFirst.Floer.LocalPearlReduction
public import JainFirst.FloerTensor
public import JainFirst.Floer.SplitCohomology
public import JainFirst.Floer.V4.GraphCountConstruction
import all JainFirst.Floer.LocalPearlReduction
import all JainFirst.LocalFloerCohomology
import all JainFirst.LocalPearlCounts
import all JainFirst.J0TriangleMarkedIsolation
import all JainFirst.Floer.V2.TriangleSweep
import all JainFirst.Floer.TriangleDiscCounts
import all JainFirst.FloerTensor
import all JainFirst.Floer.V4.GraphCountConstruction
import all JainFirst.TriangleFactorSymmetry

/-!
# The local pearl calculation and finite product argument

The triangle uses the actual product-complex one-marked evaluation counts and boundary
sweeps. Their equality and homological boundary formula are proved inputs, not additional
hypotheses here. The six remaining hypotheses concern the supplied class-refined pearl
table. Identifying that table with actual pearly moduli and constructing its counted PSS
comparison to the global chord datum are still separate obligations.

The product theorem below proves nonvanishing from local computations and explicitly
supplied comparisons of the actual source Hom complexes. It does not infer a comparison
from an equality of dimensions or from arbitrary chosen vector-space isomorphisms.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer
open scoped BigOperators LaurentPolynomial

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false

/-- The three actual product-complex evaluation counts agree. -/
theorem triangle_evaluationCounts_equal (p : triangle) (i : Fin 3) :
    triangleEvaluationCount triangleProductStructure p i =
      triangleEvaluationCount triangleProductStructure p 0 := by
  have h := j0R5_triangleEvaluationDegreesEqual_product p
  unfold TriangleEvaluationDegreesEqual at h
  exact h i

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
  {q : Fin 3 → kˣ}
  (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ))
    (trineSphereBackground q))
  (hq : ∑ i, ((q i : k)⁻¹) = 0) (counts : TrinePearlCounts)
  (hindex : TrianglePearlIndex counts) (hboundary : TrianglePearlBoundary counts)
  (p : triangle)
  (hcurv : TrianglePearlCurvature counts (triangleEvaluationCount triangleProductStructure p))
  (a : SingularCohomologyOver (ZMod 2) (TopCat.of TrineLevel) 1) (ha : a ≠ 0)
  (hfirst : TrianglePearlFirstDifferential counts a
    (V2.triangleSweepClass triangleProductStructure p))
  (hMorse : TriangleClassicalMorse β counts)
  (basis : ∀ i : Fin 4, k ≃ₗ[k] SingularCohomologyOver k (TopCat.of TrineLevel) i.val)
  (hCup : TriangleClassicalCup β counts basis)

include hq hindex hboundary p hcurv a ha hfirst hMorse basis hCup in
/-- The paper's vanishing calculation over Laurent coefficients uses the actual J0
evaluation degrees and sweeps. Equality of degrees and the sweep identity are discharged. -/
theorem triangle_pearl_operations_zero :
    (∀ z, (trinePearlLaurentCounts β counts).singleCoeff ![] z = 0) ∧
      ∀ i z, (trinePearlLaurentCounts β counts).singleCoeff ![i] z = 0 :=
  trinePearlLaurent_counts_eq_zero β hq counts hindex hboundary
    (triangleEvaluationCount triangleProductStructure p)
    (triangle_evaluationCounts_equal p) hcurv a ha
    (V2.triangleSweepClass triangleProductStructure p)
    (V2.triangleSweepClass_eq triangleProductStructure p) hfirst hMorse basis hCup

include a ha hfirst hMorse basis hCup in
/-- The same calculation gives nonzero even cohomology after the nonflat specialization
`T = 1`. This uses vanishing of the chain differential, rather than base-changing homology. -/
theorem triangle_pearl_even_nonzero :
    Nontrivial ((trinePearlComplex β hq counts hindex hboundary
      (triangleEvaluationCount triangleProductStructure p)
      (triangle_evaluationCounts_equal p) hcurv).homology 0) := by
  exact (trinePearl_selfFloer β hq counts hindex hboundary
    (triangleEvaluationCount triangleProductStructure p)
    (triangle_evaluationCounts_equal p) hcurv a ha
    (V2.triangleSweepClass triangleProductStructure p)
    (V2.triangleSweepClass_eq triangleProductStructure p) hfirst hMorse basis hCup).2.2.2

section Products

variable {k : Type} [Field k] [CharP k 2]

private theorem total_nonzero_of_even {O : Type}
    {Q : ParityLinearQuiver.{0, 0, 0} k O} (C : AInfinityCategory Q) (X : O)
    (h : Nontrivial ((C.homComplex X X).homology 0)) :
    Nontrivial (C.HomCohomology X X) := by
  let := h
  let : Nontrivial ((C.cohomologyGrading X X).piece 0) :=
    (C.homComplexHomologyEquiv X X 0).injective.nontrivial
  exact (Subtype.val_injective : Function.Injective
    (fun x : (C.cohomologyGrading X X).piece 0 ↦ x.val)).nontrivial

end Products

/-- Local nonzero even cohomology, finite Künneth and the actual source-complex comparisons
discharge `SourceSelfNonzero`. The two comparisons remain explicit open inputs. -/
theorem sourceSelfNonzero_of_periodicProducts
    {Q : ParityLinearQuiver.{0, 0, 0} K V2.Label} (C : AInfinityCategory Q)
    (n m : ℕ) (P : Fin n → FloerTensor.PeriodicComplex K)
    (R : Fin m → FloerTensor.PeriodicComplex K)
    (hP : ∀ i, Nontrivial ((P i).homology 0))
    (hR : ∀ i, Nontrivial ((R i).homology 0))
    (hV : PeriodicComparison (C.homComplex .vertex .vertex) (tensorSelfComplex n P))
    (hE : PeriodicComparison (C.homComplex .edge .edge) (tensorSelfComplex m R)) :
    V4.SourceSelfNonzero C := by
  exact ⟨total_nonzero_of_even C .vertex
      (even_nontrivial_of_periodicComparison hV (tensorSelfComplex_even_nontrivial n P hP)),
    total_nonzero_of_even C .edge
      (even_nontrivial_of_periodicComparison hE (tensorSelfComplex_even_nontrivial m R hR))⟩

end JainFirst.PaperFaithful
