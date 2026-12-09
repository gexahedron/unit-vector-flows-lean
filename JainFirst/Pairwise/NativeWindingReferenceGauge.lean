module

public import JainFirst.Pairwise.NativeBoundaryWinding
public import JainFirst.Pairwise.WindingReferenceGauge
public import JainFirst.Pairwise.TrineFilteredNativeCounts

/-! Reference covariance and reference independence on the actual native
isolated strip fibres, including the complete small-energy fibres. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators LaurentPolynomial ContDiff Manifold

namespace JainFirst.Pairwise.NativeBoundaryWinding

open Floer Floer.SplitProduct NativeTorusWeights TrineAmbient BoundaryWindingParity
open WindingDeformation
set_option backward.isDefEq.respectTransparency false

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)}
  (old new : ∀ x : HamiltonianChord D (nativeLabels false) (nativeLabels true),
    Path (0 : AddCircle (2 * Real.pi)) (chordUpperAngle D x))
  {F : Type} [Field F] (lambda : Fin 3 → Fˣ)

/-- The entire actual finite isolated count transforms by its two
endpoint monomials. -/
theorem isolatedLaurentCount_reference_change [Fintype (IsolatedStrip input output)] :
    isolatedLaurentCount (input := input) (output := output) new lambda =
      LaurentPolynomial.T (referenceChange old new output) *
        isolatedLaurentCount (input := input) (output := output) old lambda * LaurentPolynomial.T (-referenceChange old new input) := by
  simp only [isolatedLaurentCount_eq_sum, moduliLaurentWeight_reference_change old lambda new,
    Finset.mul_sum, Finset.sum_mul]

/-- The same formula holds on any actual energy window. -/
theorem filteredLaurentCount_reference_change (B : ℝ)
    [Fintype (FilteredIsolatedStrip B input output)] :
    filteredLaurentCount (input := input) (output := output) new lambda B =
      LaurentPolynomial.T (referenceChange old new output) *
        filteredLaurentCount (input := input) (output := output) old lambda B * LaurentPolynomial.T (-referenceChange old new input) := by
  simp only [filteredLaurentCount_eq_sum, moduliLaurentWeight_reference_change old lambda new,
    Finset.mul_sum, Finset.sum_mul]

/-- A zero unmarked coefficient makes its actual first-order count
independent of every endpoint reference choice. -/
theorem firstJet_isolatedLaurentCount_reference_independent
    [Fintype (IsolatedStrip input output)]
    (hzero : ∑ q : IsolatedStrip input output, (nativeModuliWeight lambda q.val : F) = 0) :
    firstJet (isolatedLaurentCount (input := input) (output := output) new lambda) =
      firstJet (isolatedLaurentCount (input := input) (output := output) old lambda) := by
  rw [isolatedLaurentCount_reference_change old new]
  apply firstJet_monomial_gauge_of_fst_zero
  exact (firstJet_isolatedLaurentCount_fst (input := input) (output := output) old lambda).trans hzero

theorem firstJet_filteredLaurentCount_reference_independent (B : ℝ)
    [Fintype (FilteredIsolatedStrip B input output)]
    (hzero : ∑ q : FilteredIsolatedStrip B input output,
      (nativeModuliWeight lambda q.val.val : F) = 0) :
    firstJet (filteredLaurentCount (input := input) (output := output) new lambda B) =
      firstJet (filteredLaurentCount (input := input) (output := output) old lambda B) := by
  rw [filteredLaurentCount_reference_change old new]
  apply firstJet_monomial_gauge_of_fst_zero
  exact (firstJet_filteredLaurentCount_fst (input := input) (output := output) old lambda B).trans hzero

/-- The literal odd-weight sum on the native quotient has the same
reference independence; no abstract marking is substituted for it. -/
theorem filteredOddCount_reference_independent [CharP F 2] (B : ℝ)
    [Fintype (FilteredIsolatedStrip B input output)]
    (hzero : ∑ q : FilteredIsolatedStrip B input output,
      (nativeModuliWeight lambda q.val.val : F) = 0) :
    (∑ q : FilteredIsolatedStrip B input output,
      if moduliOddMark new q.val.val then (nativeModuliWeight lambda q.val.val : F) else 0) =
    ∑ q : FilteredIsolatedStrip B input output,
      if moduliOddMark old q.val.val then (nativeModuliWeight lambda q.val.val : F) else 0 := by
  simpa only [firstJet_filteredLaurentCount_odd] using congrArg
    (fun z : DualNumber F ↦ z.snd)
    (firstJet_filteredLaurentCount_reference_independent old new lambda B hzero)

end JainFirst.Pairwise.NativeBoundaryWinding
