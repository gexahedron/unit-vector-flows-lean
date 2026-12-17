module
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedClock
public import JainFirst.Unconditional.ContinuationData.PerturbationCore

/-! Read the actual selected held principal at its already fixed compact
clock; an original data equality, not an assertion of constant
structure on the comparison's transition. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Analysis Unconditional.ContinuationData NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}

/-- Evaluate the chosen member, keeping its actual clock and unchanged
target point and fixed parameter. -/
theorem actualHeldContinuation_structure_at_original_compactClock
    (F : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (a : HilbertParameters)
    (z : ℝ × ℝ) (x : M) :
    D₀.complexStructure.tangentEndomorphism ((continuationBoundedLength 1 z.1,z.2),x) =
      (F.data a).complexStructure.tangentEndomorphism (z,x) := by
  rw [← F.sameComplexStructure a]
  have h := F.exact_negative a
  exact ((F.data a).coefficients_at_boundedLength (by norm_num : (0 : ℝ) ≤ 1)
    ⟨fun s hs ↦ h.hamiltonian s
        (show s ≤ 0 from (show s ≤ -(1 : ℝ) from hs).trans (by norm_num)),
      fun s hs ↦ h.complexStructure s
        (show s ≤ 0 from (show s ≤ -(1 : ℝ) from hs).trans (by norm_num))⟩
    (F.exact_positive a) z x).2

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualHeldContinuation_structure_at_original_compactClock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualHeldContinuation_structure_at_original_compactClock

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

