module

public import JainFirst.Unconditional.ContinuationEndpointCompactness.CompletedEndpoint
public import JainFirst.Unconditional.ContinuationRemovable.RemovalOutcome
import all JainFirst.Unconditional.ContinuationEndWindowPassage.ZeroLimit

/-! Literal passage from the original real puncture-filling outcome to the
convergent complex chart of the original autonomous strip. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndpointCompactness

open JainFirst.Floer JainFirst.StripCompactness
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationRemovable
  JainFirst.Unconditional.EquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {lo hi K : Set M}
  {i o : HamiltonianChord P lo hi}
  {v : ℂ → M} {f : ℕ → ℂ → M} {Z : Finset (ℝ × ℝ)} {filled : ℝ × ℝ → M}

/-- The filled original level and its completed native strip are read in the
same real/complex chart on the points at which the original sequence
converges. This is a pointwise identity, not only an energy identity. -/
theorem native_completed_eq_original_window_of_filling
    (hFill : NativePunctureRemovalOutcome (ContinuationData.ofStripData P)
      (fun _ ↦ lo) (fun _ ↦ hi) K Z (realRead v) filled)
    (w : Strip P i o) (hw : EqOn (stripMap w.map) filled closedStrip) :
    EqOn w.complexMap v (complexUnpunctured Z) := by
  intro z hz
  change stripMap w.map (Complex.equivRealProdCLM z) = v z
  exact (hw hz.1).trans
    ((hFill.eq_off ⟨hz.1,hz.2⟩).trans (by
      change v (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z)) = v z
      rw [Complex.equivRealProdCLM.symm_apply_apply]))

/-- Actual filled and completed levels retain the native all-order window
convergence, without taking a new subsequence or imposing analyticity at
the punctures on the approximating sequence. -/
theorem native_completed_convergence_of_original_filling
    (h : NativeEscapingLimit P lo hi K f Z v)
    (hFill : NativePunctureRemovalOutcome (ContinuationData.ofStripData P)
      (fun _ ↦ lo) (fun _ ↦ hi) K Z (realRead v) filled)
    (w : Strip P i o) (hw : EqOn (stripMap w.map) filled closedStrip) :
    TendstoLocallyUniformlyOn f w.complexMap atTop (complexUnpunctured Z) ∧
    ∀ q k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I q ∘ f n) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I q ∘ w.complexMap) complexStrip) atTop
      (complexUnpunctured Z ∩ w.complexMap ⁻¹' (extChartAt I q).source) :=
  native_endpoint_completed_window_convergence h w
    (native_completed_eq_original_window_of_filling hFill w hw)

end JainFirst.Unconditional.ContinuationEndpointCompactness

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.native_completed_eq_original_window_of_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.native_completed_eq_original_window_of_filling

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.native_completed_convergence_of_original_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.native_completed_convergence_of_original_filling
