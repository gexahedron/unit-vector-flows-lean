module

public import JainFirst.Floer.GraphConstantDiscMarkedEquator
public import JainFirst.Floer.RoundDiscProductEquatorLiftedEvaluation
import all JainFirst.Floer.GraphConstantDiscMarkedEquator
import all JainFirst.Floer.RoundDiscProductEquatorLiftedEvaluation

/-!
# Intrinsic evaluation of the same selected constant equator section

The marked section retains the original native equator source and physical
map. Consequently its actual first-mark circle lift has the established
literal `extChartAt` derivative, which is onto on that same selected
section's full CR kernel. The open evaluation domain is intersected with
the retained section neighbourhood; no second section is selected.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "P" => roundDiscEquatorNativePlanes 0
local notation "W" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) (fun _ : ℂ ↦ P)
local notation "V" => EuclideanSpace ℝ (Fin 1)

/-- The selected constant marked section has its actual intrinsic
first-mark lift and the genuine derivative of its literal circle
extended-chart coordinate. That derivative is onto on the kernel of
this same section's full Cartesian linearization. -/
theorem graphConstantEquatorDiscMarkedSection_liftedEvaluation
    (hq : 2 < q) (a : Circle) :
    let d := graphConstantEquatorDiscMarkedSection hq a
    ∃ (U : Set W) (eval : W → V),
      IsOpen U ∧ 0 ∈ U ∧ U ⊆ d.U ∧ eval 0 = 0 ∧
      (∀ x ∈ U, ∃ y : Circle,
        (roundDiscSphereEquatorPoint y).val = d.map x 1 ∧
        y ∈ (extChartAt (𝓡 1) a).source ∧
        eval x = extChartAt (𝓡 1) a y - extChartAt (𝓡 1) a a) ∧
      HasFDerivAt eval (fderiv ℝ eval 0) 0 ∧
      ∀ v : V, ∃ x : W, d.linearization x = 0 ∧ fderiv ℝ eval 0 x = v := by
  let d := graphConstantEquatorDiscMarkedSection hq a
  obtain ⟨U, eval, hU, h0, he0, hLift, hder, honto⟩ :=
    exists_roundDiscEquatorNativeLiftedEvaluation hq a
  refine ⟨U ∩ d.U, eval, hU.inter d.open_U,
    ⟨h0, d.core_subset d.zero_core⟩, inter_subset_right, he0, ?_, hder, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hs, he⟩ := hLift x hx.1
    refine ⟨y, ?_, hs, he⟩
    exact hy
  · intro v
    obtain ⟨x, hx, he⟩ := honto v
    refine ⟨x, ?_, he⟩
    exact hx

end JainFirst.NativeInterface.V2
