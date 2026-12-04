module

public import JainFirst.Pairwise.TrineSpatialGluingNativeCurve
import all Mathlib.Topology.OpenPartialHomeomorph.Composition
import all Mathlib.Topology.MetricSpace.Pseudo.Defs
import all Mathlib.Topology.Instances.Real.Lemmas

/-! An actual open interval parametrizes a neighbourhood of the recovered
strip in its original native translation quotient. -/

public noncomputable section

open Function Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] nativeCurveSliceNormedAddCommGroup nativeCurveSliceNormedSpace

/-- Restrict real quotient coordinates to a genuine symmetric open
interval. The parametrization is injective there and covers its open
target in the original quotient by the partial-homeomorphism axioms. -/
theorem TrineSpatialGluingNativeCurveData.exists_interval_parametrization
    {D : StripData trineProductForm} {δ : ℝ}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {g : Strip D input output} (A : TrineSpatialGluingNativeCurveData g δ) :
    ∃ r > (0 : ℝ), ∃ p : OpenPartialHomeomorph ℝ (StripModuli input output),
      p.source = Ioo (-r) r ∧
      p 0 = stripPoint D input output ⟨g, A.quotient.native.nonstationary⟩ ∧
      p.target ⊆ A.coordinate.source ∧
      (∀ t, p t = A.coordinate.symm t) ∧
      ContDiffOn ℝ ∞ A.sliceCurve (Ioo (-r) r) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp A.coordinate.open_target 0
    A.zero_mem_coordinate_target
  have hI : Ioo (-r) r ⊆ A.coordinate.target := by
    intro t ht
    apply hball
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, Set.mem_Ioo] using ht
  let p := A.coordinate.symm.restrOpen (Ioo (-r) r) isOpen_Ioo
  refine ⟨r, hr, p, ?_, ?_, ?_, fun _ ↦ rfl, A.sliceCurve_smooth.mono hI⟩
  · exact inter_eq_right.mpr hI
  · exact A.coordinate_symm_zero
  · intro q hq
    exact hq.1

end JainFirst.Pairwise.TrineAmbient
