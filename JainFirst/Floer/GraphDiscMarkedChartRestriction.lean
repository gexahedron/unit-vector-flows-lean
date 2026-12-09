module

public import JainFirst.Floer.GraphDiscPhysicalOrbitPiSection
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
import all JainFirst.Floer.GraphDiscPhysicalOrbitPiSection
import all JainFirst.Floer.GraphDiscPiTube

/-!
# Restricting native marked charts to the retained physical tube

The finite-product tube uses one common radius.  Its original raw source
variables still lie in every supplied factor neighbourhood.  Restricting
a zero chart to this open tube therefore changes only its domain and
image, preserving its actual quotient values and representative readback.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Restriction

variable {X Y Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Zero Y] [TopologicalSpace Q]

/-- Restrict an original zero chart to a prescribed physical source
neighbourhood without changing any quotient value. -/
def graphDiscMarkedChartRestrict (S : Submodule ℝ X) (f : X → Y)
    (e : OpenPartialHomeomorph {x : S // f x.val = 0} Q) (U : Set X) :
    OpenPartialHomeomorph {x : S // f x.val = 0} Q :=
  e.restr {x | x.val.val ∈ U}

/-- The retained chart continues to return exactly its original quotient. -/
theorem graphDiscMarkedChartRestrict_apply (S : Submodule ℝ X) (f : X → Y)
    (e : OpenPartialHomeomorph {x : S // f x.val = 0} Q) (U : Set X)
    (x : {x : S // f x.val = 0}) :
    graphDiscMarkedChartRestrict S f e U x = e x := rfl

/-- When the tube lies in the existing chart, the restricted source is
exactly the same original nonlinear zeros lying in that tube. -/
theorem graphDiscMarkedChartRestrict_source (S : Submodule ℝ X) (f : X → Y)
    (e : OpenPartialHomeomorph {x : S // f x.val = 0} Q) (U : Set X)
    (hU : IsOpen U) (hsub : ∀ x : {x : S // f x.val = 0}, x.val.val ∈ U → x ∈ e.source) :
    (graphDiscMarkedChartRestrict S f e U).source = {x | x.val.val ∈ U} := by
  have ho : IsOpen {x : {x : S // f x.val = 0} | x.val.val ∈ U} :=
    hU.preimage (continuous_subtype_val.comp continuous_subtype_val)
  rw [graphDiscMarkedChartRestrict, OpenPartialHomeomorph.restr_source, ho.interior_eq]
  exact inter_eq_right.mpr (fun x hx ↦ hsub x hx)

end Restriction

section Product

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Membership in the selected common-radius physical tube implies
membership of every original completed factor in its retained tube. -/
theorem graphDiscPiPhysicalSlicedSection_factor_mem (P : ι → ℂ → Submodule ℝ E)
    (A : ι → SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure (ModelWithCorners.pi fun _ : ι ↦ I) (ι → M))
    (hJ : ∀ (y : ι → M) (v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) y) i,
      J y v i = A i (y i) (v i))
    (centre : ι → ℂ → M) (support : ι → Set M) (k : ι → ℤ)
    (d : ∀ i, GraphDiscRegularSection (p := p) (P i) (A i) (centre i) (support i) (k i))
    (a : ι) (N : GraphDiscSliceNormalization (d a).linearization)
    (hactive : ∀ j : Fin 2, GraphDiscPhysicalOrbit (P a) ((d a).map 0) ((d a).frame 0)
      (graphDiscNormalizationOrbit N j) (graphDiscMarkedSource j))
    (hconstant : ∀ i, i ≠ a → ∃ y : M, centre i = fun _ ↦ y)
    (x : RealCompactDiscW1p (p := p) (graphDiscPiPlanes P))
    (hx : x ∈ (graphDiscPiPhysicalSlicedSection P A J hJ centre support k d a N hactive hconstant).U)
    (i : ι) : graphDiscPiDomainEquiv P x i ∈ (d i).U := by
  let hTube := exists_graphDiscPi_tubularRealization (P := P)
    (fun i ↦ (d i).open_U) (fun i ↦ (d i).zero_core)
    (fun i ↦ (d i).core_subset) (fun i ↦ (d i).core_dense) (fun i ↦ (d i).tube)
  exact hTube.choose_spec.choose_spec.2.2.2.2.1 x hx i

end Product

end JainFirst.NativeInterface.V2
